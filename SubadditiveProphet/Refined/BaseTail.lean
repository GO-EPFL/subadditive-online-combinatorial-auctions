import SubadditiveProphet.Budgets.BaseUniform
import SubadditiveProphet.Refined.Rebates
import SubadditiveProphet.Refined.SliceSum

namespace SubadditiveProphet.Refined
open Finset Filter Topology
open Budgets (lateDates lateDates_min_sum late_survival_average late_survival_sq_average
  finite_tail_approximation)
open SubadditiveProphet.Schedule (w u lam a w_pos w_lt_one lam_mul_u_mul_w tendsto_r)

def basicRate {k : ℕ} (v : ℚ) (i : Fin k) : ℚ :=
  let r := SubadditiveProphet.Schedule.r k
  r^3/w k * (2*v*u i - v^2*r*(u i)^2)

theorem firstBasicRebate_eq {k : ℕ} (hk : 1 < k) (i : Fin k) :
    Schedule.firstBasicRebate i = basicRate (if Schedule.early i then 21/16 else 1) i := by
  have hw := (w_pos hk).ne'
  have h := lam_mul_u_mul_w i
  unfold Schedule.firstBasicRebate Schedule.breakpoint basicRate a
  dsimp only
  generalize (if Schedule.early i then (21:ℚ)/16 else 1) = v
  field_simp [hw]
  linear_combination (SubadditiveProphet.Schedule.r k)^2 * u i * v *
    (2-SubadditiveProphet.Schedule.r k*u i*v) * h

theorem firstBasicRebate_antitone {k : ℕ} (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8) :
    Antitone (fun i : Fin k => Schedule.firstBasicRebate i) := by
  intro i j hij
  let r := SubadditiveProphet.Schedule.r k
  have hw := (w_pos hk).le
  have hw' := (w_lt_one (by omega : 0 < k)).le
  have hr₀ : 0 ≤ r := pow_nonneg hw _
  have hau : a j ≤ a i := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw hw' hij) hr₀
  have hA : 0 ≤ a i := mul_nonneg hr₀ (pow_nonneg hw _)
  have hB : 0 ≤ a j := mul_nonneg hr₀ (pow_nonneg hw _)
  have hb : Schedule.breakpoint j ≤ Schedule.breakpoint i := by
    unfold Schedule.breakpoint
    split_ifs with hj hi hi
    · linarith only [hau]
    · exfalso
      apply hi
      dsimp only [Schedule.early] at *
      change i.val ≤ j.val at hij
      omega
    · linarith only [hau,hA]
    · exact le_trans (by linarith only [hB] : a j*1 ≤ a j) (by linarith only [hau])
  have hbi := Schedule.breakpoint_bounds hk hr i
  have hbj := Schedule.breakpoint_bounds hk hr j
  have hquad : Schedule.breakpoint j*(2-Schedule.breakpoint j) ≤
      Schedule.breakpoint i*(2-Schedule.breakpoint i) := by
    have h := mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ 2-Schedule.breakpoint j-Schedule.breakpoint i by linarith only [hbi.2,hbj.2])
    nlinarith only [h]
  have survival_times_a (d : Fin k) : lam d*a d = r^2/w k := by
    have h := lam_mul_u_mul_w d
    change lam d*u d*w k = r at h
    unfold a
    change lam d*(r*u d) = _
    field_simp [(w_pos hk).ne']
    linear_combination r*h
  have hRebate (d : Fin k) : Schedule.firstBasicRebate d = r^2/w k *
      (Schedule.breakpoint d*(2-Schedule.breakpoint d)) := by
    rw [← survival_times_a d]
    unfold Schedule.firstBasicRebate
    ring
  change Schedule.firstBasicRebate j ≤ Schedule.firstBasicRebate i
  rw [hRebate j,hRebate i]
  exact mul_le_mul_of_nonneg_left hquad (div_nonneg (sq_nonneg _) hw)

def finiteBasicTail (v : ℚ) (k m : ℕ) : ℚ :=
  let r := SubadditiveProphet.Schedule.r k
  let y := (w k)^m
  r^3/w k*(2*v*(y-r)-v^2*r*(y^2-r^2)/(1+w k))

private theorem basicRate_tail {k m : ℕ} (hk : 1 < k) (hm : m ≤ k) (v : ℚ) :
    (∑ i ∈ lateDates k m, basicRate v i)/(k:ℚ) = finiteBasicTail v k m := by
  let r := SubadditiveProphet.Schedule.r k
  have hu := late_survival_average hm
  have hu₂ := late_survival_sq_average hk hm
  unfold basicRate
  simp only [← mul_sum,sum_sub_distrib]
  calc
    _ = r^3/w k*(2*v*((∑ i ∈ lateDates k m,u i)/(k:ℚ)) -
      v^2*r*((∑ i ∈ lateDates k m,(u i)^2)/(k:ℚ))) := by ring
    _ = _ := by rw [hu,hu₂]; unfold finiteBasicTail; ring

private def finiteTail (k m : ℕ) : ℚ :=
  let e := Schedule.earlyCount k
  let j := min m e
  finiteBasicTail 1 k m + (finiteBasicTail (21/16) k j - finiteBasicTail (21/16) k e) -
    (finiteBasicTail 1 k j - finiteBasicTail 1 k e)

private theorem finiteTail_eq {k m : ℕ} (hk : 1 < k) (hm : m ≤ k) :
    (∑ i ∈ lateDates k m, Schedule.firstBasicRebate i)/(k:ℚ) = finiteTail k m := by
  classical
  let e := Schedule.earlyCount k
  let j := min m e
  have he : e ≤ k := by unfold e Schedule.earlyCount; omega
  have hj : j ≤ k := (min_le_left ..).trans hm
  have subset : lateDates k e ⊆ lateDates k j := by
    intro i hi
    simp only [lateDates,mem_filter,mem_univ,true_and] at hi ⊢
    exact (min_le_right m e).trans hi
  have hset : (lateDates k m).filter Schedule.early = lateDates k j \ lateDates k e := by
    ext i
    simp only [mem_filter,Budgets.mem_lateDates,Finset.mem_sdiff,Schedule.early,j,e,Schedule.earlyCount]
    omega
  have hterm (i : Fin k) : Schedule.firstBasicRebate i = basicRate 1 i +
      (if Schedule.early i then basicRate (21/16) i-basicRate 1 i else 0) := by
    rw [firstBasicRebate_eq hk i]
    split_ifs <;> ring
  simp only [hterm,sum_add_distrib,add_div]
  have hadd (v : ℚ) : (∑ i ∈ lateDates k j \ lateDates k e, basicRate v i) =
      (∑ i ∈ lateDates k j, basicRate v i) - ∑ i ∈ lateDates k e, basicRate v i :=
    eq_sub_of_add_eq (sum_sdiff subset)
  rw [← sum_filter,hset,sum_sub_distrib,hadd,hadd,sub_div,sub_div,sub_div,
    basicRate_tail hk hm,basicRate_tail hk hj,basicRate_tail hk he,basicRate_tail hk hj,basicRate_tail hk he]
  unfold finiteTail
  ring

private theorem finiteBasicTail_uniform (v : ℚ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ m ≤ k, |(finiteBasicTail v k m : ℝ) -
        basicRebateIntegral (v:ℝ) (Real.exp (-(m:ℝ)/k)) r| ≤ e k := by
  obtain ⟨E,hE,hclose⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 1
  have hW : Tendsto (fun k => (w k : ℝ)) atTop (𝓝 1) := by
    simpa [w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  let A := 2*v*r^3
  let B := (v:ℝ)^2*r^4/2
  let C := -A*r+B*r^2
  let a (k : ℕ) : ℝ := 2*v*(SubadditiveProphet.Schedule.r k:ℝ)^3/(w k:ℝ)
  let b (k : ℕ) : ℝ := (v:ℝ)^2*(SubadditiveProphet.Schedule.r k:ℝ)^4/((w k:ℝ)*(1+(w k:ℝ)))
  let c' (k : ℕ) : ℝ := -a k*(SubadditiveProphet.Schedule.r k:ℝ)+b k*(SubadditiveProphet.Schedule.r k:ℝ)^2
  have ha : Tendsto a atTop (𝓝 A) := by
    simpa [a,A,Pi.div_def] using ((tendsto_r.pow 3).const_mul (2*v:ℝ)).div hW one_ne_zero
  have hb : Tendsto b atTop (𝓝 B) := by
    simpa [b,B,Pi.div_def,one_add_one_eq_two] using
      ((tendsto_r.pow 4).const_mul ((v:ℝ)^2)).div (hW.mul (hW.const_add (1:ℝ))) (by norm_num)
  have hc : Tendsto c' atTop (𝓝 C) := (ha.neg.mul tendsto_r).add (hb.mul (tendsto_r.pow 2))
  let e (k : ℕ) := |a k-A|+|b k-B|+|c' k-C|+(|A|+2*|B|)*|E k|
  refine ⟨e,?_,fun _ => by dsimp [e]; positivity,?_⟩
  · simpa [e] using ((((ha.sub (tendsto_const_nhds (x := A))).abs.add
      ((hb.sub (tendsto_const_nhds (x := B))).abs)).add ((hc.sub (tendsto_const_nhds (x := C))).abs)).add
        (hE.abs.const_mul (|A|+2*|B|)))
  · filter_upwards [hclose,eventually_ge_atTop 2] with k h hk m hm
    let y := (w k : ℝ)^m
    let u' := Real.exp (-(m:ℝ)/k)
    have hw : 0 < (w k : ℝ) := by exact_mod_cast w_pos (show 1 < k from hk)
    have hw' : (w k : ℝ) ≤ 1 := by exact_mod_cast (w_lt_one (by omega : 0 < k)).le
    have hu : 0 ≤ u' := (Real.exp_pos _).le
    have hu' : u' ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg m)) (Nat.cast_nonneg k))
    have h' : |y-u'| ≤ |E k| :=
      (h m (by simpa using hm)).trans (le_abs_self (E k))
    have hbound := finite_tail_approximation
      (A := A) (B := B) (C := C) (A' := a k) (B' := b k) (C' := c' k)
      (pow_nonneg hw.le _) (pow_le_one₀ hw.le hw') hu hu' h'
    have hL : (finiteBasicTail v k m:ℝ) = a k*y-b k*y^2+c' k := by
      simp only [finiteBasicTail,c',a,b,y]
      push_cast
      have hden : 1+(w k:ℝ) ≠ 0 := by linarith
      field_simp [hw.ne',hden]
      ring
    have hR : basicRebateIntegral (v:ℝ) u' r = A*u'-B*u'^2+C := by
      unfold basicRebateIntegral A B C
      ring
    change |(finiteBasicTail v k m:ℝ)-basicRebateIntegral (v:ℝ) u' r| ≤ e k
    rw [hL,hR]
    exact hbound

private theorem basicIntegral_lipschitz {v p q u₁ u₂ : ℝ}
    (h₁ : u₁ ∈ Set.Icc 0 1) (h₂ : u₂ ∈ Set.Icc 0 1) :
    |basicRebateIntegral v u₁ p - basicRebateIntegral v u₂ q| ≤
      (|2*v*r^3|+2*|v^2*r^4/2|)*|u₁-u₂| +
        |basicRebateIntegral v p r - basicRebateIntegral v q r| := by
  let A := 2*v*r^3
  let B := v^2*r^4/2
  let c₁ := -A*p + B*p^2
  let c₂ := -A*q + B*q^2
  have h := finite_tail_approximation (A := A) (B := B) (C := c₂) (A' := A) (B' := B) (C' := c₁)
    h₁.1 h₁.2 h₂.1 h₂.2 (E := |u₁-u₂|) le_rfl
  have hEval (x y : ℝ) : basicRebateIntegral v x y =
      A*x-B*x^2+(-A*y+B*y^2) := by unfold basicRebateIntegral A B; ring
  rw [hEval u₁ p,hEval u₂ q,hEval p r,hEval q r]
  change _ ≤ (|A|+2*|B|)*|u₁-u₂| + _
  have hC : c₁-c₂ = -((A*p-B*p^2+(-A*r+B*r^2))-(A*q-B*q^2+(-A*r+B*r^2))) := by
    unfold c₁ c₂
    ring
  rw [hC,abs_neg] at h
  simpa only [sub_self,abs_zero,zero_add,add_comm,c₁,c₂] using h

theorem nonunanimous_base_uniform :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ E : Finset (Fin k),
        largeRecordBase (Real.exp (-(E.card:ℝ)/k))-(baseOpening-c)-e k ≤
          ((∑ i ∈ univ \ E, Schedule.firstBasicRebate i : ℚ):ℝ)/k := by
  obtain ⟨d,hd,hd₀,hD⟩ := finiteBasicTail_uniform 1
  obtain ⟨f,hf,hf₀,hF⟩ := finiteBasicTail_uniform (21/16)
  let t (k : ℕ) := Real.exp (-(Schedule.earlyCount k:ℝ)/k)
  have ht : Tendsto t atTop (𝓝 earlySurvival) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp Schedule.earlyCount_ratio.neg
    simpa [t, neg_div, earlySurvival, Function.comp_def] using h
  let coeff (v : ℝ) := |2*v*r^3|+2*|v^2*r^4/2|
  let ec (k : ℕ) := (coeff 1 + coeff earlyFactor)*|t k-earlySurvival| +
    |basicRebateIntegral 1 (t k) r-basicRebateIntegral 1 earlySurvival r| +
    |basicRebateIntegral earlyFactor (t k) r-basicRebateIntegral earlyFactor earlySurvival r|
  have hfun (v : ℝ) : Continuous (fun u => basicRebateIntegral v u r) := by
    unfold basicRebateIntegral
    fun_prop
  have hec : Tendsto ec atTop (𝓝 0) := by
    have h₁ := ((hfun 1).continuousAt.tendsto.comp ht).sub_const (basicRebateIntegral 1 earlySurvival r)
    have h₂ := ((hfun earlyFactor).continuousAt.tendsto.comp ht).sub_const (basicRebateIntegral earlyFactor earlySurvival r)
    simpa [ec, Function.comp_def] using
      ((((ht.sub_const earlySurvival).abs.const_mul (coeff 1+coeff earlyFactor)).add h₁.abs).add h₂.abs)
  have hR : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨fun k => 3*d k+2*f k+ec k,?_,?_⟩
  · simpa using ((hd.const_mul (3:ℝ)).add (hf.const_mul (2:ℝ))).add hec
  · filter_upwards [hD,hF,eventually_ge_atTop 2, tendsto_r.eventually_lt_const hR] with k hD hF hk hkR E
    let m := E.card
    let j := min m (Schedule.earlyCount k)
    have hm : m ≤ k := by simpa only [m,card_univ,Fintype.card_fin] using card_le_univ E
    have htK : Schedule.earlyCount k ≤ k := by unfold Schedule.earlyCount; omega
    have hj : j ≤ k := (min_le_left ..).trans hm
    let x := Real.exp (-(m:ℝ)/k)
    let z := max x (t k)
    let z' := max x earlySurvival
    have hcast : ((21/16:ℚ):ℝ) = earlyFactor := by norm_num [earlyFactor,window]
    have hmin : Real.exp (-(j:ℝ)/k) = z := by
      dsimp only [j,z,t,x]
      rcases le_total m (Schedule.earlyCount k) with h | h
      · rw [min_eq_left h,max_eq_left]
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast h)) (Nat.cast_nonneg _)
      · rw [min_eq_right h,max_eq_right]
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast h)) (Nat.cast_nonneg _)
    have hZ : z ∈ Set.Icc 0 1 := by
      refine ⟨(Real.exp_pos _).le.trans (le_max_left ..),max_le ?_ ?_⟩
      all_goals exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    have hZ' : z' ∈ Set.Icc 0 1 := by
      refine ⟨(Real.exp_pos _).le.trans (le_max_left ..),max_le ?_ earlySurvival_range.2.le⟩
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    have hdz : |z-z'| ≤ |t k-earlySurvival| := by
      simpa [z,z'] using abs_max_sub_max_le_max x (t k) x earlySurvival
    have hZ1 := basicIntegral_lipschitz (v := 1) (p := t k) (q := earlySurvival) hZ hZ'
    have hZ2 := basicIntegral_lipschitz (v := earlyFactor) (p := t k) (q := earlySurvival) hZ hZ'
    have hErr1 := (abs_le.mp (hD m hm)).1
    have hErr2 := (abs_le.mp (hD j hj)).2
    have hErr3 := (abs_le.mp (hD (Schedule.earlyCount k) htK)).1
    have hErr4 := (abs_le.mp (hF j hj)).1
    have hErr5 := (abs_le.mp (hF (Schedule.earlyCount k) htK)).2
    rw [hmin] at hErr2 hErr4
    rw [hcast] at hErr4 hErr5
    have hControl : largeRecordBase x - (baseOpening-c) =
        basicRebateIntegral 1 x r + basicRebateIntegral earlyFactor z' earlySurvival -
          basicRebateIntegral 1 z' earlySurvival := by
      unfold largeRecordBase z'
      by_cases he : x ≤ earlySurvival
      · simp [he,basicRebateIntegral]
      · rw [if_neg he,max_eq_left (le_of_not_ge he)]
        unfold basicRebateIntegral
        ring
    have h₁ := (abs_le.mp hZ1).2
    have h₂ := (abs_le.mp hZ2).1
    have h₁' := mul_le_mul_of_nonneg_left hdz (show 0 ≤ coeff 1 by dsimp [coeff]; positivity)
    have h₂' := mul_le_mul_of_nonneg_left hdz (show 0 ≤ coeff earlyFactor by dsimp [coeff]; positivity)
    have heq (v y' p' : ℝ) : basicRebateIntegral v y' r - basicRebateIntegral v p' r =
        basicRebateIntegral v y' p' := by unfold basicRebateIntegral; ring
    have hTail := congrArg (fun a : ℚ => (a:ℝ)) (finiteTail_eq hk hm)
    push_cast at hTail
    simp only [Rat.cast_one] at hErr1 hErr2 hErr3
    change -d k ≤ _ - basicRebateIntegral 1 (t k) r at hErr3
    change _ - basicRebateIntegral earlyFactor (t k) r ≤ f k at hErr5
    have hFin : largeRecordBase x - (baseOpening-c) - (3*d k+2*f k+ec k) ≤ (finiteTail k m:ℝ) := by
      unfold finiteTail ec
      push_cast
      rw [← heq 1 z (t k)] at h₁
      rw [← heq earlyFactor z (t k)] at h₂
      rw [hControl]
      dsimp only [coeff, j] at h₁' h₂' ⊢
      linarith only [hErr1,hErr2,hErr3,hErr4,hErr5,h₁,h₂,h₁',h₂']
    have hc : (univ \ E).card = k-m := by rw [card_sdiff_of_subset (subset_univ E),card_univ,Fintype.card_fin]
    have hMono := lateDates_min_sum (univ \ E) (fun i => (Schedule.firstBasicRebate i : ℝ))
      (fun _ _ h => Rat.cast_le.mpr (firstBasicRebate_antitone hk (Rat.cast_le.mp hkR.le) h))
    rw [hc, show k-(k-m)=m by omega] at hMono
    have hMain := div_le_div_of_nonneg_right hMono (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    rw [hTail] at hMain
    simpa only [Rat.cast_sum] using hFin.trans hMain

end SubadditiveProphet.Refined
