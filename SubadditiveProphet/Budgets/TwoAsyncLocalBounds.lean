import SubadditiveProphet.Budgets.TwoInventory
import SubadditiveProphet.Budgets.TwoFiniteProfile

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Filter Topology
noncomputable section

/-- The inverse finite survival probabilities converge uniformly for at most
one test per stage. -/
theorem uniform_inverse_survival :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ n ≤ k,
        |((Schedule.w k:ℝ)^n)⁻¹ - Real.exp ((n:ℝ)/k)| ≤ e k := by
  obtain ⟨e,he,hE⟩ := Schedule.uniform_survival_limit 1
  let err (k : ℕ) : ℝ := 9*|e k|
  refine ⟨err,by simpa [err] using he.abs.const_mul (9:ℝ),fun _ => by unfold err; positivity,?_⟩
  have hR : (1/3:ℝ) < r := by linarith [r_coarse.1]
  filter_upwards [hE,Schedule.tendsto_r.eventually_const_lt hR,eventually_ge_atTop 2]
    with k hE hrk hk n hn
  let u := (Schedule.w k:ℝ)^n
  let v := Real.exp (-(n:ℝ)/k)
  have hkq : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hEnd : u ≥ 1/3 := by
    have hw0 : (0:ℝ) ≤ Schedule.w k := by exact_mod_cast (Schedule.w_pos hk).le
    have hw1 : (Schedule.w k:ℝ) ≤ 1 := by exact_mod_cast (Schedule.w_lt_one (by omega)).le
    exact hrk.le.trans (by
      unfold u
      push_cast [Schedule.r]
      exact pow_le_pow_of_le_one hw0 hw1 hn)
  have hv : v ≥ 1/3 := by
    apply hR.le.trans
    unfold r v
    apply Real.exp_le_exp.mpr
    have hd : (n:ℝ)/k ≤ 1 := (div_le_one hkq).mpr (by exact_mod_cast hn)
    rw [neg_div]
    exact neg_le_neg hd
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hEnd
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hEq : Real.exp ((n:ℝ)/k) = v⁻¹ := by
    unfold v
    rw [show -(n:ℝ)/k = -((n:ℝ)/k) by ring,Real.exp_neg,inv_inv]
  have hSub : u⁻¹-v⁻¹ = (v-u)/(u*v) := by field_simp [hu0.ne',hv0.ne']
  have hden : (1/9:ℝ) ≤ u*v := by
    have h := mul_le_mul hEnd hv (by norm_num) hu0.le
    norm_num at h
    exact h
  change |u⁻¹-Real.exp ((n:ℝ)/k)| ≤ err k
  rw [hEq,hSub,abs_div,abs_of_nonneg (mul_nonneg hu0.le hv0.le),abs_sub_comm]
  have h := hE n (by simpa using hn)
  change |u-v| ≤ e k at h
  have hE' := h.trans (le_abs_self (e k))
  apply (div_le_iff₀ (mul_pos hu0 hv0)).mpr
  have hm := mul_le_mul_of_nonneg_left hden (show 0≤9*|e k| by positivity)
  dsimp [err]
  linarith only [hm,hE']

theorem exp_excess_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/50) :
    Real.exp x-1 ≤ Real.exp (1/50)*x := by
  have h := Real.add_one_le_exp (-x)
  have hx0 := Real.exp_pos x
  calc
    _ = Real.exp x*(1-Real.exp (-x)) := by rw [Real.exp_neg,mul_sub,mul_one,mul_inv_cancel₀ hx0.ne']
    _ ≤ Real.exp x*x := mul_le_mul_of_nonneg_left (by linarith only [h]) hx0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx') hx

/-- The number of prior coincidences in the finite grid. -/
def priorCount {k : ℕ} (E : Finset (Fin k)) (i : Fin k) : ℕ :=
  (E.filter fun j => j < i).card

def nominalPrefix {k : ℕ} (E : Finset (Fin k)) (i : Fin k) : ℚ :=
  (Schedule.w k)^(k+i.val-priorCount E i)

theorem nominalPrefix_ge_a {k : ℕ} (hk : 1 < k) (E : Finset (Fin k)) (i : Fin k) :
    Schedule.a i ≤ nominalPrefix E i := by
  unfold nominalPrefix Schedule.a Schedule.r Schedule.u
  rw [← pow_add]
  exact pow_le_pow_of_le_one (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega : 0<k)).le
    (Nat.sub_le _ _)

private theorem priorCount_le_stage {k : ℕ} (E : Finset (Fin k)) (i : Fin k) :
    priorCount E i ≤ i.val := by
  unfold priorCount
  have h : E.filter (fun j => j < i) ⊆ Iio i := fun j hj => mem_Iio.mpr (mem_filter.mp hj).2
  exact (card_le_card h).trans_eq (Fin.card_Iio _)

private theorem nominalPrefix_ratio {k : ℕ} (hk : 1 < k) (E : Finset (Fin k)) (i : Fin k) :
    (nominalPrefix E i:ℝ)/(Schedule.a i:ℝ) = ((Schedule.w k:ℝ)^(priorCount E i))⁻¹ := by
  have ha : (0:ℝ)<Schedule.a i := by exact_mod_cast Schedule.a_pos hk i
  have hw : (0:ℝ)<Schedule.w k := by exact_mod_cast Schedule.w_pos hk
  apply (div_eq_iff ha.ne').mpr
  unfold nominalPrefix Schedule.a Schedule.r Schedule.u
  push_cast
  rw [← pow_add]
  have h : (Schedule.w k:ℝ)^(k+i.val) =
      (Schedule.w k:ℝ)^(priorCount E i)*(Schedule.w k:ℝ)^(k+i.val-priorCount E i) := by
    rw [← pow_add,Nat.add_sub_of_le (by
      have h := priorCount_le_stage E i
      omega)]
  rw [h,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]

/-- The finite prefix survival also dominates its linear overlap credit. -/
theorem nominalPrefix_ge_linear {k : ℕ} (hk : 1 < k) (E : Finset (Fin k)) (i : Fin k) :
    Schedule.a i*(1+(priorCount E i:ℚ)/k) ≤ nominalPrefix E i := by
  let n := priorCount E i
  have hw := Schedule.w_pos hk
  have hb : 1+1/(k:ℚ) ≤ 1/Schedule.w k := by
    apply (le_div_iff₀ hw).mpr
    unfold Schedule.w
    nlinarith only [sq_nonneg (1/(k:ℚ))]
  have hp : 1+(n:ℚ)/k ≤ (1/Schedule.w k)^n := by
    have h := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/(k:ℚ) by
      linarith [show (0:ℚ) ≤ 1/(k:ℚ) by positivity]) n
    rw [mul_one_div] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) hb n)
  have ha : Schedule.a i = nominalPrefix E i*(Schedule.w k)^n := by
    unfold nominalPrefix Schedule.a Schedule.r Schedule.u
    rw [← pow_add,← pow_add,Nat.sub_add_cancel (by
      have h := priorCount_le_stage E i
      change n ≤ i.val at h
      omega)]
  calc
    _ ≤ Schedule.a i*(1/Schedule.w k)^n :=
      mul_le_mul_of_nonneg_left hp (Schedule.a_pos hk i).le
    _ = _ := by rw [ha,div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hw.ne'),one_pow,mul_one]

/-- The local loss in the added rebate is controlled by the finite overlap
ratio. This coefficient tends to the one in the continuum computation. -/
def finiteLocalLoss {k : ℕ} (E : Finset (Fin k)) (i : Fin k) : ℝ :=
  (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)*
    ((Schedule.normalizedBump i:ℝ)+(Schedule.c k:ℝ)*(Schedule.vertexFraction i:ℝ))*
      ((nominalPrefix E i:ℝ)-(Schedule.a i:ℝ))

private def localLossCoeff (k : ℕ) : ℝ :=
  (Schedule.r k:ℝ)^3/(Schedule.w k:ℝ) *
    ((finiteEarlyY k (Schedule.expT k):ℝ)+(Schedule.c k:ℝ)*(finiteEarlyP k (Schedule.expT k):ℝ))*
      (1-(Schedule.expT k:ℝ))

def limitLossCoeff : ℝ := r^3*(earlyY T+c*rowLength T)*(1-earlyExp)

private theorem localLossCoeff_limit : Tendsto localLossCoeff atTop (𝓝 limitLossCoeff) := by
  have hw : Tendsto (fun k => (Schedule.w k:ℝ)) atTop (𝓝 1) := by
    simpa [Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  have hc : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)
  have hY := finiteEarlyY_tendsto (s := T) Schedule.tendsto_expT
  have hP := finiteEarlyP_tendsto (s := T) Schedule.tendsto_expT
  have h := (((Schedule.tendsto_r.pow 3).div hw one_ne_zero).mul (hY.add (hc.mul hP))).mul
    (Schedule.tendsto_expT.const_sub (1:ℝ))
  unfold localLossCoeff limitLossCoeff
  simpa [Pi.div_def] using h

private theorem early_average_survival {k : ℕ} :
    (∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i), (Schedule.u i:ℝ))/(k:ℝ) =
      1-(Schedule.expT k:ℝ) := by
  let m := 91*k/500
  have hm : m ≤ k := by dsimp [m]; omega
  have he : univ.filter (fun i : Fin k => Schedule.early i) = univ \ lateDates k m := by
    ext i
    rw [Finset.mem_sdiff,mem_lateDates]
    simp only [mem_filter,mem_univ,true_and,Schedule.early,decide_eq_true_eq]
    dsimp [m]
    omega
  have h := sum_sdiff (f := fun i => (Schedule.u i:ℝ)) (subset_univ (lateDates k m))
  have h' := congrArg (fun x : ℝ => x/(k:ℝ)) h
  rw [add_div] at h'
  have hS := congrArg (fun x : ℚ => (x:ℝ)) (late_survival_average hm)
  have hA := congrArg (fun x : ℚ => (x:ℝ)) (Schedule.average_u k)
  push_cast at hS hA
  rw [he]
  simp only [Schedule.expT,Rat.cast_pow]
  change _ = 1-(Schedule.w k:ℝ)^m
  unfold Schedule.c at hA
  push_cast at hA
  linarith only [h',hA,hS]

private theorem local_loss_average_bound {k : ℕ} (hk : 1 < k) (E : Finset (Fin k))
    {θ : ℝ} (hθ : 0 ≤ θ) (hratio : ∀ i, (nominalPrefix E i:ℝ)/(Schedule.a i:ℝ)-1 ≤ θ) :
    (∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i), finiteLocalLoss E i)/(k:ℝ) ≤
      localLossCoeff k*θ := by
  have hw : (0:ℝ) < (Schedule.w k:ℝ) := by exact_mod_cast Schedule.w_pos hk
  have hrk : (0:ℝ) ≤ Schedule.r k := by
    exact_mod_cast (show (0:ℚ)≤Schedule.r k from pow_nonneg (Schedule.w_pos hk).le _)
  let C := (Schedule.c k:ℝ)
  let Y := (finiteEarlyY k (Schedule.expT k):ℝ)
  let P := (finiteEarlyP k (Schedule.expT k):ℝ)
  let ZF := (Schedule.r k:ℝ)^3/(Schedule.w k:ℝ)
  have hf (i : Fin k) (hi : i∈univ.filter (fun i : Fin k => Schedule.early i)) :
      finiteLocalLoss E i ≤ ZF*(Schedule.u i:ℝ)*(Y+C*P)*θ := by
    have hei := (mem_filter.mp hi).2
    have ha : (0:ℝ)<Schedule.a i := by exact_mod_cast Schedule.a_pos hk i
    have hC : 0 ≤ C := by dsimp [C]; exact_mod_cast (Schedule.c_pos hk).le
    have hU : Schedule.expT k ≤ Schedule.u i := Schedule.expT_le_u_of_early hk i hei
    have hU1 := Schedule.u_le_one hk i
    have hY : (Schedule.normalizedBump i:ℝ) ≤ Y := by
      have h := finiteEarlyY_antitone hk (pow_pos (Schedule.w_pos hk) _) hU
      have he : Schedule.normalizedBump i = finiteEarlyY k (Schedule.u i) := by
        rw [Schedule.normalizedBump_eq hk i,if_pos hei]
        rfl
      rw [he]
      dsimp [Y]
      exact_mod_cast h
    have hP : (Schedule.vertexFraction i:ℝ) ≤ P := by
      rw [← finiteEarlyP_stage hk i hei]
      dsimp [P]
      exact_mod_cast finiteEarlyP_antitone hk (pow_pos (Schedule.w_pos hk) _) hU hU1
    have hY0 : (0:ℝ)≤Schedule.normalizedBump i := by
      have he : Schedule.normalizedBump i = finiteEarlyY k (Schedule.u i) := by
        rw [Schedule.normalizedBump_eq hk i,if_pos hei]
        rfl
      rw [he]
      exact_mod_cast finiteEarlyY_nonneg hk (pow_pos (Schedule.w_pos hk) _) hU1
    have hP0 : (0:ℝ) ≤ Schedule.vertexFraction i := by
      rw [← finiteEarlyP_stage hk i hei]
      exact_mod_cast finiteEarlyP_nonneg hk (pow_pos (Schedule.w_pos hk) _) hU1
    have hYPoly := add_le_add hY (mul_le_mul_of_nonneg_left hP hC)
    have hPoly0 : 0 ≤ (Schedule.normalizedBump i:ℝ)+C*(Schedule.vertexFraction i:ℝ) :=
      add_nonneg hY0 (mul_nonneg hC hP0)
    have hM := mul_le_mul (hratio i) hYPoly hPoly0 hθ
    have hZ : (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2 = ZF*(Schedule.u i:ℝ) := by
      have h := congrArg (fun x:ℚ=>(x:ℝ)) (Schedule.lam_mul_u_mul_w i)
      push_cast at h
      unfold ZF
      simp only [Schedule.a,Rat.cast_mul]
      field_simp [hw.ne']
      linear_combination ((Schedule.r k:ℝ)^2)*(Schedule.u i:ℝ)*h
    have hLossEq :
        finiteLocalLoss E i =
          (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*
          (((nominalPrefix E i:ℝ)/(Schedule.a i:ℝ)-1)*
            ((Schedule.normalizedBump i:ℝ)+C*(Schedule.vertexFraction i:ℝ))) := by
      unfold finiteLocalLoss C
      field_simp [ha.ne']
    rw [hLossEq,hZ]
    have hu : (0:ℝ)≤Schedule.u i := by
      exact_mod_cast (show (0:ℚ)≤Schedule.u i from pow_nonneg (Schedule.w_pos hk).le _)
    have hZU : 0≤ZF*(Schedule.u i:ℝ) := by unfold ZF; positivity
    exact (mul_le_mul_of_nonneg_left hM hZU).trans (le_of_eq (by ring))
  have hs := sum_le_sum (s := univ.filter (fun i : Fin k => Schedule.early i)) hf
  have hD := div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) k)
  have he : (∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i),
      ZF*(Schedule.u i:ℝ)*(Y+C*P)*θ)/(k:ℝ) =
      ZF*((∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i),(Schedule.u i:ℝ))/(k:ℝ))*(Y+C*P)*θ := by
    rw [←sum_mul,←sum_mul,←mul_sum]
    ring
  rw [he,early_average_survival] at hD
  refine hD.trans (le_of_eq ?_)
  unfold ZF Y P C localLossCoeff
  ring

/-- The enlarged target mass remains in the linear range on the
small-overlap branch. The finite sum of local losses is uniformly bounded
by the manuscript's local erasure coefficient, up to vanishing error. -/
theorem uniform_two_local_losses :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ E : Finset (Fin k), ((E.card:ℝ)/k) ≤ 1/50 →
        (∀ i : Fin k, Schedule.early i →
          nominalPrefix E i*(1+Schedule.vertexFraction i) ≤ Schedule.A i) ∧
        (∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i), finiteLocalLoss E i)/(k:ℝ) ≤
          limitLossCoeff*Real.exp (1/50)*((E.card:ℝ)/k)+e k := by
  obtain ⟨ε,hε,hε0,hInv⟩ := uniform_inverse_survival
  have hP := finiteEarlyP_tendsto (s := T) Schedule.tendsto_expT
  have hC : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)
  have hTop := ((hC.const_add (1:ℝ)).sub
    ((hε.const_add (Real.exp (1/50))).mul (hP.const_add (1:ℝ))))
  have hTopLim : 0 < 1+c-Real.exp (1/50)*(1+rowLength T) := sub_pos.mpr early_new_mass_cap
  have hTop' := hTop.eventually_const_lt (show (0:ℝ) < 1+c-(Real.exp (1/50)+0)*(1+rowLength T) by
    rw [add_zero]
    exact hTopLim)
  let e (k : ℕ) := |localLossCoeff k-limitLossCoeff| *Real.exp (1/50)+|localLossCoeff k| *ε k
  have he₂ : Tendsto (fun k => |localLossCoeff k-limitLossCoeff|) atTop (𝓝 0) := by
    simpa using (localLossCoeff_limit.sub_const limitLossCoeff).abs
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (he₂.mul_const (Real.exp (1/50))).add (localLossCoeff_limit.abs.mul hε)
  refine ⟨e,he,fun k => add_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (mul_nonneg (abs_nonneg _) (hε0 k)),?_⟩
  filter_upwards [hInv,hTop',eventually_ge_atTop 2] with k hI hTop hk E hx
  let x := ((E.card:ℝ)/k)
  let θ := Real.exp (1/50)*x+ε k
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := hx.trans (by norm_num)
  have hTopB : (Real.exp (1/50)+ε k)*(1+(finiteEarlyP k (Schedule.expT k):ℝ)) ≤ 1+(Schedule.c k:ℝ) := by
    apply sub_nonneg.mp
    exact hTop.le
  have hprefix (i : Fin k) : (nominalPrefix E i:ℝ)/(Schedule.a i:ℝ) ≤ Real.exp x+ε k := by
    rw [nominalPrefix_ratio hk]
    have hl : priorCount E i ≤ E.card := card_filter_le _ _
    have hkq : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    have h := (abs_le.mp (hI (priorCount E i) (hl.trans (by simpa using card_le_univ E)))).2
    have hx' : Real.exp ((priorCount E i:ℝ)/k) ≤ Real.exp x := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) hkq.le
    linarith only [h,hx']
  have hRatio (i : Fin k) : (nominalPrefix E i:ℝ)/(Schedule.a i:ℝ)-1 ≤ θ := by
    dsimp [θ]
    linarith only [hprefix i,exp_excess_le hx0 hx]
  have hθ : 0≤θ := add_nonneg (mul_nonneg (Real.exp_pos _).le hx0) (hε0 k)
  constructor
  · intro i hi
    have hP : (Schedule.vertexFraction i:ℝ) ≤ (finiteEarlyP k (Schedule.expT k):ℝ) := by
      rw [← finiteEarlyP_stage hk i hi]
      exact_mod_cast finiteEarlyP_antitone hk (pow_pos (Schedule.w_pos hk) _)
        (Schedule.expT_le_u_of_early hk i hi) (Schedule.u_le_one hk i)
    have ha : 0 < (Schedule.a i:ℝ) := by exact_mod_cast Schedule.a_pos hk i
    have h₀ : (nominalPrefix E i:ℝ)/(Schedule.a i:ℝ) ≤ Real.exp (1/50)+ε k := by
      linarith only [hprefix i,Real.exp_le_exp.mpr hx]
    have hp0 : 0 ≤ (Schedule.vertexFraction i:ℝ) := by
      rw [← finiteEarlyP_stage hk i hi]
      exact_mod_cast finiteEarlyP_nonneg hk (pow_pos (Schedule.w_pos hk) _) (Schedule.u_le_one hk i)
    have h := (mul_le_mul h₀ (add_le_add le_rfl hP) (by linarith : 0≤1+(Schedule.vertexFraction i:ℝ))
      (add_nonneg (Real.exp_pos _).le (hε0 k))).trans hTopB
    apply (Rat.cast_le (K := ℝ)).mp
    unfold Schedule.A
    push_cast
    have h' := mul_le_mul_of_nonneg_right h ha.le
    have he : (nominalPrefix E i:ℝ)/(Schedule.a i:ℝ)*(1+(Schedule.vertexFraction i:ℝ))*(Schedule.a i:ℝ) =
        (nominalPrefix E i:ℝ)*(1+(Schedule.vertexFraction i:ℝ)) := by field_simp [ha.ne']
    rw [he] at h'
    exact h'
  · have h := local_loss_average_bound hk E hθ hRatio
    change _ ≤ limitLossCoeff * Real.exp (1/50)*x+e k
    have h₁ := (mul_le_mul_of_nonneg_right (le_abs_self (localLossCoeff k-limitLossCoeff))
        (mul_nonneg (Real.exp_pos (1/50:ℝ)).le hx0)).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (Real.exp_pos (1/50:ℝ)).le hx1) (abs_nonneg _))
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (localLossCoeff k)) (hε0 k)
    dsimp [e,θ] at *
    nlinarith only [h,h₁,h₂]

end
end SubadditiveProphet.Budgets.TwoRecords
