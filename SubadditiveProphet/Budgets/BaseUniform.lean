import SubadditiveProphet.Budgets.BaseAverages
import SubadditiveProphet.Budgets.ManyRecords
import SubadditiveProphet.Construction.SurvivalLimit

/-! Uniform finite-grid approximation of the continuum base rebate budget. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology
noncomputable section

private theorem w_limit : Tendsto (fun n => (Schedule.w n : ℝ)) atTop (𝓝 1) := by
  simpa [Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)

private theorem c_limit : Tendsto (fun n => (Schedule.c n : ℝ)) atTop (𝓝 c) := by
  simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)

private theorem boost_limit : Tendsto (fun n => (Schedule.boost n : ℝ)) atTop (𝓝 boost) := by
  have h := (((Schedule.tendsto_r.pow 3).const_mul (7/25 : ℝ)).mul c_limit).mul
    (Schedule.tendsto_expT.mul (Schedule.tendsto_expT.const_sub (1:ℝ)))
  convert h using 1
  · funext n
    simp [Schedule.boost]
    ring
  · unfold boost
    ring

theorem bumpAverage_limit : Tendsto (fun n => (bumpAverage n : ℝ)) atTop (𝓝 H) := by
  have hq :
      Tendsto (fun n : ℕ => (1-(Schedule.r n : ℝ)^2)/(1+(Schedule.w n:ℝ))) atTop
        (𝓝 ((1-r^2)/2)) := by
    simpa only [Pi.div_def, one_add_one_eq_two] using
      ((Schedule.tendsto_r.pow 2).const_sub (1:ℝ)).div (w_limit.const_add (1:ℝ)) (by norm_num)
  have h := ((((Schedule.tendsto_r.pow 3).mul c_limit).div_const (2:ℝ)).mul
    (c_limit.sub hq)).add (boost_limit.mul Schedule.date_limit)
  convert h using 1
  · funext n
    simp [bumpAverage]
    ring
  · unfold H c
    ring

theorem finiteJMax_limit : Tendsto (fun n => (finiteJMax n : ℝ)) atTop (𝓝 jMax) := by
  simpa [finiteJMax,jMax] using (((Schedule.tendsto_r.pow 3).mul c_limit).div_const (8:ℝ))

private theorem zero_one_sq_close {y u : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : |y^2-u^2| ≤ 2*|y-u| := by
  rw [show y^2-u^2=(y-u)*(y+u) by ring,abs_mul,abs_of_nonneg (add_nonneg hy hu),mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [hy',hu'] : y+u ≤ 2) (abs_nonneg _)

private theorem finite_tail_approximation {A B C A' B' C' y u : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) {E : ℝ}
    (hE : |y-u| ≤ E) :
    |(A'*y-B'*y^2+C')-(A*u-B*u^2+C)| ≤
      |A'-A|+|B'-B|+|C'-C|+(|A|+2*|B|)*E := by
  have hYa : |(A'-A)*y| ≤ |A'-A| := by
    rw [abs_mul,abs_of_nonneg hy]
    exact mul_le_of_le_one_right (abs_nonneg _) hy'
  have hYb : |(B'-B)*y^2| ≤ |B'-B| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy hy')
  have hAu : |A*(y-u)| ≤ |A| * E := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  have hBu : |B*(y^2-u^2)| ≤ 2*|B| * E := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left
      ((zero_one_sq_close hy hy' hu hu').trans (mul_le_mul_of_nonneg_left hE (by norm_num)))
      (abs_nonneg B)
    linarith only [h,show |B| * (2*E)=2*|B| * E by ring]
  let L := (A'-A)*y+A*(y-u)
  let R := (B'-B)*y^2+B*(y^2-u^2)
  rw [show A'*y-B'*y^2+C'-(A*u-B*u^2+C)=L-R+(C'-C) by unfold L R; ring]
  have hminus (a b : ℝ) : |a-b| ≤ |a|+|b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)
  have h := (abs_add_le (L-R) (C'-C)).trans (add_le_add (hminus L R) le_rfl)
  have hL : |L| ≤ |(A'-A)*y|+|A*(y-u)| := abs_add_le _ _
  have hR : |R| ≤ |(B'-B)*y^2|+|B*(y^2-u^2)| := abs_add_le _ _
  linarith only [h,hL,hR,hYa,hYb,hAu,hBu,show (|A|+2*|B|)*E=|A| * E+2*|B| * E by ring]

theorem lateBaseAverage_uniform :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ m ≤ k,
        |(lateBaseAverage k m:ℝ)-
          (2*r^3*(Real.exp (-(m:ℝ)/k)-r)-r^4*(Real.exp (-(m:ℝ)/k)^2-r^2)/2)| ≤ e k := by
  obtain ⟨E,hE,hclose⟩ := Schedule.uniform_survival_limit 1
  let A := 2*r^3
  let B := r^4/2
  let C := -A*r+B*r^2
  let a (k : ℕ) : ℝ := 2*(Schedule.r k : ℝ)^3/(Schedule.w k : ℝ)
  let b (k : ℕ) : ℝ := (Schedule.r k : ℝ)^4/((Schedule.w k : ℝ)*(1+(Schedule.w k : ℝ)))
  let c' (k : ℕ) : ℝ := -a k*(Schedule.r k:ℝ)+b k*(Schedule.r k:ℝ)^2
  have ha : Tendsto a atTop (𝓝 A) := by
    simpa [A,a,Pi.div_def] using (((Schedule.tendsto_r.pow 3).const_mul (2:ℝ)).div w_limit one_ne_zero)
  have hb : Tendsto b atTop (𝓝 B) := by
    simpa [B,b,Pi.div_def,one_add_one_eq_two] using
      (Schedule.tendsto_r.pow 4).div (w_limit.mul (w_limit.const_add (1:ℝ))) (by norm_num)
  have hc : Tendsto c' atTop (𝓝 C) :=
    (ha.neg.mul Schedule.tendsto_r).add (hb.mul (Schedule.tendsto_r.pow 2))
  let e (k : ℕ) := |a k-A|+|b k-B|+|c' k-C|+(|A|+2*|B|)*E k
  refine ⟨e,?_,?_⟩
  · simpa [e] using ((((ha.sub (tendsto_const_nhds (x := A))).abs.add
      ((hb.sub (tendsto_const_nhds (x := B))).abs)).add ((hc.sub (tendsto_const_nhds (x := C))).abs)).add
        (hE.const_mul (|A|+2*|B|)))
  · filter_upwards [hclose,eventually_ge_atTop 2] with k h hk m hm
    have hk₁ : 1 < k := hk
    let y := (Schedule.w k : ℝ)^m
    let u := Real.exp (-(m:ℝ)/k)
    have hw : 0 < (Schedule.w k : ℝ) := by exact_mod_cast Schedule.w_pos hk₁
    have hw' : (Schedule.w k : ℝ) ≤ 1 := by exact_mod_cast (Schedule.w_lt_one (by omega)).le
    have hu : 0 ≤ u := (Real.exp_pos _).le
    have hu' : u ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg m)) (Nat.cast_nonneg k))
    have h' : |y-u| ≤ E k := h m (by rw [one_mul]; exact hm)
    have hbound := finite_tail_approximation
      (A := A) (B := B) (C := C) (A' := a k) (B' := b k) (C' := c' k)
      (pow_nonneg hw.le _) (pow_le_one₀ hw.le hw') hu hu' h'
    have hL : (lateBaseAverage k m:ℝ) = a k*y-b k*y^2+c' k := by
      simp only [lateBaseAverage, c', a, b, y]
      push_cast
      have hden : 1+(Schedule.w k:ℝ) ≠ 0 := by linarith
      field_simp [hw.ne',hden]
      ring
    have hR : 2*r^3*(u-r)-r^4*(u^2-r^2)/2 = A*u-B*u^2+C := by
      unfold A B C
      ring
    change |(lateBaseAverage k m:ℝ)-(2*r^3*(u-r)-r^4*(u^2-r^2)/2)| ≤ e k
    rw [hL,hR]
    exact hbound

theorem nonunanimous_base_budget_uniform :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ E : Finset (Fin k),
        baseBudget (Real.exp (-(E.card:ℝ)/k))-(U-c)-e k ≤
          ((∑ i ∈ univ \ E, (Schedule.z i+Schedule.j i) : ℚ):ℝ)/k := by
  obtain ⟨err,hE,hclose⟩ := lateBaseAverage_uniform
  let e (k : ℕ) := err k+|(bumpAverage k:ℝ)-H|+|(finiteJMax k:ℝ)-jMax|
  refine ⟨e,?_,?_⟩
  · simpa [e] using ((hE.add ((bumpAverage_limit.sub (tendsto_const_nhds (x := H))).abs)).add
      ((finiteJMax_limit.sub (tendsto_const_nhds (x := jMax))).abs))
  · have h := Schedule.tendsto_expT.eventually_const_lt earlyExp_coarse.1
    filter_upwards [hclose,h,eventually_ge_atTop 2] with k hTail hExp hk E
    have hk₁ : 1 < k := hk
    have hT : 5/6 ≤ Schedule.expT k := by
      apply (Rat.cast_le (K := ℝ)).1
      push_cast
      exact hExp.le
    have hL := (Rat.cast_le (K := ℝ)).mpr (nonunanimous_average_ge hk₁ hT E)
    push_cast at hL
    push_cast
    have hcard : E.card ≤ k := by simpa using card_le_univ E
    let x : ℝ := (E.card:ℝ)/k
    let u := Real.exp (-(E.card:ℝ)/k)
    let tail := 2*r^3*(u-r)-r^4*(u^2-r^2)/2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx' : x ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hcard)
    have ht : -err k ≤ (lateBaseAverage k E.card:ℝ)-tail := (abs_le.mp (hTail E.card hcard)).1
    have hTail' : tail-err k ≤ (lateBaseAverage k E.card:ℝ) := by linarith only [ht]
    have hJ := mul_le_of_le_one_right (abs_nonneg ((finiteJMax k:ℝ)-jMax)) hx'
    have hJ' := mul_le_mul_of_nonneg_right (le_abs_self ((finiteJMax k:ℝ)-jMax)) hx
    have hJ'' := le_trans hJ' hJ
    have hJFinal : (finiteJMax k : ℝ)*(E.card:ℝ)/k ≤
        jMax*(E.card:ℝ)/k+|(finiteJMax k:ℝ)-jMax| := by
      dsimp [x] at hJ''
      rw [show
        ((finiteJMax k : ℝ)-jMax)*((E.card:ℝ)/k) =
          (finiteJMax k : ℝ)*(E.card:ℝ)/k-jMax*(E.card:ℝ)/k by ring] at hJ''
      linarith only [hJ'']
    have hH : H-|(bumpAverage k:ℝ)-H| ≤ (bumpAverage k:ℝ) := by
      linarith only [neg_abs_le ((bumpAverage k:ℝ)-H)]
    change baseBudget u-(U-c)-e k ≤ _
    calc
      _ = (tail-err k)+(H-|(bumpAverage k:ℝ)-H|)-
          (jMax*(E.card:ℝ)/k+|(finiteJMax k:ℝ)-jMax|) := by
        unfold baseBudget tail e u
        rw [Real.log_exp]
        ring
      _ ≤ _ := (sub_le_sub (add_le_add hTail' hH) hJFinal).trans hL

end
end SubadditiveProphet.Budgets
