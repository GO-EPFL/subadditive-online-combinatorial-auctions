import SubadditiveProphet.Refined.ThreeDateNet
import SubadditiveProphet.Refined.ThreeReturnRates
import SubadditiveProphet.Refined.ThreeCoverPlan

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction
open ThreeDateCertificate
open SubadditiveProphet.Budgets.ThreeInventory (rivals all_test_count commonFraction pairOnlyFraction commonDates pairDates)
open SubadditiveProphet.Budgets.ThreeSelector (selectorSection selectorSection_card)
open scoped BigOperators

variable {k q : ℕ}

noncomputable def smoothBreakpoint (i : Fin k) : ℝ :=
  (if Schedule.early i then (21/16:ℝ) else 1)*r*Real.exp (-((i.val:ℝ)/k))

theorem endpoint_le_smooth_breakpoint (a : GridDate k) :
    (endpointBound a.1.val:ℝ) ≤ smoothBreakpoint (decodeDate a) := by
  have h := stage_breakpoint_lower a
  have hkR : (0:ℝ)<k := by exact_mod_cast Nat.zero_lt_of_lt (decodeDate a).isLt
  have hE : Real.exp (-((((decodeDate a).val+1:ℕ):ℝ))/k) ≤ Real.exp (-(((decodeDate a).val:ℝ)/k)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (decodeDate a).val) hkR.le)
  have hFactor : (0:ℝ) ≤ ThreeDateCertificate.earlyFactor a.1.val := by unfold ThreeDateCertificate.earlyFactor; split_ifs <;> norm_num
  refine h.trans ((mul_le_mul_of_nonneg_left hE (mul_nonneg hFactor (Real.exp_pos _).le)).trans_eq ?_)
  unfold smoothBreakpoint ThreeDateCertificate.earlyFactor
  by_cases hEarly : a.1.val<30
  · simp only [if_pos hEarly,if_pos ((early_iff a).mpr hEarly)]
    norm_num [r]
  · have hNo : ¬Schedule.early (decodeDate a) := fun h => hEarly ((early_iff a).mp h)
    simp only [if_neg hEarly,if_neg hNo]
    norm_num [r]

private theorem real_selector_sections (F : Finset (Fin 3 → Fin k)) (j : Fin 3) (f : Fin k → ℝ) :
    (∑ i, ((selectorSection F j (rivals j).1 (rivals j).2 i).card:ℝ)*f i) =
      ∑ p ∈ F, f (p j) := by
  classical
  have hDistinct := (by decide : ∀ j : Fin 3, j≠(rivals j).1 ∧ j≠(rivals j).2 ∧
    (rivals j).1≠(rivals j).2) j
  have h (i : Fin k) : ((selectorSection F j (rivals j).1 (rivals j).2 i).card:ℝ)*f i =
      ∑ _p ∈ F.filter (fun p => p j=i), f i := by
    rw [selectorSection_card F j (rivals j).1 (rivals j).2 hDistinct.1 hDistinct.2.1 hDistinct.2.2,
      sum_const,nsmul_eq_mul]
  simp_rw [h,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [eq_comm]

noncomputable def stageSelectorCredit (F : Finset (Fin 3 → Fin k)) (i : Fin k) : ℝ :=
  r^3*smoothBreakpoint i*
    (∑ j : Fin 3, ((selectorSection F j (rivals j).1 (rivals j).2 i).card:ℝ)/(k:ℝ)^2)

theorem stageSelectorCredit_sum (F : Finset (Fin 3 → Fin k)) :
    (∑ i, stageSelectorCredit F i)/(k:ℝ) =
      r^3*(∑ p ∈ F, ∑ j : Fin 3, smoothBreakpoint (p j))/(k:ℝ)^3 := by
  unfold stageSelectorCredit
  have he (i : Fin k) : r^3*smoothBreakpoint i*
      (∑ j : Fin 3, ((selectorSection F j (rivals j).1 (rivals j).2 i).card:ℝ)/(k:ℝ)^2) =
      (r^3/(k:ℝ)^2)*(∑ j : Fin 3, ((selectorSection F j (rivals j).1 (rivals j).2 i).card:ℝ)*smoothBreakpoint i) := by
    rw [←sum_div,←sum_mul]
    ring
  simp_rw [he]
  rw [← mul_sum,sum_comm]
  simp_rw [real_selector_sections]
  rw [sum_comm]
  have hc : ((k:ℝ)^3)⁻¹ = ((k:ℝ)^2)⁻¹*(k:ℝ)⁻¹ := by
    rw [pow_succ,mul_inv_rev,mul_comm]
  simp only [div_eq_mul_inv,hc]
  ring

set_option maxRecDepth 5000 in
/-- The clean-selector surplus after subtracting its actual all-hit return,
uniform over the actual three records. -/
theorem uniform_actual_selector_net :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
        let D := overlapDates W
        let F := chosenDates D
        let x := commonFraction W
        let y := pairOnlyFraction W
        2*x+y≤1/10 →
        (725/1000000:ℝ)-(266/10000:ℝ)*x-(182/10000:ℝ)*y-e k ≤
          (∑ i, stageSelectorCredit F i)/(k:ℝ)-(inventoryMass (soleTripleGoods W F):ℝ) := by
  obtain ⟨e,he,hE⟩ := uniform_survival_with_removed_tests
  let err (k : ℕ) := r^3*|selectorError k|+e k+9/(k:ℝ)
  have hmesh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (9:ℝ)
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos (-1)).le _
  refine ⟨err,by simpa [err,div_eq_mul_inv] using
    (((selectorError_tendsto.abs).const_mul (r^3)).add he).add hmesh,?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨by unfold err; positivity [hE'.1],?_⟩
  intro q W
  dsimp only
  intro hNear
  let D := overlapDates W
  let F := chosenDates D
  let x := commonFraction W
  let y := pairOnlyFraction W
  have hTri := SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hk
  have hD : (D.card:ℝ)/k≤x+y := by
    unfold D overlapDates x y commonFraction pairOnlyFraction
    rw [card_union_of_disjoint (SubadditiveProphet.Budgets.ThreeInventory.common_pair_disjoint W),
      Nat.cast_add,add_div]
  have hNet := finite_stage_net_gain hk D smoothBreakpoint endpoint_le_smooth_breakpoint hTri.1 hTri.2.1 hNear hD
  have hF : (F.card:ℝ)/(k:ℝ)^3≤1 := by
    have h := card_le_univ F
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
    exact (div_le_one (pow_pos hkR _)).mpr (by exact_mod_cast h)
  have hC : overlapTestCount univ W≤3*k := by
    have h := all_test_count W
    have hh : (overlapTestCount univ W:ℝ) ≤ 3*k := by linarith only [h,
      (Nat.cast_nonneg (commonDates W).card : (0:ℝ)≤_), (Nat.cast_nonneg (pairDates W).card : (0:ℝ)≤_)]
    exact_mod_cast hh
  have hPow := (abs_le.mp (hE'.2 _ hC 3 (by decide))).2
  have hExp : Real.exp (-(overlapTestCount univ W:ℝ)/k)=r^3*Real.exp (2*x+y) :=
    CoverPlan.all_exp_rate W hk
  rw [hExp] at hPow
  have hRet := (Rat.cast_le (K:=ℝ)).mpr (soleTriple_mass_approx hk W F
    (fun _ ht => chosenDates_clean_paths W ht))
  push_cast at hRet
  have hRet' := (abs_le.mp hRet).2
  rw [show (1/(k:ℝ))^3=1/(k:ℝ)^3 by rw [one_div,inv_pow,one_div]] at hRet'
  rw [mul_one_div] at hRet'
  change (inventoryMass (soleTripleGoods W F):ℝ)-
    ((F.card:ℝ)/(k:ℝ)^3)*(SubadditiveProphet.Schedule.w k:ℝ)^(overlapTestCount univ W-3) ≤ 9/(k:ℝ) at hRet'
  change (725/1000000:ℝ)-(266/10000:ℝ)*x-(182/10000:ℝ)*y-r^3*selectorError k <
    r^3*((∑ t ∈ F, ∑ j, smoothBreakpoint (t j))/(k:ℝ)^3-
      ((F.card:ℝ)/(k:ℝ)^3)*Real.exp (2*x+y)) at hNet
  have hScale := mul_le_mul_of_nonneg_left hPow
    (show 0≤(F.card:ℝ)/(k:ℝ)^3 by positivity)
  have hL := mul_le_of_le_one_left hE'.1 hF
  change _ ≤ (∑ i, stageSelectorCredit F i)/(k:ℝ)-_
  rw [stageSelectorCredit_sum]
  unfold err
  have hErr := mul_le_mul_of_nonneg_left (le_abs_self (selectorError k)) hr
  change (725/1000000:ℝ)-(266/10000:ℝ)*x-(182/10000:ℝ)*y-
    (r^3*|selectorError k|+e k+9/(k:ℝ)) ≤
      r^3*(∑ t ∈ F, ∑ j, smoothBreakpoint (t j))/(k:ℝ)^3-(inventoryMass (soleTripleGoods W F):ℝ)
  simp only [div_eq_mul_inv] at hRet' hScale hNet hL hErr ⊢
  nlinarith only [hNet,hRet',hScale,hL,hErr]

end SubadditiveProphet.Refined.ThreeRecords
