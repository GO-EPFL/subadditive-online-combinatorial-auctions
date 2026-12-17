import SubadditiveProphet.Refined.UnanimousBudget

namespace SubadditiveProphet.Refined

open Finset CommonPartition Filter Topology
open Construction (inventoryMass inventoryHits inventoryLaw nearJointHitGoods)
open Budgets (deletionBudget)

noncomputable section

/-- The Harris-bound part of the refined column budget, uniformly over all
families of five through seven records. Five records use this estimate above
the small unanimous-overlap region. -/
theorem uniform_harris_basic :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (W : ι → Construction.Path k q), 5 ≤ J.card → J.card ≤ 7 →
        (J.card = 5 → (26/100:ℝ) ≤ ((Budgets.unanimousDates J W).card:ℝ)/k) →
        baseCover ≤ (inventoryMass (nearJointHitGoods J W):ℝ) →
        baseCover-e k ≤ (basicBudget hk J W J:ℝ) := by
  obtain ⟨a,ha,hA⟩ := uniform_unanimous_basic_lower
  obtain ⟨b,hb,hB⟩ := Budgets.uniform_harris_hit_of_near_target 7 baseCover
  let ep (k : ℕ) : ℝ := |(baseOpeningOnGrid k:ℝ)-baseOpening|
  let ec (k : ℕ) : ℝ := |(SubadditiveProphet.Schedule.c k:ℝ)-c|
  have hp : Tendsto ep atTop (𝓝 0) := by
    have h := (openingOnGrid_tendsto.sub_const complementaryCredit).sub_const baseOpening
    simpa [ep,opening,baseOpeningOnGrid,cast_finiteCredit] using h.abs
  have hc : Tendsto ec atTop (𝓝 0) := by
    simpa [ec,SubadditiveProphet.Schedule.c,c] using
      ((SubadditiveProphet.Schedule.tendsto_r.const_sub (1:ℝ)).sub_const (1-r)).abs
  let e (k : ℕ) := 7*(ep k+ec k+|a k|)+|b k|
  refine ⟨e,by simpa [e] using (((hp.add hc).add ha.abs).const_mul (7:ℝ)).add hb.abs,?_⟩
  filter_upwards [hA,hB] with k hA hB hk q ι _ J W hlo hhi h5 hN
  let x : ℝ := ((Budgets.unanimousDates J W).card:ℝ)/k
  let t : ℝ := J.card
  have hJ : J.Nonempty := card_pos.mp (by omega)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast (show
    (Budgets.unanimousDates J W).card ≤ k by simpa using card_le_univ (Budgets.unanimousDates J W)))
  have hScalar := harris_budget ⟨hlo,hhi⟩ ⟨hx,hx'⟩ h5
  have hHit := hB q ι J W hJ hhi 0 le_rfl (by simpa only [sub_zero] using hN)
  have hHits : nearHitLower J.card x-b k ≤ (inventoryMass (Construction.jointHitGoods J W):ℝ) := by
    rw [neg_div] at hHit
    simpa only [sub_zero, nearHitLower, x, Budgets.hitCoefficient] using hHit
  have hReb := sum_le_sum (hA q ι J W)
  rw [sum_const,nsmul_eq_mul] at hReb
  change t*(unanimousBase x-(baseOpening-c)-a k) ≤
    ∑ j ∈ J, (averageBasicRebate J W j:ℝ) at hReb
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₇ : t ≤ 7 := by dsimp [t]; exact_mod_cast hhi
  have hP := neg_abs_le ((baseOpeningOnGrid k:ℝ)-baseOpening)
  have hC := le_abs_self ((SubadditiveProphet.Schedule.c k:ℝ)-c)
  have hOpening : baseOpening-c-(ep k+ec k) ≤
      (baseOpeningOnGrid k:ℝ)-SubadditiveProphet.Schedule.c k := by
    unfold ep ec
    linarith only [hP,hC]
  have hOpen := mul_le_mul_of_nonneg_left hOpening ht₀
  have hError := mul_le_mul_of_nonneg_right ht₇ (by unfold ep ec; positivity :
      0 ≤ ep k+ec k+|a k|)
  have hError' := mul_le_mul_of_nonneg_left (le_abs_self (a k)) ht₀
  unfold basicBudget deletionBudget
  rw [Construction.wholeHitProbability_inventory hk J J W Subset.rfl]
  push_cast
  change baseCover - e k ≤ t*((baseOpeningOnGrid k:ℝ)-SubadditiveProphet.Schedule.c k) +
    (inventoryMass (Construction.jointHitGoods J W):ℝ) + ∑ j ∈ J, (averageBasicRebate J W j:ℝ)
  change baseCover < t*unanimousBase x+nearHitLower J.card x at hScalar
  unfold e
  nlinarith only [hScalar,hHits,hReb,hOpen,hError,hError',le_abs_self (b k)]

end
end SubadditiveProphet.Refined
