import SubadditiveProphet.Refined.OuterInventory
import SubadditiveProphet.Budgets.BasicChoices

namespace SubadditiveProphet.Refined
open Finset Filter Topology CommonPartition
open Construction (inventoryMass inventoryLaw inventoryHits nearJointHitGoods)

noncomputable section

/-- The normalized actual price of a regular-record cover on the aligned grid. -/
def AlignedCoverBound (sizes : ℕ → Prop) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
  ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
    ∀ (J : Finset (RegularRecord k (k^12))), sizes J.card →
    (univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun R => R.val.leftover) →
    baseCover+3*complementaryCredit-e n ≤
      ((∑ R ∈ J, (finalMenu k (k^12)).price (some R) / Fintype.card (Good k (k^12)) : ℚ):ℝ)

theorem AlignedCoverBound.union {p q : ℕ → Prop} (hp : AlignedCoverBound p) (hq : AlignedCoverBound q) :
    AlignedCoverBound (fun n => p n ∨ q n) := by
  obtain ⟨a,ha,hA⟩ := hp
  obtain ⟨b,hb,hB⟩ := hq
  refine ⟨fun n => max (a n) (b n),by simpa using ha.max hb,?_⟩
  filter_upwards [hA,hB] with n hA hB
  dsimp only
  intro J hJ hcover
  exact hJ.elim (fun h => (sub_le_sub_left (le_max_left ..) _).trans (hA J h hcover))
    (fun h => (sub_le_sub_left (le_max_right ..) _).trans (hB J h hcover))

private theorem basicBudget_ambient [DecidableEq ι] {k q : ℕ} (hk : 0 < k)
    {J S : Finset ι} (h : S ⊆ J) (W : ι → Construction.Path k q) :
    basicBudget hk J W S = basicBudget hk S W S := by
  unfold basicBudget Budgets.deletionBudget
  rw [Construction.wholeHitProbability_inventory hk J S W h,
    Construction.wholeHitProbability_inventory hk S S W Subset.rfl]

def AlignedBasicBound (sizes : ℕ → Prop) (profile : ∀ k q : ℕ, (Finset (RegularRecord k q)) → Prop) : Prop := by
  classical
  exact ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
      ∀ (hk : 0 < k) (J : Finset (RegularRecord k (k^12))), sizes J.card → profile k (k^12) J →
        baseCover-e n ≤ (basicBudget hk J (fun j => j.val.witness) J:ℝ)

theorem aligned_middle_cover_of_basic_bounds
    (four : AlignedBasicBound (· = 4) (fun _ _ _ => True))
    (fiveSmall : AlignedBasicBound (· = 5) (fun k _ J =>
      ((Budgets.unanimousDates J (fun j => j.val.witness)).card:ℝ)/k < 26/100 ∧
      baseCover < (inventoryMass (nearJointHitGoods J (fun j => j.val.witness)):ℝ))) :
    AlignedCoverBound (fun n => 4 ≤ n ∧ n ≤ 7) := by
  classical
  obtain ⟨a,ha,hA⟩ := four
  obtain ⟨b,hb,hB⟩ := fiveSmall
  obtain ⟨c,hc,hC⟩ := uniform_harris_basic
  have hshift := (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  let e (n : ℕ) := max 0 (max (a n) (max (b n) (c (gridIndex n+2))))
  let eps (k : ℕ) : ℝ := 32/(k:ℝ)+2/(k:ℝ)^2
  have heps : Tendsto eps atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [eps,div_eq_mul_inv,inv_pow] using (h.const_mul (32:ℝ)).add ((h.pow 2).const_mul (2:ℝ))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e,Function.comp_def] using
      (tendsto_const_nhds (x := (0:ℝ))).max (ha.max (hb.max (hc.comp hshift)))
  have dh : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  have hp := SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const dh
  refine ⟨fun n => 2^7*e n+7*eps (gridIndex n+2),
    by simpa [Function.comp_def] using (he.const_mul ((2:ℝ)^7)).add ((heps.comp hshift).const_mul 7),?_⟩
  filter_upwards [hA,hB,hshift.eventually hC,hshift.eventually hp] with n hFour hFive hHarris hr
  dsimp only
  intro J hj hcover
  let k := gridIndex n+2
  let V (j : RegularRecord k (k^12)) := j.val.witness
  have hk : 1 < k := by dsimp [k]; omega
  have hk₀ : 0 < k := by omega
  let h := (Budgets.deletionBudget_ge_all_sizes (inventoryLaw k (k^12) hk₀) (inventoryHits J V)
    (baseOpeningOnGrid k-SubadditiveProphet.Schedule.c k)
    (fun S => averageBasicRebate S V) J 7 (le_max_left 0 _)
    (fun S j _ l _ => averageBasicRebate_mono (erase_subset j S) V l) (target := baseCover) (error := e n)
    (by
      intro S hsub hs _
      have h := hFour hk₀ S hs trivial
      rw [← basicBudget_ambient hk₀ hsub V] at h
      exact (sub_le_sub_left ((le_max_left ..).trans (le_max_right 0 _)) _).trans h)
    (by
      intro S hsub hlo hhi hHigh
      rw [Budgets.nearWholeHitProbability_subset hk₀ hsub V] at hHigh
      by_cases hs : S.card = 5 ∧ ((Budgets.unanimousDates S V).card:ℝ)/k < 26/100
      · have h := hFive hk₀ S hs.1 ⟨hs.2,hHigh⟩
        rw [← basicBudget_ambient hk₀ hsub V] at h
        exact (sub_le_sub_left ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right 0 _))) _).trans h
      · have h := hHarris hk₀ (k^12) (RegularRecord k (k^12)) S V hlo hhi
          (fun hcard => le_of_not_gt (fun hlt => hs ⟨hcard,hlt⟩)) hHigh.le
        change baseCover-c k ≤ (basicBudget hk₀ S V S:ℝ) at h
        rw [← basicBudget_ambient hk₀ hsub V] at h
        exact (sub_le_sub_left ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right 0 _))) _).trans h)
    J Subset.rfl hj.1 hj.2)
  change baseCover-(2:ℝ)^7*e n ≤ (basicBudget hk₀ J V J:ℝ) at h
  have hCost := (Rat.cast_le (K := ℝ)).mpr (full_cover_ge_basic_budget hk (Rat.cast_le.mp hr.le) J id hcover)
  rw [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,cast_finiteCredit] at hCost
  push_cast at hCost
  have hj' : (3:ℝ) ≤ J.card := by have := hj.1; exact_mod_cast (show 3 ≤ J.card by omega)
  have hcredit := mul_le_mul_of_nonneg_right hj' (show 0 ≤ complementaryCredit by norm_num [complementaryCredit])
  have hcard : (J.card:ℝ) ≤ 7 := by exact_mod_cast hj.2
  have herr := mul_le_mul_of_nonneg_right hcard (show 0 ≤ eps k by unfold eps; positivity)
  change baseCover+3*complementaryCredit-((2:ℝ)^7*e n+7*eps k) ≤ _
  unfold eps at herr ⊢
  push_cast
  simp only [id_eq] at hCost
  linarith only [h,hCost,hcredit,herr]

/-- Compose the finite cover branches on the aligned sequence. The named
hypotheses describe the particular cover cases still needed by the proof. -/
theorem upper_bound_of_aligned_cover_cases
    (small : AlignedCoverBound (fun n => n = 2 ∨ n = 3))
    (middle : AlignedCoverBound (fun n => 4 ≤ n ∧ n ≤ 7)) :
    HasStrictCompetitiveUpperBound cutoff := by
  have hshift := (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  obtain ⟨e,he,hInv⟩ := inventory_estimate_of_bounded_cover_budgets_along gridIndex gridIndex_tendsto (by
    intro N
    obtain ⟨a,ha,hA⟩ := small.union middle
    obtain ⟨b,hb,hB⟩ := uniform_large_cover_budget N
    refine ⟨fun n => max (a n) (b (gridIndex n+2)),by simpa [Function.comp_def] using ha.max (hb.comp hshift),?_⟩
    filter_upwards [hA,hshift.eventually hB] with n hA hB
    dsimp only
    intro J h2 hN hcover
    let k := gridIndex n+2
    by_cases h8 : 8 ≤ J.card
    · exact (sub_le_sub_left (le_max_right ..) _).trans
        (hB (k^12) (RegularRecord k (k^12)) J id h8 hN hcover)
    · exact (sub_le_sub_left (le_max_left ..) _).trans (hA J (by omega) hcover))
  exact upper_bound_of_inventory_estimate_along gridIndex gridIndex_tendsto e he hInv

end
end SubadditiveProphet.Refined
