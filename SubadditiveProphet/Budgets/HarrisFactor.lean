import SubadditiveProphet.Budgets.HarrisTests
import SubadditiveProphet.Construction.ConditionalHits

/-! Exact conditioning on the absence of a positive common test. -/
namespace SubadditiveProphet.Budgets
open Finset IndependentTests
noncomputable section

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem common_hit_all (J : Finset ι) (T : ι → Finset α) (C Z : Finset α)
    (hC : ∀ j ∈ J, C ⊆ T j) (hz : ¬ Disjoint Z C) : testHits J T Z = J := by
  unfold testHits
  apply filter_true_of_mem
  intro j hj h
  exact hz (h.mono_right (hC j hj))

omit [DecidableEq ι] in
private theorem testHits_remove_common (J : Finset ι) (T : ι → Finset α) (C Z : Finset α)
    (hz : Disjoint Z C) : testHits J T Z = testHits J (fun j => T j \ C) (Z \ C) := by
  ext j
  have hD : Disjoint Z (T j) ↔ Disjoint (Z \ C) (T j \ C) := by
    constructor
    · intro h
      exact h.mono sdiff_subset sdiff_subset
    · intro h
      apply disjoint_left.mpr
      intro b hb ht
      have hn : b ∉ C := fun hbC => disjoint_left.mp hz hb hbC
      exact disjoint_left.mp h (mem_sdiff.mpr ⟨hb,hn⟩) (mem_sdiff.mpr ⟨ht,hn⟩)
  simp only [testHits,mem_filter,hD]

omit [DecidableEq ι] in
private theorem testHits_sdiff_eq (J : Finset ι) (T : ι → Finset α) (C Z : Finset α) :
    testHits J (fun j => T j \ C) (Z \ C) = testHits J (fun j => T j \ C) Z := by
  ext j
  have hD : Disjoint (Z \ C) (T j \ C) ↔ Disjoint Z (T j \ C) := by
    constructor
    · intro h
      apply disjoint_left.mpr
      intro b hb ht
      exact disjoint_left.mp h (mem_sdiff.mpr ⟨hb,(mem_sdiff.mp ht).2⟩) ht
    · exact fun h => h.mono_left sdiff_subset
  simp only [testHits,mem_filter,hD]

theorem wholeHit_common_factor {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (J : Finset ι) (T : ι → Finset α) (C : Finset α) (hC : ∀ j ∈ J, C ⊆ T j) :
    let P : Law (Finset α) := independentHits p hp hp'
    wholeHitProbability P (testHits J T) J =
      1-(1-p)^C.card+(1-p)^C.card*wholeHitProbability P (testHits J fun j => T j \ C) J := by
  classical
  let E (Z : Finset α) := J ⊆ testHits J (fun j => T j \ C) Z
  let P : Law (Finset α) := independentHits p hp hp'
  change P.expect _ = 1-(1-p)^C.card+(1-p)^C.card*P.expect _
  have hfn :
      (fun Z : Finset α => if J ⊆ testHits J T Z then (1:ℚ) else 0) =
        fun Z => if ¬Disjoint Z C ∨ E (Z \ C) then 1 else 0 := by
    funext Z
    apply if_congr _ rfl rfl
    by_cases hz : Disjoint Z C
    · rw [testHits_remove_common J T C Z hz]
      simp [E,hz]
    · simp [common_hit_all J T C Z hC hz,hz]
  rw [hfn,independentHits_common_or_residual]
  simp only [E,testHits_sdiff_eq]
  apply congrArg (fun a : ℚ => 1-(1-p)^C.card+(1-p)^C.card*a)
  change P.expect _ = P.expect _
  congr 1

theorem nearWholeHit_common_factor {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (J : Finset ι) (T : ι → Finset α) (C : Finset α) (hC : ∀ j ∈ J, C ⊆ T j) :
    let P : Law (Finset α) := independentHits p hp hp'
    nearWholeHitProbability P (testHits J T) J =
      1-(1-p)^C.card+(1-p)^C.card*nearWholeHitProbability P (testHits J fun j => T j \ C) J := by
  classical
  let E (Z : Finset α) := (J \ testHits J (fun j => T j \ C) Z).card ≤ 1
  let P : Law (Finset α) := independentHits p hp hp'
  change P.expect _ = 1-(1-p)^C.card+(1-p)^C.card*P.expect _
  have hfn :
      (fun Z : Finset α => if (J \ testHits J T Z).card ≤ 1 then (1:ℚ) else 0) =
        fun Z => if ¬Disjoint Z C ∨ E (Z \ C) then 1 else 0 := by
    funext Z
    apply if_congr _ rfl rfl
    by_cases hz : Disjoint Z C
    · rw [testHits_remove_common J T C Z hz]
      simp [E,hz]
    · simp [common_hit_all J T C Z hC hz,hz]
  rw [hfn,independentHits_common_or_residual]
  simp only [E,testHits_sdiff_eq]
  apply congrArg (fun a : ℚ => 1-(1-p)^C.card+(1-p)^C.card*a)
  change P.expect _ = P.expect _
  congr 1

/-- A lower bound on the near-unanimous probability forces a corresponding
lower bound on the unanimous probability via the conditional Harris inequality. -/
theorem independent_harris_of_near {p : ℚ} [Fintype α]
    (hp : 0 ≤ p) (hp' : p < 1) (J : Finset ι) (hJ : J.Nonempty)
    (T : ι → Finset α) (C : Finset α) (d : ℕ)
    (hT : ∀ j ∈ J, (T j).card = d) (hC : ∀ j ∈ J, C ⊆ T j)
    (threshold : ℝ)
    (hNear : threshold ≤
      (nearWholeHitProbability (independentHits p hp hp'.le) (testHits J T) J : ℝ)) :
    let u : ℝ := (1-(p:ℝ))^C.card
    let r₀ : ℝ := (1-(p:ℝ))^d
    let t : ℝ := J.card
    1-u+(u-r₀)/(u+(t-1)*r₀)*(threshold-1+u) ≤
      (wholeHitProbability (independentHits p hp hp'.le) (testHits J T) J : ℝ) := by
  let P : Law (Finset α) := independentHits p hp hp'.le
  let U : ι → Finset α := fun j => T j \ C
  let u : ℝ := (1-(p:ℝ))^C.card
  let r₀ : ℝ := (1-(p:ℝ))^d
  let t : ℝ := J.card
  let ph : ℝ := wholeHitProbability P (testHits J U) J
  let pn : ℝ := nearWholeHitProbability P (testHits J U) J
  have hz : 0 < (1-(p:ℝ)) := sub_pos.2 (by exact_mod_cast hp')
  have hz' : (1-(p:ℝ)) ≤ 1 := sub_le_self _ (by exact_mod_cast hp)
  have hc : C.card ≤ d := by
    obtain ⟨j,hj⟩ := hJ
    exact (card_le_card (hC j hj)).trans_eq (hT j hj)
  have ht : 1 ≤ t := by
    change (1:ℝ) ≤ (J.card:ℝ)
    exact_mod_cast (card_pos.mpr hJ : 1 ≤ J.card)
  have hu : 0 < u := pow_pos hz _
  have hr : 0 ≤ r₀ := pow_nonneg hz.le _
  have hru : r₀ ≤ u := pow_le_pow_of_le_one hz.le hz' hc
  have hcard (j : ι) (hj : j ∈ J) : (U j).card = d-C.card := by
    change (T j \ C).card = _
    rw [card_sdiff_of_subset (hC j hj),hT j hj]
  have hCov := (Rat.cast_le (K := ℝ)).2 (residualHarris hp hp'.le J hJ U _ hcard)
  have hAll := congrArg (fun v : ℚ => (v:ℝ)) (wholeHit_common_factor hp hp'.le J T C hC)
  have hNear' := congrArg (fun v : ℚ => (v:ℝ)) (nearWholeHit_common_factor hp hp'.le J T C hC)
  have hCard : 1 ≤ J.card := card_pos.mpr hJ
  push_cast [Nat.cast_sub hCard] at hCov
  push_cast at hAll hNear'
  change (1-(1-(p:ℝ))^(d-C.card))*(pn+(t-1)*ph) ≤ t*ph at hCov
  have he : (1-(p:ℝ))^(d-C.card) = r₀/u := by
    apply (eq_div_iff hu.ne').2
    change (1-(p:ℝ))^(d-C.card)*(1-(p:ℝ))^C.card=(1-(p:ℝ))^d
    rw [← pow_add,Nat.sub_add_cancel hc]
  rw [he] at hCov
  change (nearWholeHitProbability P (testHits J T) J : ℝ)=1-u+u*pn at hNear'
  change (wholeHitProbability P (testHits J T) J : ℝ)=1-u+u*ph at hAll
  change threshold ≤ (nearWholeHitProbability P (testHits J T) J : ℝ) at hNear
  rw [hNear'] at hNear
  have h := harris_eliminate (p := ph) (w := pn) (r₀ := r₀)
    (target := threshold) (hitError := 0) (correlationError := 0)
    ht hu hr hru (by simpa using hNear) (by simpa using hCov)
  rw [hAll]
  change 1-u+(u-r₀)/(u+(t-1)*r₀)*(threshold-1+u) ≤ 1-u+u*ph
  exact add_le_add le_rfl (by simpa using h)

end
end SubadditiveProphet.Budgets
