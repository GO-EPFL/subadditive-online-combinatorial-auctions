import SubadditiveProphet.Budgets.TwoDateSelector
import SubadditiveProphet.Budgets.TwoInventory

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Construction CommonPartition
noncomputable section

variable {k q : ℕ}

/-- A diagonal or cross-column conflict would prescribe a hit in a frozen
column. There are at most three such partners for any fixed first date. -/
def badDatePairs (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k)) :
    Finset (Fin k × Fin k) :=
  F.filter fun p => p.1=p.2 ∨ W 0 p.1=W 1 p.2 ∨ W 1 p.1=W 0 p.2

private theorem badDatePairs_card (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k)) :
    (badDatePairs W F).card ≤ 3*k := by
  let M (i : Fin k) := (badDatePairs W F).filter fun p => p.1=i
  have hM (i : Fin k) : (M i).card ≤ 3 := by
    let R := F.filter fun p => p.1=i
    let A := R.filter fun p => p.1=p.2
    let B := R.filter fun p => W 0 p.1=W 1 p.2
    let C := R.filter fun p => W 1 p.1=W 0 p.2
    have hsub : M i ⊆ A∪B∪C := by
      intro p hp
      obtain ⟨hbad,hi⟩ := mem_filter.mp hp
      obtain ⟨hF,hh⟩ := mem_filter.mp hbad
      have hr : p∈R := mem_filter.mpr ⟨hF,hi⟩
      rcases hh with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
    have hA : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp r hr
      obtain ⟨hpR,hp₂⟩ := mem_filter.mp hp
      obtain ⟨hrR,hr₂⟩ := mem_filter.mp hr
      have hp₁ := (mem_filter.mp hpR).2
      have hr₁ := (mem_filter.mp hrR).2
      exact Prod.ext (hp₁.trans hr₁.symm) (hp₂.symm.trans (hp₁.trans (hr₁.symm.trans hr₂)))
    have hB : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp r hr
      obtain ⟨hpR,hp₂⟩ := mem_filter.mp hp
      obtain ⟨hrR,hr₂⟩ := mem_filter.mp hr
      have hp₁ := (mem_filter.mp hpR).2
      have hr₁ := (mem_filter.mp hrR).2
      have h := hp₁.trans hr₁.symm
      exact Prod.ext h ((W 1).injective (hp₂.symm.trans ((congrArg (W 0) h).trans hr₂)))
    have hC : C.card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp r hr
      obtain ⟨hpR,hp₂⟩ := mem_filter.mp hp
      obtain ⟨hrR,hr₂⟩ := mem_filter.mp hr
      have hp₁ := (mem_filter.mp hpR).2
      have hr₁ := (mem_filter.mp hrR).2
      have h := hp₁.trans hr₁.symm
      exact Prod.ext h ((W 0).injective (hp₂.symm.trans ((congrArg (W 1) h).trans hr₂)))
    have hU := card_union_le A B
    have hV := (card_le_card hsub).trans (card_union_le (A∪B) C)
    omega
  have hUnion : univ.biUnion M = badDatePairs W F := by
    ext p
    simp only [mem_biUnion,mem_univ,true_and,M,mem_filter]
    exact ⟨fun ⟨i,hi,_⟩=>hi,fun hp=>⟨p.1,hp,rfl⟩⟩
  rw [← hUnion]
  have h := card_biUnion_le_card_mul univ M 3 (fun i _ => hM i)
  simpa [Nat.mul_comm] using h

/-- Erase coincident stages and cross-column conflicts from an early
date-pair selector. -/
def legalDatePairs (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k)) :
    Finset (Fin k × Fin k) :=
  eraseSelectorDates F (twoCoincidenceDates W) \ badDatePairs W F

theorem legalDatePairs_subset (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k)) :
    legalDatePairs W F ⊆ F := sdiff_subset.trans (filter_subset _ _)

theorem legalDatePairs_symm (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k))
    (h : ∀ i j, (i,j)∈F ↔ (j,i)∈F) (i j : Fin k) :
    (i,j)∈legalDatePairs W F ↔ (j,i)∈legalDatePairs W F := by
  simp only [legalDatePairs,eraseSelectorDates,badDatePairs,mem_sdiff,mem_filter]
  rw [h i j]
  have e0 : i=j ↔ j=i := eq_comm
  have e1 : W 0 i=W 1 j ↔ W 1 j=W 0 i := eq_comm
  have e2 : W 1 i=W 0 j ↔ W 0 j=W 1 i := eq_comm
  simp only [e0,e1,e2]
  tauto

/-- Besides the usual coincident-date erasure, at most three pairs per
date can fail the cross-column admissibility test. -/
theorem legalDatePairs_weight_loss (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k))
    (hSymm : ∀ i j, (i,j) ∈ F ↔ (j,i) ∈ F)
    (L : ℕ) (hRow : ∀ i ∈ twoCoincidenceDates W, (F.filter (fun d => d.1=i)).card≤L)
    (f : Fin k × Fin k → ℝ) {K : ℝ} (hK : 0 ≤ K) (hf : ∀ d∈F, f d≤K) :
    (∑ p∈F, f p) - (∑ p∈legalDatePairs W F, f p) ≤
      2*((twoCoincidenceDates W).card:ℝ)*L*K+3*(k:ℝ)*K := by
  let G := eraseSelectorDates F (twoCoincidenceDates W)
  let S := legalDatePairs W F
  have hErase := erasedSelector_weight_le F (twoCoincidenceDates W) hSymm L hRow f hK hf
  have hSG : S ⊆ G := sdiff_subset
  have hStage := sum_sdiff (f := f) hSG
  have hBad : G \ S ⊆ badDatePairs W F := by
    intro d hd
    have hg := (mem_sdiff.mp hd).1
    by_contra hp
    exact (mem_sdiff.mp hd).2 (mem_sdiff.mpr ⟨hg,hp⟩)
  have hCard : ((G \ S).card:ℝ) ≤ 3*(k:ℝ) := by
    exact_mod_cast (card_le_card hBad).trans (badDatePairs_card W F)
  have hh := sum_le_sum (s := G \ S)
    (fun p hp => hf p (filter_subset _ _ (mem_sdiff.mp hp).1))
  rw [sum_const,nsmul_eq_mul] at hh
  have hProduct := mul_le_mul_of_nonneg_right hCard hK
  change (∑ p∈F, f p)-(∑ p∈G, f p) ≤ _ at hErase
  change (∑ p∈F, f p)-(∑ p∈S, f p) ≤ _
  linarith only [hStage,hh,hProduct,hErase]

end
end SubadditiveProphet.Budgets.TwoRecords
