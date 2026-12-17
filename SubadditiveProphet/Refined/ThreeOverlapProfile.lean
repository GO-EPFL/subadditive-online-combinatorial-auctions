import SubadditiveProphet.Refined.ThreeCoverChoices

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (rivals pairDates commonDates pairAgreement allSame pairOnly)
open scoped BigOperators

variable {k q : ℕ}

/-- All pair-only dates whose singleton has the specified record index. -/
noncomputable def singletonDates (W : Fin 3 → Construction.Path k q) (s : Fin 3) :
    Finset (Fin k) := by
  classical
  exact univ.filter (fun i => PairAt W i s)

theorem mem_singletonDates {W : Fin 3 → Construction.Path k q} {s : Fin 3} {i : Fin k} :
    i ∈ singletonDates W s ↔ PairAt W i s := by
  classical
  simp [singletonDates]

private theorem mem_commonDates' {W : Fin 3 → Construction.Path k q} {i : Fin k} :
    i ∈ commonDates W ↔ allSame W i := by
  classical
  simp [commonDates]

theorem singletonDates_common_disjoint (W : Fin 3 → Construction.Path k q) (s : Fin 3) :
    Disjoint (commonDates W) (singletonDates W s) := by
  apply disjoint_left.mpr
  intro i hCommon hS
  exact (mem_singletonDates.mp hS).distinct
    (SubadditiveProphet.Budgets.ThreeInventory.common_agreement W i hCommon _ _)

theorem singletonDates_disjoint (W : Fin 3 → Construction.Path k q)
    {s t : Fin 3} (hst : s ≠ t) : Disjoint (singletonDates W s) (singletonDates W t) := by
  apply disjoint_left.mpr
  intro i hs ht
  have h₁ := (mem_singletonDates.mp hs).shared
  have h₂ := (mem_singletonDates.mp hs).distinct
  have h₃ := (mem_singletonDates.mp ht).shared
  have h₄ := (mem_singletonDates.mp ht).distinct
  fin_cases s <;> fin_cases t <;> simp_all [rivals]

theorem pairDates_eq_singletonDates (W : Fin 3 → Construction.Path k q) :
    pairDates W = univ.biUnion (singletonDates W) := by
  classical
  ext i
  simp only [pairDates,mem_filter,mem_univ,true_and,mem_biUnion,mem_singletonDates]
  change (¬ allSame W i ∧ (W 0 i = W 1 i ∨ W 0 i = W 2 i ∨ W 1 i = W 2 i)) ↔ _
  constructor
  · rintro ⟨hn,h | h | h⟩
    · exact ⟨2,h,fun he => hn ⟨h,he.symm⟩⟩
    · exact ⟨1,h,fun he => hn ⟨he.symm,h⟩⟩
    · exact ⟨0,h,fun he => hn ⟨he,he.trans h⟩⟩
  · rintro ⟨s,h⟩
    have hShared := h.shared
    have hDiff := h.distinct
    fin_cases s <;> simp [rivals] at hShared hDiff <;> unfold allSame
    · exact ⟨fun h => hDiff h.1,Or.inr (Or.inr hShared)⟩
    · exact ⟨fun h => hDiff h.1.symm,Or.inr (Or.inl hShared)⟩
    · exact ⟨fun h => hDiff h.2.symm,Or.inl hShared⟩

/-- Rivals agree exactly on unanimous dates and dates at which the remaining
record is the singleton. The identity holds under any mask, including an
arbitrary prefix. -/
theorem coincidence_partition (W : Fin 3 → Construction.Path k q) (s : Fin 3)
    (D : Finset (Fin k)) :
    D.filter (fun i => W (rivals s).1 i = W (rivals s).2 i) = (D ∩ commonDates W) ∪ (D ∩ singletonDates W s) := by
  classical
  ext i
  simp only [mem_filter,mem_union,mem_inter,mem_singletonDates,mem_commonDates']
  constructor
  · rintro ⟨hi,hs⟩
    by_cases he : W s i = W (rivals s).1 i
    · left
      refine ⟨hi,?_⟩
      fin_cases s <;> simp [allSame,rivals] at he hs ⊢
      · exact ⟨he,he.trans hs⟩
      · exact ⟨he.symm,hs⟩
      · exact ⟨hs,he.symm⟩
    · exact Or.inr ⟨hi,hs,he⟩
  · rintro (⟨hi,hs⟩ | ⟨hi,hs⟩)
    · refine ⟨hi,?_⟩
      obtain ⟨ha,hb⟩ := hs
      fin_cases s
      · exact ha.symm.trans hb
      · exact hb
      · exact ha
    · exact ⟨hi,hs.shared⟩

theorem coincidence_count_partition (W : Fin 3 → Construction.Path k q) (s : Fin 3)
    (D : Finset (Fin k)) :
    pairCoincidenceCount (W (rivals s).1) (W (rivals s).2) D =
      (D ∩ commonDates W).card + (D ∩ singletonDates W s).card := by
  classical
  change (D.filter (fun i => W (rivals s).1 i = W (rivals s).2 i)).card = _
  rw [coincidence_partition,card_union_of_disjoint]
  exact (singletonDates_common_disjoint W s).mono inter_subset_right inter_subset_right

/-- Pair-only overlap fractions sum to their union under any date mask. -/
theorem singleton_count_partition (W : Fin 3 → Construction.Path k q) (D : Finset (Fin k)) :
    (∑ s : Fin 3, (D ∩ singletonDates W s).card) = (D ∩ pairDates W).card := by
  classical
  rw [pairDates_eq_singletonDates]
  have he : D ∩ univ.biUnion (singletonDates W) =
      univ.biUnion (fun s => D ∩ singletonDates W s) := by
    ext i
    simp only [mem_inter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨h,s,hs⟩
      exact ⟨s,h,hs⟩
    · rintro ⟨s,h,hs⟩
      exact ⟨h,s,hs⟩
  rw [he,card_biUnion]
  intro s _ t _ hst
  exact (singletonDates_disjoint W hst).mono inter_subset_right inter_subset_right

end SubadditiveProphet.Refined.ThreeRecords
