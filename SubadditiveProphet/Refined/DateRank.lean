import SubadditiveProphet.Budgets.DateExtrema

namespace SubadditiveProphet.Refined
open Finset

/-- The number of selected dates before a given date. -/
def prefixCount {k : ℕ} (E : Finset (Fin k)) (i : Fin k) : ℕ :=
  (E.filter fun j => j < i).card

private theorem prefixCount_lt_card {k : ℕ} {E : Finset (Fin k)} {i : Fin k} (hi : i ∈ E) :
    prefixCount E i < E.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩
  intro h
  have hh : i ∈ E.filter (· < i) := by rw [h]; exact hi
  exact lt_irrefl i (mem_filter.mp hh).2

private theorem prefixCount_strict {k : ℕ} {E : Finset (Fin k)} {i j : Fin k} (hi : i ∈ E) (hij : i < j) :
    prefixCount E i < prefixCount E j := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hij⟩
  · intro h
    have hh : i ∈ E.filter (· < i) := by rw [h]; exact mem_filter.mpr ⟨hi,hij⟩
    exact lt_irrefl i (mem_filter.mp hh).2

theorem prefixCount_add_complement {k : ℕ} (E : Finset (Fin k)) (i : Fin k) :
    prefixCount E i + prefixCount (univ \ E) i = i.val := by
  have h : (univ.filter fun j : Fin k => j < i) \ (E.filter fun j => j < i) =
      (univ \ E).filter (· < i) := by
    ext j
    simp only [mem_sdiff,mem_filter,mem_univ,true_and]
    tauto
  have hs : (E.filter fun j => j < i) ⊆ (univ.filter fun j : Fin k => j < i) :=
    filter_subset_filter _ (subset_univ _)
  have hcard := card_sdiff_add_card_eq_card hs
  rw [h] at hcard
  have hI : (univ.filter fun j : Fin k => j < i) = Iio i := by ext j; simp
  rw [hI,Fin.card_Iio] at hcard
  unfold prefixCount
  omega

/-- Keeping the order of nonunanimous dates and placing unanimous dates first
preserves the compressed rank of each retained date. -/
def packedDate {k : ℕ} (E : Finset (Fin k)) : (univ \ E : Finset (Fin k)) ↪ Fin k where
  toFun i := ⟨E.card + prefixCount (univ \ E) i, by
    have h := prefixCount_lt_card i.property
    have hc := card_sdiff_add_card_eq_card (subset_univ E)
    rw [card_univ,Fintype.card_fin] at hc
    omega⟩
  inj' := by
    intro i j he
    by_contra h
    have hh := Subtype.val_injective.ne h
    rcases lt_or_gt_of_ne hh with hl | hl
    · have h := prefixCount_strict i.property hl
      have he' := congrArg Fin.val he
      dsimp at he'
      omega
    · have h := prefixCount_strict j.property hl
      have he' := congrArg Fin.val he
      dsimp at he'
      omega

theorem packedDate_retains_rank {k : ℕ} (E : Finset (Fin k)) (i : (univ \ E : Finset (Fin k))) :
    i.val.val + E.card = (packedDate E i).val + prefixCount E i.val := by
  have h := prefixCount_add_complement E i.val
  change _ = E.card + prefixCount (univ \ E) i.val + prefixCount E i.val
  omega

theorem packedDate_image {k : ℕ} (E : Finset (Fin k)) :
    (univ : Finset (univ \ E : Finset (Fin k))).map (packedDate E) = Budgets.lateDates k E.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact Budgets.mem_lateDates.mpr (Nat.le_add_right ..)
  · have h := congrArg Finset.card (Budgets.lateDates_map_val k E.card)
    rw [card_map,Nat.card_Ico] at h
    rw [h,card_map,card_univ,Fintype.card_coe,card_sdiff_of_subset (subset_univ E),card_univ,Fintype.card_fin]

end SubadditiveProphet.Refined
