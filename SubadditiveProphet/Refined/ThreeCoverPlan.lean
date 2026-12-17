import SubadditiveProphet.Refined.ThreeOverlapProfile
import SubadditiveProphet.Refined.ThreeDateFinite

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (rivals pairDates commonDates allSame pairOnly)
open SubadditiveProphet.Refined.ThreeDateCertificate (chosenDates chosenDates_clean)

variable {k q : ℕ}

noncomputable def overlapDates (W : Fin 3 → Construction.Path k q) : Finset (Fin k) :=
  commonDates W ∪ pairDates W

theorem clean_of_not_mem_overlapDates (W : Fin 3 → Construction.Path k q) {i : Fin k}
    (hi : i ∉ overlapDates W) : Function.Injective (fun j => W j i) := by
  classical
  have hc : ¬ allSame W i := by
    intro h
    exact hi (mem_union_left _ (by simpa [commonDates] using h))
  have hp : ¬ pairOnly W i := by
    intro h
    exact hi (mem_union_right _ (by simpa [pairDates] using h))
  have h01 : W 0 i ≠ W 1 i := fun h => hp ⟨hc,Or.inl h⟩
  have h02 : W 0 i ≠ W 2 i := fun h => hp ⟨hc,Or.inr (Or.inl h)⟩
  have h12 : W 1 i ≠ W 2 i := fun h => hp ⟨hc,Or.inr (Or.inr h)⟩
  intro a b he
  fin_cases a <;> fin_cases b <;>
    first | rfl | contradiction | exact (h01 he.symm).elim |
      exact (h02 he.symm).elim | exact (h12 he.symm).elim

set_option maxRecDepth 4096 in
theorem chosenDates_clean_paths (W : Fin 3 → Construction.Path k q)
    {t : Fin 3 → Fin k} (ht : t ∈ chosenDates (overlapDates W)) :
    ∀ j, Function.Injective (fun l => W l (t j)) := by
  intro j
  have hAvoid : t j ∉ overlapDates W :=
    (chosenDates_clean (overlapDates W) ht).1 j
  exact clean_of_not_mem_overlapDates W hAvoid

noncomputable def leastSingleton (W : Fin 3 → Construction.Path k q) : Fin 3 :=
  Classical.choose (exists_min_image univ (fun j => (singletonDates W j).card) univ_nonempty)

theorem leastSingleton_le (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    (singletonDates W (leastSingleton W)).card ≤ (singletonDates W j).card :=
  (Classical.choose_spec (exists_min_image univ (fun j => (singletonDates W j).card) univ_nonempty)).2
    j (mem_univ j)

theorem leastSingleton_at_most_average (W : Fin 3 → Construction.Path k q) :
    3*(singletonDates W (leastSingleton W)).card ≤ (pairDates W).card := by
  have h := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => leastSingleton_le W j)
  have he := singleton_count_partition W univ
  simp only [univ_inter] at he
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,he,Nat.cast_ofNat] at h
  exact h

/-- Rounding the requested length down selects a clean subset of the
correct size, losing less than one date of mass. -/
theorem exists_eligibleDates (W : Fin 3 → Construction.Path k q) (L : ℝ)
    (hk : 0 < k) (hL : 0 ≤ L)
    (hAvail : L ≤ 1-((overlapDates W).card:ℝ)/k) :
    ∃ F : Finset (Fin k), F ⊆ univ \ overlapDates W ∧
      (F.card:ℝ)/k ≤ L ∧ L-1/(k:ℝ) < (F.card:ℝ)/k := by
  classical
  let A := (univ : Finset (Fin k)) \ overlapDates W
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hA : (A.card:ℝ) = k-(overlapDates W).card := by
    have he := card_sdiff_of_subset (subset_univ (overlapDates W))
    rw [card_univ,Fintype.card_fin] at he
    unfold A
    rw [he,Nat.cast_sub (by simpa using card_le_univ (overlapDates W))]
  have hK : L*k ≤ (A.card:ℝ) := by
    rw [hA]
    have hMul := mul_le_mul_of_nonneg_right hAvail hkR.le
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hkR.ne'] at hMul
    exact hMul
  have hCard : ⌊L*k⌋₊ ≤ A.card := by
    exact_mod_cast (Nat.floor_le (mul_nonneg hL hkR.le)).trans hK
  obtain ⟨F,hFA,hF⟩ := exists_subset_card_eq hCard
  refine ⟨F,hFA,?_ ,?_⟩
  · apply (div_le_iff₀ hkR).2
    rw [hF]
    exact Nat.floor_le (mul_nonneg hL hkR.le)
  · apply (lt_div_iff₀ hkR).2
    rw [hF,sub_mul,div_mul_cancel₀ _ hkR.ne']
    have hlt := Nat.lt_floor_add_one (L*k)
    linarith only [hlt]

/-- One concrete refined policy uses the same clean eligible dates on both
members of each shared pair, removes all overlaps from the three-date
selector, and chooses a least-overlap singleton at unanimous pair actions. -/
noncomputable def makeCoverPlan (W : Fin 3 → Construction.Path k q)
    (common : Fin k → CommonAction) (paired : Fin k → Bool) (F : Finset (Fin k))
    (useTriples : Bool) : CoverPlan k :=
  ⟨(fun i => match common i with
    | .pair _ => .pair (leastSingleton W)
    | action => action),paired,F,
    if useTriples then chosenDates (overlapDates W) else ∅⟩

end SubadditiveProphet.Refined.ThreeRecords
