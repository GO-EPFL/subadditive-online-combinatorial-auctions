import SubadditiveProphet.Refined.ThreeDateLimit

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Finset
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

private theorem weight_positive_iff {k : ℕ} (p : GridTriple k) :
    0 < weight p ↔ selectedBin (p 0).1 (p 1).1 (p 2).1 := by
  simp [weight,gridWeight,binWeight,excess]

private theorem card_weight_positive (k : ℕ) :
    ((univ : Finset (GridTriple k)).filter (fun p => 0 < weight p)).card =
      (k/bins)^3 * totalCount := by
  rw [card_eq_sum_ones,sum_filter]
  simp_rw [weight_positive_iff]
  have h := Fintype.sum_equiv (tupleEquiv (GridDate k))
    (fun p => if selectedBin (p 0).1 (p 1).1 (p 2).1 then (1:ℕ) else 0)
    (fun p => if selectedBin p.1.1 p.2.1.1 p.2.2.1 then (1:ℕ) else 0) (fun _ => rfl)
  rw [h, ← grid_total_area, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]

/-- Erasing dates can only decrease the selected triple count. -/
theorem chosenDates_card_le {k : ℕ} (D : Finset (Fin k)) :
    (chosenDates D).card ≤ (k/bins)^3 * totalCount := by
  rw [chosenDates, card_map, ← card_weight_positive]
  exact card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩

private theorem positive_first_section {k : ℕ} (a : GridDate k) :
    ((univ : Finset (GridTriple k)).filter (fun p => p 0=a ∧ 0 < weight p)).card =
      (k/bins)^2 * rowCount[a.1.val]?.getD 0 := by
  rw [card_eq_sum_ones,sum_filter]
  simp_rw [weight_positive_iff]
  have h := Fintype.sum_equiv (tupleEquiv (GridDate k))
    (fun p => if p 0=a ∧ selectedBin (p 0).1 (p 1).1 (p 2).1 then (1:ℕ) else 0)
    (fun p => if p.1=a ∧ selectedBin p.1.1 p.2.1.1 p.2.2.1 then (1:ℕ) else 0) (fun _ => rfl)
  rw [h]
  rw [Fintype.sum_prod_type]
  have htail (b : GridDate k) :
      (∑ t : GridDate k × GridDate k,
        if b=a ∧ selectedBin b.1 t.1.1 t.2.1 then (1:ℕ) else 0) =
      ∑ d : GridDate k, ∑ e : GridDate k,
        if b=a ∧ selectedBin b.1 d.1 e.1 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
  have he (b : GridDate k) :
      (∑ d : GridDate k, ∑ e : GridDate k,
        if b=a ∧ selectedBin b.1 d.1 e.1 then 1 else 0) =
      if b=a then ∑ d : GridDate k, ∑ e : GridDate k,
        if selectedBin a.1 d.1 e.1 then 1 else 0 else 0 := by
    by_cases hb : b=a
    · subst b
      simp only [if_true,true_and]
    · simp only [hb,false_and,if_false,sum_const_zero]
  simp only [htail,he]
  rw [sum_ite_eq',if_pos (mem_univ _)]
  exact grid_section_area a

/-- A fixed actual date has no larger section than its mesh bin. -/
theorem chosenDates_section_card_le {k : ℕ} (D : Finset (Fin k))
    (a : GridDate k) (j : Fin 3) :
    ((chosenDates D).filter (fun p => p j = decodeDate a)).card ≤
      (k/bins)^2 * rowCount[a.1.val]?.getD 0 := by
  let S := (univ : Finset (GridTriple k)).filter (fun p => p j=a ∧ 0 < weight p)
  have hsub : (chosenDates D).filter (fun p => p j = decodeDate a) ⊆ S.map (dateTuple k) := by
    intro p hp
    obtain ⟨hP,hj⟩ := mem_filter.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hP
    exact Finset.mem_map.mpr ⟨v,mem_filter.mpr
      ⟨mem_univ _,decodeDate_injective hj,(mem_filter.mp hv).2.1⟩,rfl⟩
  have hc := card_le_card hsub
  rw [card_map] at hc
  have hswap : S.card =
      ((univ : Finset (GridTriple k)).filter (fun p => p 0=a ∧ 0 < weight p)).card := by
    apply Finset.card_bijective (swapCoordinates j) (swapCoordinates j).bijective
    intro p
    simp [S, swap_at_zero, weight_swap]
  rw [hswap,positive_first_section] at hc
  exact hc

end SubadditiveProphet.Refined.ThreeDateCertificate
