import SubadditiveProphet.HitAssociation

namespace SubadditiveProphet.IndependentTests
open Finset
noncomputable section

/-- A finite pattern of distinct prescribed hits and misses has the
product probability expected from independent Bernoulli tests. -/
theorem independentHits_expect_pattern {α : Type} [Fintype α] [DecidableEq α]
    {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hits misses : Finset α) (hd : Disjoint hits misses) :
    (independentHits p hp hp').expect
      (fun t => if hits ⊆ t ∧ Disjoint t misses then (1:ℚ) else 0) =
      p^hits.card*(1-p)^misses.card := by
  classical
  let free := (univ : Finset α) \ (hits ∪ misses)
  let eligible := (univ : Finset (Finset α)).filter fun t => hits ⊆ t ∧ Disjoint t misses
  have hf (t : Finset α) (ht : t ∈ eligible) : t \ hits ∈ free.powerset := by
    apply mem_powerset.mpr
    intro a ha
    obtain ⟨hat,han⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_univ _, by
      rintro hm
      exact (mem_union.mp hm).elim han (disjoint_left.mp (mem_filter.mp ht).2.2 hat)⟩
  have hg (t : Finset α) (ht : t ∈ free.powerset) : hits ∪ t ∈ eligible := by
    refine mem_filter.mpr ⟨mem_univ _,subset_union_left,?_⟩
    refine disjoint_left.mpr fun a ha hm => ?_
    rcases mem_union.mp ha with hh | ht'
    · exact disjoint_left.mp hd hh hm
    · exact (mem_sdiff.mp (mem_powerset.mp ht ht')).2 (mem_union_right _ hm)
  have hi (t : Finset α) (ht : t ∈ free.powerset) : Disjoint hits t := by
    refine disjoint_left.mpr fun a ha hta => ?_
    exact (mem_sdiff.mp (mem_powerset.mp ht hta)).2 (mem_union_left _ ha)
  have hcard : free.card + hits.card + misses.card = Fintype.card α := by
    have e := card_sdiff_add_card_eq_card (subset_univ (hits ∪ misses))
    rw [card_union_of_disjoint hd, card_univ] at e
    dsimp [free]
    omega
  simp only [Law.expect,independentHits,mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  change (∑ t ∈ eligible, independent p (Fintype.card α) t.card) = _
  calc
    _ = ∑ t ∈ free.powerset, independent p (Fintype.card α) (hits ∪ t).card := by
      refine sum_bij' (fun t _ => t \ hits) (fun t _ => hits ∪ t) hf hg
        (fun t ht => union_sdiff_of_subset (mem_filter.mp ht).2.1)
        (fun t ht => union_sdiff_cancel_left (hi t ht)) ?_
      intro t ht
      rw [union_sdiff_of_subset (mem_filter.mp ht).2.1]
    _ = ∑ t ∈ free.powerset, (p^hits.card*(1-p)^misses.card) *
        (p^t.card*(1-p)^(free.card-t.card)) := by
      apply sum_congr rfl
      intro t ht
      have hle := card_le_card (mem_powerset.mp ht)
      rw [independent,card_union_of_disjoint (hi t ht)]
      have he : Fintype.card α-(hits.card+t.card) = misses.card+(free.card-t.card) := by omega
      rw [he,pow_add,pow_add]
      ring
    _ = _ := by
      rw [← mul_sum,sum_pow_mul_eq_add_pow]
      ring

/-- Counting the same prescribed bits as misses instead changes the
Bernoulli probability by a factor equal to the specified hit-to-miss odds. -/
theorem independentHits_pattern_odds {α : Type} [Fintype α] [DecidableEq α]
    {p : ℚ} (hp : 0 ≤ p) (hp' : p < 1) (hits misses : Finset α)
    (hd : Disjoint hits misses) :
    (independentHits p hp hp'.le).expect
      (fun t => if hits ⊆ t ∧ Disjoint t misses then (1:ℚ) else 0) =
      (p/(1-p))^hits.card * (1-p)^(hits ∪ misses).card := by
  rw [independentHits_expect_pattern hp hp'.le hits misses hd,card_union_of_disjoint hd,pow_add,div_pow]
  have h : 1-p ≠ 0 := (sub_pos.mpr hp').ne'
  field_simp


/-- Mutually exclusive hit/miss patterns have additive probability. The
categorical comparison can be applied to the union indicator as a single
event, rather than separately to every date or date tuple. -/
theorem independentHits_expect_pattern_union {α ι : Type} [Fintype α] [DecidableEq α]
    [DecidableEq ι] {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (J : Finset ι)
    (hits misses : ι → Finset α)
    (hd : ∀ j ∈ J, Disjoint (hits j) (misses j))
    (hunique : ∀ t j l, j ∈ J → l ∈ J → hits j ⊆ t → Disjoint t (misses j) →
      hits l ⊆ t → Disjoint t (misses l) → j = l) :
    (independentHits p hp hp').expect
      (fun t => if ∃ j ∈ J, hits j ⊆ t ∧ Disjoint t (misses j) then (1:ℚ) else 0) =
      ∑ j ∈ J, p^(hits j).card*(1-p)^(misses j).card := by
  classical
  have h (t : Finset α) :
      (if ∃ j ∈ J, hits j ⊆ t ∧ Disjoint t (misses j) then (1:ℚ) else 0) =
      ∑ j ∈ J, if hits j ⊆ t ∧ Disjoint t (misses j) then 1 else 0 := by
    by_cases he : ∃ j ∈ J, hits j ⊆ t ∧ Disjoint t (misses j)
    · rw [if_pos he]
      obtain ⟨j,hj,hh,hm⟩ := he
      rw [sum_eq_single j (fun l hl hne => if_neg (fun h =>
          hne (hunique t l j hl hj h.1 h.2 hh hm))) (fun hnj => (hnj hj).elim)]
      exact (if_pos ⟨hh,hm⟩).symm
    · rw [if_neg he]
      symm
      exact sum_eq_zero (fun j hj => if_neg (fun hj' => he ⟨j,hj,hj'⟩))
  unfold Law.expect
  simp only [h,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact independentHits_expect_pattern hp hp' (hits j) (misses j) (hd j hj)

end
end SubadditiveProphet.IndependentTests
