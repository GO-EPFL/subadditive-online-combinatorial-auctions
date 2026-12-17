import SubadditiveProphet.CommonPartition

/-! Finite record restrictions and the item-by-item accounting behind deletion. -/
namespace SubadditiveProphet
open Finset
open CommonPartition
noncomputable section

/-- The projection of a sale indicator is the fraction of words in the same
coordinate fiber that sold. The denominator contains the word itself. -/
def projectIndicator {k q} (cols : Finset (Column k q)) (sold : Finset (Good k q))
    (word : Good k q) : ℚ :=
  let fiber := univ.filter fun z => ∀ ℓ ∈ cols, z ℓ = word ℓ
  ((fiber ∩ sold).card : ℚ) / fiber.card

structure SalesRecord (k q : ℕ) where
  witness : Fin k ↪ Column k q
  sold : Fin k → Finset (Good k q)
  inSlice : ∀ i, sold i ⊆ slice (witness i) i
  disjoint : ∀ i j, i ≠ j → Disjoint (sold i) (sold j)

namespace SalesRecord
variable {k q : ℕ} (R : SalesRecord k q)

def leftover : Finset (Good k q) := univ \ univ.biUnion R.sold

/-- Squaring the L² test keeps the finite menu rational. The width counts
the paths whose columns may participate in a projection. -/
def regularFor (width : ℕ) : Prop :=
  ∀ (J : Finset (Column k q)), J.card ≤ width*k → (∀ i, R.witness i ∈ J) →
    ∀ i : Fin k,
    let future := (univ.filter fun h => i < h).image R.witness
    (∑ x : Good k q, (projectIndicator J (R.sold i) x -
      projectIndicator (J \ future) (R.sold i) x)^2) /
      Fintype.card (Good k q) ≤ (1 / (k : ℚ)^3)^2

def regular : Prop := R.regularFor 3

end SalesRecord

/-- At an item, a charge for a unique unsold opportunity can use at most
one copy of the baseline loss for an all-hit item. -/
theorem capacity_with_charges {ι : Type} [DecidableEq ι]
    (records possible sold charged : Finset ι) (hs : sold ⊆ possible)
    (lost : charged ⊆ possible \ sold) (cover : sold ≠ records)
    (hp : possible ⊆ records) :
    sold.card + charged.card + (if possible = records then 1 else 0) ≤
      possible.card + (if possible = records ∧ charged.Nonempty then 1 else 0) := by
  have hcard := card_le_card lost
  have hd := card_sdiff_add_card_eq_card hs
  by_cases hall : possible = records
  · by_cases hcharge : charged.Nonempty
    · simp only [hall, hcharge, and_self, if_true] at *
      omega
    · have he := not_nonempty_iff_eq_empty.mp hcharge
      have hlt : sold.card < records.card :=
        card_lt_card (ssubset_of_subset_of_ne (hs.trans hp) cover)
      simp [hall,he]
      omega
  · simp [hall]
    omega

/-- Summing the itemwise accounting over an inventory gives a bound on total
sales and additional unsold opportunities. On an all-hit item an additional
charge can return at most the one sale already deducted from capacity. -/
theorem total_capacity_with_charges {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (items : Finset α) (records : Finset ι) (possible sold charged : ι → Finset α)
    (hPossible : ∀ j ∈ records, possible j ⊆ items)
    (hSold : ∀ j ∈ records, sold j ⊆ possible j)
    (hCharge : ∀ j ∈ records, charged j ⊆ possible j \ sold j)
    (hCover : ∀ x ∈ items, ∃ j ∈ records, x ∉ sold j) :
    (∑ j ∈ records, (sold j).card) + (∑ j ∈ records, (charged j).card) +
        (items.filter fun x => ∀ j ∈ records, x ∈ possible j).card ≤
      (∑ j ∈ records, (possible j).card) +
        (items.filter fun x => (∀ j ∈ records, x ∈ possible j) ∧
          ∃ j ∈ records, x ∈ charged j).card := by
  classical
  let atItem (F : ι → Finset α) (x : α) := records.filter fun j => x ∈ F j
  have counted (F : ι → Finset α) (hF : ∀ j ∈ records, F j ⊆ items) :
      (∑ x ∈ items, (atItem F x).card) = ∑ j ∈ records, (F j).card := by
    calc
      _ = ∑ x ∈ items, ∑ j ∈ records, if x ∈ F j then 1 else 0 := by
        simp only [atItem, card_eq_sum_ones, sum_filter]
      _ = ∑ j ∈ records, ∑ x ∈ items, if x ∈ F j then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [sum_ite_mem, inter_eq_right.mpr (hF j hj), card_eq_sum_ones]
  have step (x : α) (hx : x ∈ items) := capacity_with_charges records
    (atItem possible x) (atItem sold x) (atItem charged x)
    (by intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
      hSold j (mem_filter.mp hj).1 (mem_filter.mp hj).2⟩)
    (by
      intro j hj
      obtain ⟨hj,hxj⟩ := mem_filter.mp hj
      obtain ⟨hp,hn⟩ := mem_sdiff.mp (hCharge j hj hxj)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,hp⟩,fun hs => hn (mem_filter.mp hs).2⟩)
    (by
      obtain ⟨j,hj,hn⟩ := hCover x hx
      intro hall
      have hj' : j ∈ atItem sold x := hall ▸ hj
      exact hn (mem_filter.mp hj').2)
    (filter_subset _ _)
  have summed := sum_le_sum (s := items) step
  have allHit (x : α) : atItem possible x = records ↔ ∀ j ∈ records, x ∈ possible j := by
    exact filter_eq_self
  have hasCharge (x : α) : (atItem charged x).Nonempty ↔ ∃ j ∈ records, x ∈ charged j := by
    simp only [atItem, Finset.Nonempty, mem_filter]
  simpa only [allHit, hasCharge, sum_add_distrib, ← sum_filter, ← card_eq_sum_ones,
    counted possible hPossible, counted sold (fun j hj => (hSold j hj).trans (hPossible j hj)),
    counted charged (fun j hj => (hCharge j hj).trans (sdiff_subset.trans (hPossible j hj)))] using summed

theorem total_capacity_with_charges_and_extra {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (items extra : Finset α) (hExtra : extra ⊆ items)
    (records : Finset ι) (hTwo : 2 ≤ records.card) (possible sold charged : ι → Finset α)
    (hPossible : ∀ j ∈ records, possible j ⊆ items)
    (hSold : ∀ j ∈ records, sold j ⊆ possible j)
    (hCharge : ∀ j ∈ records, charged j ⊆ possible j \ sold j)
    (hCover : ∀ x ∈ items, ∃ j ∈ records, x ∉ sold j)
    (hUnused : ∀ x ∈ extra, ∀ j ∈ records, x ∈ possible j ∧ x ∉ sold j ∧ x ∉ charged j) :
    (∑ j ∈ records, (sold j).card) + (∑ j ∈ records, (charged j).card) +
        (items.filter fun x => ∀ j ∈ records, x ∈ possible j).card + extra.card ≤
      (∑ j ∈ records, (possible j).card) +
        (items.filter fun x => (∀ j ∈ records, x ∈ possible j) ∧
          ∃ j ∈ records, x ∈ charged j).card := by
  classical
  let atItem (F : ι → Finset α) (x : α) := records.filter fun j => x ∈ F j
  have counted (F : ι → Finset α) (hF : ∀ j ∈ records, F j ⊆ items) :
      (∑ x ∈ items, (atItem F x).card) = ∑ j ∈ records, (F j).card := by
    calc
      _ = ∑ x ∈ items, ∑ j ∈ records, if x ∈ F j then 1 else 0 := by
        simp only [atItem, card_eq_sum_ones, sum_filter]
      _ = ∑ j ∈ records, ∑ x ∈ items, if x ∈ F j then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [sum_ite_mem, inter_eq_right.mpr (hF j hj), card_eq_sum_ones]
  have ordinary (x : α) (hx : x ∈ items) := capacity_with_charges records
    (atItem possible x) (atItem sold x) (atItem charged x)
    (by intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
      hSold j (mem_filter.mp hj).1 (mem_filter.mp hj).2⟩)
    (by
      intro j hj
      obtain ⟨hj,hxj⟩ := mem_filter.mp hj
      obtain ⟨hp,hn⟩ := mem_sdiff.mp (hCharge j hj hxj)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,hp⟩,fun hs => hn (mem_filter.mp hs).2⟩)
    (by
      obtain ⟨j,hj,hn⟩ := hCover x hx
      intro hall
      have hj' : j ∈ atItem sold x := hall ▸ hj
      exact hn (mem_filter.mp hj').2)
    (filter_subset _ _)
  have allHit (x : α) : atItem possible x = records ↔ ∀ j ∈ records, x ∈ possible j := by
    exact filter_eq_self
  have hasCharge (x : α) : (atItem charged x).Nonempty ↔ ∃ j ∈ records, x ∈ charged j := by
    simp only [atItem, Finset.Nonempty, mem_filter]

  have step (x : α) (hx : x ∈ items) :
      (atItem sold x).card + (atItem charged x).card +
        (if atItem possible x = records then 1 else 0) + (if x ∈ extra then 1 else 0) ≤
      (atItem possible x).card +
        (if atItem possible x = records ∧ (atItem charged x).Nonempty then 1 else 0) := by
    by_cases he : x ∈ extra
    · have hP : atItem possible x = records := filter_eq_self.mpr (fun j hj => (hUnused x he j hj).1)
      have hS : atItem sold x = ∅ := filter_false_of_mem fun j hj => (hUnused x he j hj).2.1
      have hC : atItem charged x = ∅ := filter_false_of_mem fun j hj => (hUnused x he j hj).2.2
      simpa [hP,hS,hC,he] using hTwo
    · simpa only [if_neg he,add_zero] using ordinary x hx
  have summed := sum_le_sum (s := items) step
  have he : (items.filter fun x => x ∈ extra) = extra := by
    ext x
    exact ⟨fun hx => (mem_filter.mp hx).2, fun hx => mem_filter.mpr ⟨hExtra hx, hx⟩⟩
  simpa only [allHit, hasCharge, he, sum_add_distrib, ← sum_filter, ← card_eq_sum_ones,
    counted possible hPossible, counted sold (fun j hj => (hSold j hj).trans (hPossible j hj)),
    counted charged (fun j hj => (hCharge j hj).trans (sdiff_subset.trans (hPossible j hj)))] using summed


/-- For fixed goods, the set of deletions that leave an all-hit family. -/
theorem deletion_count {ι : Type} [DecidableEq ι] (J hits : Finset ι) (hJ : J.Nonempty) :
    (J.filter fun j => J.erase j ⊆ hits).card =
      (J.card-1) * (if J ⊆ hits then 1 else 0) +
      (if (J \ hits).card ≤ 1 then 1 else 0) := by
  classical
  by_cases h : J ⊆ hits
  · have hf : J.filter (fun j => J.erase j ⊆ hits) = J :=
      filter_true_of_mem fun i _ => (erase_subset i J).trans h
    have he : J \ hits = ∅ := sdiff_eq_empty_iff_subset.mpr h
    have hn := card_pos.mpr hJ
    simp [hf,h,he]
    omega
  · have hm : (J \ hits).Nonempty := sdiff_nonempty.mpr h
    obtain ⟨a,ha⟩ := hm
    have ha' := mem_sdiff.mp ha
    have hf (j) (hj : J.erase j ⊆ hits) : j = a := by
      by_contra hn
      exact ha'.2 (hj (mem_erase.mpr ⟨Ne.symm hn,ha'.1⟩))
    by_cases hone : (J \ hits).card ≤ 1
    · have hcard : (J \ hits).card = 1 := by have := card_pos.mpr (show (J \ hits).Nonempty from ⟨a,ha⟩); omega
      obtain ⟨b,hb⟩ := card_eq_one.mp hcard
      have hab : a = b := by simpa [hb] using ha
      subst b
      have he : J.erase a ⊆ hits := by
        intro z hz
        by_contra hmiss
        have hx : z ∈ J \ hits := mem_sdiff.mpr ⟨(mem_erase.mp hz).2,hmiss⟩
        exact (mem_erase.mp hz).1 (by simpa [hb] using hx)
      have hset : J.filter (fun j => J.erase j ⊆ hits) = {a} := by
        ext j
        simp only [mem_filter,mem_singleton]
        exact ⟨fun hj => hf j hj.2, fun e => e ▸ ⟨ha'.1,he⟩⟩
      simp [hset,h,hone]
    · have he : J.filter (fun j => J.erase j ⊆ hits) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have hj' := (mem_filter.mp hj).2
        apply hone
        have hsub : J \ hits ⊆ {j} := by
          intro z hz
          have hz' := mem_sdiff.mp hz
          by_contra hn
          exact hz'.2 (hj' (mem_erase.mpr ⟨fun e => hn (mem_singleton.mpr e),hz'.1⟩))
        simpa using card_le_card hsub
      simp [he,h,hone]

end
end SubadditiveProphet
