import SubadditiveProphet.Refined.TwoPieces

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition
open Construction (sole opportunities)

noncomputable section
variable {k q : ℕ}

def complementaryDates (W : Fin 2 → Construction.Path k q) : Finset (Fin k × Fin k) := by
  classical
  exact univ.filter fun p => p.1 ∉ synchronousDates W ∧ p.2 ∉ synchronousDates W ∧
    ¬(Schedule.early p.1 ∧ Schedule.early p.2)

def crossColumnPairs (W : Fin 2 → Construction.Path k q) : Finset (Fin k × Fin k) :=
  univ.filter fun p => W 0 p.1 = W 1 p.2

/-- Cross-date column collisions affect at most one rival date per focal date. -/
theorem crossColumnPairs_card (W : Fin 2 → Construction.Path k q) : (crossColumnPairs W).card ≤ k := by
  have hInj : Set.InjOn Prod.fst (crossColumnPairs W : Set (Fin k × Fin k)) := by
    intro p hp r hr he
    have h₁ := (mem_filter.mp (show p ∈ crossColumnPairs W from hp)).2
    have h₂ := (mem_filter.mp (show r ∈ crossColumnPairs W from hr)).2
    have h := (W 1).injective (h₁.symm.trans ((congrArg (W 0) he).trans h₂))
    exact Prod.ext he h
  rw [← card_image_of_injOn hInj]
  simpa only [card_univ,Fintype.card_fin] using card_le_univ (image Prod.fst (crossColumnPairs W))

def solePairGoods (W : Fin 2 → Construction.Path k q) (p : Fin k × Fin k) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => sole (W 0) p.1 x ∧ sole (W 1) p.2 x

theorem solePairGoods_disjoint (W : Fin 2 → Construction.Path k q) {p r : Fin k × Fin k} (h : p ≠ r) :
    Disjoint (solePairGoods W p) (solePairGoods W r) := by
  classical
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨hp₁,hp₂⟩ := (mem_filter.mp hx).2
  obtain ⟨hr₁,hr₂⟩ := (mem_filter.mp hy).2
  exact h (Prod.ext ((hr₁ p.1).mp ((hp₁ p.1).mpr rfl)) ((hr₂ p.2).mp ((hp₂ p.2).mpr rfl)))

theorem designated_piece_excludes_outside_sole {R : Fin 2 → RegularRecord k q} (S : Finset (Fin k))
    (j : Fin 2) {i d : Fin k} {x : Good k q}
    (hi : i ∉ synchronousDates (twoPaths R)) (hE : ¬(Schedule.early i ∧ Schedule.early d))
    (hRival : sole (twoPaths R j.rev) d x) : x ∉ (baselinePieces R S j).piece i := by
  have hDiff : twoPaths R j.rev i ≠ twoPaths R j i := fun hh => hi ((reverse_eq_iff j i).mp hh)
  by_cases he : Schedule.early i
  · have hLate : ¬Schedule.early d := fun h => hE ⟨he,h⟩
    have hP : (baselinePieces R S j).rival i = some (.oneDate (twoPaths R j.rev)
        (legalEarlyDates (twoPaths R) j i)) := by simp [baselinePieces,baselineRival,hDiff,he]
    intro hx
    obtain ⟨_,_,h⟩ := ((baselinePieces R S j).realizes hP x).mp hx
    rcases h with h | ⟨t,ht,hSole⟩
    · exact h d ((hRival d).mpr rfl)
    · have htd := (hRival t).mp ((hSole t).mpr rfl)
      subst t
      exact hLate (mem_cleanEarlyDates.mp (mem_filter.mp ht).1).1
  · have hP : (baselinePieces R S j).rival i = some (.one (twoPaths R j.rev)) := by
      simp [baselinePieces,baselineRival,hDiff,he]
    intro hx
    obtain ⟨_,_,h⟩ := ((baselinePieces R S j).realizes hP x).mp hx
    exact h d ((hRival d).mpr rfl)

theorem sale_of_sole_hit {R : SalesRecord k q} {i : Fin k} {x : Good k q} (h : sole R.witness i x) :
    x ∈ univ.biUnion R.sold ↔ x ∈ R.sold i := by
  constructor
  · intro hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    have he := (h j).mp (mem_slice.mp (R.inSlice j hj))
    simpa only [he] using hj
  · exact fun hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

theorem no_ordinary_charge_on_outside_sole {R : Fin 2 → RegularRecord k q} (S : Finset (Fin k))
    (j : Fin 2) {i d : Fin k} {x : Good k q}
    (hi : i ∉ synchronousDates (twoPaths R)) (hE : ¬(Schedule.early i ∧ Schedule.early d))
    (hOwn : sole (twoPaths R j) i x) (hRival : sole (twoPaths R j.rev) d x) :
    x ∉ (baselinePieces R S j).charged := by
  intro hx
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
  have hMine := (baselinePieces R S j).unique_hit ht
  have he : t = i := (hOwn t).mp ((hMine t).mpr rfl)
  subst t
  exact designated_piece_excludes_outside_sole S j hi hE hRival (mem_sdiff.mp (mem_inter.mp ht).1).1

def outsideJointAt (W : Fin 2 → Construction.Path k q)
    (B : Fin 2 → Fin k → Finset (Good k q)) (p : Fin k × Fin k) : Finset (Good k q) :=
  solePairGoods W p ∩ (B 0 p.1 ∩ B 1 p.2)

def outsideJoint (W : Fin 2 → Construction.Path k q) (B : Fin 2 → Fin k → Finset (Good k q)) :
    Finset (Good k q) := (complementaryDates W).biUnion (outsideJointAt W B)

def unsoldJoint (R : Fin 2 → RegularRecord k q) (B : Fin 2 → Fin k → Finset (Good k q)) :
    Finset (Good k q) := outsideJoint (twoPaths R) B \ ((univ.biUnion (R 0).val.sold) ∪ (univ.biUnion (R 1).val.sold))

def outsideSale (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (B : Fin 2 → Fin k → Finset (Good k q)) (j : Fin 2) (i : Fin k) : Finset (Good k q) :=
  (B j i ∩ (R j).val.sold i) \ (baselinePieces R S j).piece i

theorem unsoldJoint_unused (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (B : Fin 2 → Fin k → Finset (Good k q)) {x : Good k q} (hx : x ∈ unsoldJoint R B) (j : Fin 2) :
    x ∈ opportunities (R j).val ∧ x ∉ univ.biUnion (R j).val.sold ∧ x ∉ (baselinePieces R S j).charged := by
  classical
  obtain ⟨hJ,hSold⟩ := mem_sdiff.mp hx
  obtain ⟨⟨s,t⟩,hp,hxP⟩ := mem_biUnion.mp hJ
  obtain ⟨hs,ht,hE⟩ := (mem_filter.mp hp).2
  obtain ⟨hS,hT⟩ := (mem_filter.mp (mem_inter.mp hxP).1).2
  have hm (j : Fin 2) (i : Fin k) (h : sole (twoPaths R j) i x) : x ∈ opportunities (R j).val :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_slice.mpr ((h i).mpr rfl)⟩
  fin_cases j
  · exact ⟨hm 0 s hS,fun h => hSold (mem_union_left _ h),
      no_ordinary_charge_on_outside_sole S 0 hs hE hS (by simpa [Fin.rev] using hT)⟩
  · exact ⟨hm 1 t hT,fun h => hSold (mem_union_right _ h),
      no_ordinary_charge_on_outside_sole S 1 ht (fun h => hE ⟨h.2,h.1⟩) hT (by simpa [Fin.rev] using hS)⟩

/-- Every joint-credit good is paid for by a sale in one of the
complementary unions or by the separate unused-goods count. -/
theorem outsideJoint_card_le_sales_add_unused (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (B : Fin 2 → Fin k → Finset (Good k q)) :
    (∑ p ∈ complementaryDates (twoPaths R), (outsideJointAt (twoPaths R) B p).card) ≤
      (∑ j : Fin 2, ∑ i : Fin k, (outsideSale R S B j i).card)+(unsoldJoint R B).card := by
  classical
  let V := (univ : Finset (Fin 2)).biUnion fun j => (univ : Finset (Fin k)).biUnion (outsideSale R S B j)
  have hSub : outsideJoint (twoPaths R) B ⊆ V ∪ unsoldJoint R B := by
    intro x hx
    by_cases h : x ∈ ((univ.biUnion (R 0).val.sold) ∪ (univ.biUnion (R 1).val.sold))
    · obtain ⟨⟨s,t⟩,hp,hxP⟩ := mem_biUnion.mp hx
      obtain ⟨hs,ht,hE⟩ := (mem_filter.mp hp).2
      obtain ⟨hxS,hB⟩ := mem_inter.mp hxP
      obtain ⟨hS,hT⟩ := (mem_filter.mp hxS).2
      obtain ⟨hB₁,hB₂⟩ := mem_inter.mp hB
      apply mem_union_left
      rcases mem_union.mp h with h | h
      · refine mem_biUnion.mpr ⟨0,mem_univ _,mem_biUnion.mpr ⟨s,mem_univ _,mem_sdiff.mpr ⟨?_,?_⟩⟩⟩
        · exact mem_inter.mpr ⟨hB₁,(sale_of_sole_hit hS).mp h⟩
        · exact designated_piece_excludes_outside_sole S 0 hs hE (by simpa [Fin.rev] using hT)
      · refine mem_biUnion.mpr ⟨1,mem_univ _,mem_biUnion.mpr ⟨t,mem_univ _,mem_sdiff.mpr ⟨?_,?_⟩⟩⟩
        · exact mem_inter.mpr ⟨hB₂,(sale_of_sole_hit hT).mp h⟩
        · exact designated_piece_excludes_outside_sole S 1 ht (fun h => hE ⟨h.2,h.1⟩) (by simpa [Fin.rev] using hS)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hV : V.card ≤ ∑ j : Fin 2, ∑ i : Fin k, (outsideSale R S B j i).card :=
    card_biUnion_le.trans (sum_le_sum (fun j _ => card_biUnion_le))
  have hJoint := card_biUnion (s := complementaryDates (twoPaths R)) (t := outsideJointAt (twoPaths R) B)
    (fun p _ r _ h => (solePairGoods_disjoint (twoPaths R) h).mono inter_subset_left inter_subset_left)
  exact hJoint.symm.le.trans ((card_le_card hSub).trans ((card_union_le ..).trans (add_le_add_left hV _)))

end
end SubadditiveProphet.Refined.TwoBaseline
