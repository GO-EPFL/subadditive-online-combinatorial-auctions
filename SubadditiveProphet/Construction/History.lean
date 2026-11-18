import SubadditiveProphet.Construction.Capacity
import SubadditiveProphet.Construction.Support

namespace SubadditiveProphet.Construction
open Finset CommonPartition
noncomputable section
variable {k q : ℕ} [NeZero k]

def protectedCols (s : Finset (Good k q)) := (sale_support s).choose

structure History (k q : ℕ) [NeZero k] where
  seen : Finset (Fin k)
  col : Fin k → Column k q
  sold : Fin k → Finset (Good k q)
  unique : Set.InjOn col seen
  inSlice : ∀ i ∈ seen, sold i ⊆ slice (col i) i
  separate : ∀ i ∈ seen, ∀ j ∈ seen, i ≠ j → Disjoint (sold i) (sold j)
  protects : ∀ i ∈ seen, ∀ j ∈ seen, i < j → col j ∉ protectedCols (sold i)

namespace History
variable (H : History k q)

def forbidden := H.seen.biUnion fun i => insert (H.col i) (protectedCols (H.sold i))

theorem forbidden_card : H.forbidden.card ≤ k*(1+3*k^7) := by
  calc
    _ ≤ ∑ i ∈ H.seen, (insert (H.col i) (protectedCols (H.sold i))).card := card_biUnion_le
    _ ≤ ∑ _i ∈ H.seen, (1+3*k^7) := by
      apply sum_le_sum
      intro i _
      have h := (sale_support (H.sold i)).choose_spec.1
      exact (card_insert_le ..).trans (by unfold protectedCols; omega)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using card_le_univ H.seen)

def credit : ℚ := ∑ i ∈ H.seen, (sliceValue i (H.col i)).value (H.sold i)

def Free (S : Finset (Good k q)) : Prop := ∀ i ∈ H.seen, Disjoint (H.sold i) S

def extend {i : Fin k} (hi : ∀ j ∈ H.seen, j < i) (w : Column k q) (hw : w ∉ H.forbidden)
    (T : Finset (Good k q)) (hT : T ⊆ slice w i) (fresh : H.Free T) : History k q := by
  classical
  have old (a : Fin k) (ha : a ∈ insert i H.seen) (hn : a ≠ i) : a ∈ H.seen :=
    (mem_insert.mp ha).resolve_left hn
  have hw' (j) (hj : j ∈ H.seen) : w ≠ H.col j ∧ w ∉ protectedCols (H.sold j) := by
    have h : w ∉ insert (H.col j) (protectedCols (H.sold j)) :=
      fun h => hw (mem_biUnion.mpr ⟨j,hj,h⟩)
    simpa only [mem_insert,not_or] using h
  refine ⟨insert i H.seen, Function.update H.col i w, Function.update H.sold i T, ?_,?_,?_,?_⟩
  · intro a ha b hb eq
    change a ∈ insert i H.seen at ha
    change b ∈ insert i H.seen at hb
    by_cases ea : a=i
    · subst a
      by_contra eb
      have hb' := old b hb (Ne.symm eb)
      exact (hw' b hb').1 (by simpa only [Function.update_self,Function.update_of_ne (Ne.symm eb)] using eq)
    · by_cases eb : b=i
      · subst b
        exact ((hw' a (old a ha ea)).1 (by simpa only [Function.update_self,Function.update_of_ne ea] using eq.symm)).elim
      · exact H.unique (old _ ha ea) (old _ hb eb) (by simpa only [Function.update_of_ne ea,Function.update_of_ne eb] using eq)
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simpa using hT
    · simpa [Function.update_of_ne (hi _ ha).ne] using H.inSlice a ha
  · intro a ha b hb ne
    by_cases ea : a=i
    · subst a
      simpa [Function.update_of_ne ne.symm] using (fresh _ (old b hb ne.symm)).symm
    · by_cases eb : b=i
      · subst b
        simpa [Function.update_of_ne ea] using fresh _ (old a ha ea)
      · simpa [Function.update_of_ne ea,Function.update_of_ne eb] using H.separate a (old _ ha ea) b (old _ hb eb) ne
  · intro a ha b hb hab
    have ea : a ≠ i := by
      rintro rfl
      have hb' := old b hb hab.ne.symm
      exact lt_asymm hab (hi _ hb')
    by_cases eb : b=i
    · subst b
      simpa [Function.update_of_ne ea] using (hw' a (old _ ha ea)).2
    · simpa [Function.update_of_ne ea,Function.update_of_ne eb] using
        H.protects a (old _ ha ea) b (old _ hb eb) hab

theorem extend_credit {i : Fin k} (hi : ∀ j ∈ H.seen, j < i) {w : Column k q}
    (hw : w ∉ H.forbidden) {T} (hT : T ⊆ slice w i) (fresh : H.Free T) :
    (H.extend hi w hw T hT fresh).credit = (sliceValue i w).value T+H.credit := by
  have hn : i ∉ H.seen := fun h => lt_irrefl _ (hi _ h)
  unfold credit
  simp only [extend, sum_insert hn,Function.update_self]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [Function.update_of_ne (hi _ hj).ne]

theorem finish (hall : ∀ i, i ∈ H.seen) :
    ∃ R : RegularRecord k q, recordCredit R.val = H.credit ∧
      ∀ S, H.Free S → S ⊆ R.val.leftover := by
  have hw := fun i j h => H.unique (hall i) (hall j) h
  let R : SalesRecord k q := ⟨⟨H.col,hw⟩, H.sold, fun i => H.inSlice i (hall i),
    fun i j => H.separate i (hall i) j (hall j)⟩
  have reg : R.regular := by
    intro J hJ _ i
    apply (sale_support (H.sold i)).choose_spec.2 _ _ hJ
    apply disjoint_left.mpr
    intro w hw hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    exact H.protects i (hall i) j (hall j) (mem_filter.mp hj).2 hw
  refine ⟨⟨R,reg⟩,?_,?_⟩
  · have h : H.seen = univ := eq_univ_iff_forall.mpr hall
    simp [recordCredit,credit,R,h]
  · intro S hS x hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hx'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx'
    exact disjoint_left.mp (hS i (hall i)) hi hx

end History
end
end SubadditiveProphet.Construction
