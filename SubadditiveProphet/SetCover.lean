import SubadditiveProphet.Market

/-! A weighted cover may extend outside the bundle being valued. -/
namespace SubadditiveProphet
open Finset
noncomputable section
variable {α ι : Type} [DecidableEq α] [Fintype ι]

structure CoverMenu (α ι : Type) [DecidableEq α] where
  piece : ι → Finset α
  price : ι → ℚ
  nonneg : ∀ i, 0 ≤ price i
  complete : ∀ a, ∃ i, a ∈ piece i

namespace CoverMenu
variable (C : CoverMenu α ι)

def covers (J : Finset ι) (S : Finset α) : Prop := S ⊆ J.biUnion C.piece

def coversOf (S : Finset α) : Finset (Finset ι) := by
  classical
  exact univ.filter fun J => C.covers J S

@[simp] theorem mem_coversOf {S : Finset α} {J : Finset ι} :
    J ∈ C.coversOf S ↔ C.covers J S := by classical simp [coversOf]

theorem coversOf_nonempty (S : Finset α) : (C.coversOf S).Nonempty := by
  refine ⟨univ, C.mem_coversOf.mpr ?_⟩
  intro a _
  obtain ⟨i, hi⟩ := C.complete a
  exact mem_biUnion.mpr ⟨i, mem_univ _, hi⟩

def cost (J : Finset ι) : ℚ := ∑ i ∈ J, C.price i

def value (S : Finset α) : ℚ := (C.coversOf S).inf' (C.coversOf_nonempty S) C.cost

theorem value_le_cost {S : Finset α} {J : Finset ι} (h : C.covers J S) :
    C.value S ≤ C.cost J := inf'_le _ (C.mem_coversOf.mpr h)

theorem optimal_cover (S : Finset α) :
    ∃ J, C.covers J S ∧ C.value S = C.cost J := by
  obtain ⟨J,hJ,h⟩ := exists_mem_eq_inf' (C.coversOf_nonempty S) C.cost
  exact ⟨J,C.mem_coversOf.mp hJ,h⟩

theorem value_nonneg (S : Finset α) : 0 ≤ C.value S := by
  obtain ⟨J,_,h⟩ := C.optimal_cover S
  rw [h]
  exact sum_nonneg fun i _ => C.nonneg i

@[simp] theorem value_empty : C.value ∅ = 0 := by
  apply le_antisymm _ (C.value_nonneg _)
  have h := C.value_le_cost (J := ∅) (S := ∅) (empty_subset _)
  simpa [cost] using h

theorem value_mono : Monotone C.value := by
  intro X Y hXY
  obtain ⟨J,hJ,h⟩ := C.optimal_cover Y
  exact (C.value_le_cost (hXY.trans hJ)).trans_eq h.symm

theorem value_subadditive (X Y : Finset α) :
    C.value (X ∪ Y) ≤ C.value X + C.value Y := by
  classical
  obtain ⟨A,hA,eA⟩ := C.optimal_cover X
  obtain ⟨B,hB,eB⟩ := C.optimal_cover Y
  have hAB : C.covers (A ∪ B) (X ∪ Y) := by
    intro a ha
    rw [union_biUnion]
    exact (mem_union.mp ha).elim (fun h => mem_union_left _ (hA h))
      (fun h => mem_union_right _ (hB h))
  rw [eA,eB]
  apply (C.value_le_cost hAB).trans
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := C.price)
  have hn : 0 ≤ ∑ i ∈ A ∩ B, C.price i := sum_nonneg fun i _ => C.nonneg i
  unfold cost
  linarith

def valuation : Valuation α where
  value := C.value
  normalized := C.value_empty
  monotone := C.value_mono
  subadditive := C.value_subadditive

/-- The leftover record alone is an admissible cover of any smaller inventory. -/
theorem value_le_piece {S : Finset α} (i : ι) (h : S ⊆ C.piece i) :
    C.value S ≤ C.price i := by
  have hc : C.covers {i} S := by simpa [covers] using h
  simpa [cost] using C.value_le_cost hc

end CoverMenu
end
end SubadditiveProphet
