import SubadditiveProphet.Market

/-! The type profile itself is a usable column for all the early buyers. -/
namespace SubadditiveProphet
open Finset
namespace CommonPartition

abbrev Column (k q : ℕ) := Fin k → Fin q
abbrev Good (k q : ℕ) := Column k q → Fin k

def slice {k q : ℕ} (column : Column k q) (i : Fin k) : Finset (Good k q) :=
  univ.filter fun word => word column = i

@[simp] theorem mem_slice {k q : ℕ} {word : Good k q} {column : Column k q} {i : Fin k} :
    word ∈ slice column i ↔ word column = i := by simp [slice]

def usable {k q : ℕ} (i : Fin k) (t : Fin q) (column : Column k q) : Prop :=
  column i = t

theorem common_column {k q : ℕ} (types : Fin k → Fin q) :
    ∃ column : Column k q, ∀ i, usable i (types i) column :=
  ⟨types, fun _ => rfl⟩

theorem slices_disjoint {k q : ℕ} (column : Column k q) {i j : Fin k} (h : i ≠ j) :
    Disjoint (slice column i) (slice column j) := by
  exact disjoint_left.mpr fun _ hi hj => h ((mem_slice.mp hi).symm.trans (mem_slice.mp hj))

theorem slices_cover {k q : ℕ} (column : Column k q) :
    univ.biUnion (slice column) = univ := by ext w; simp

theorem card_goods (k q : ℕ) :
    Fintype.card (Good k q) = k ^ (q ^ k) := by simp [Good, Column]

/-- Every symbol occurs equally often in a given column. -/
theorem slice_card {k q : ℕ} (column : Column k q) (i : Fin k) :
    (slice column i).card = k ^ (q ^ k - 1) := by
  have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (Fin k)) column
    (mem_univ i)
  simpa [slice,Column] using h

end CommonPartition
end SubadditiveProphet
