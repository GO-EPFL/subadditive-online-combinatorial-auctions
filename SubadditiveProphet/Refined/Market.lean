import SubadditiveProphet.Construction.Online
import SubadditiveProphet.Refined.Constants
import SubadditiveProphet.Refined.SelfDual

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (predecessors misses sole)

noncomputable section

namespace Schedule

abbrev early {k : ℕ} (i : Fin k) : Prop := 16 * (i.val + 1) ≤ 5*k

def breakpoint {k : ℕ} (i : Fin k) : ℚ :=
  SubadditiveProphet.Schedule.a i * (if early i then 21/16 else 1)

def plateau {k : ℕ} (i : Fin k) : ℚ :=
  let b := breakpoint i
  b^2 * (3 - 2*b)

/-- Local rebate divided by the survival factor. -/
def normalizedRebate {k : ℕ} (i : Fin k) (v : ℚ) : ℚ :=
  let b := breakpoint i
  min (b*(2-b)*v) (min (b^2*(1-b)+b*v) (plateau i))

def rebate {k : ℕ} (i : Fin k) (v : ℚ) : ℚ :=
  SubadditiveProphet.Schedule.lam i * normalizedRebate i v

def openingOnGrid (k : ℕ) : ℚ := (⌊opening * k⌋ : ℚ) / k

end Schedule

inductive RivalPiece (k q : ℕ) where
  | one (r : Construction.Path k q)
  | two (r t : Construction.Path k q)
  | three (r t u : Construction.Path k q)
  | sameColumn (r t : Construction.Path k q)
  | oneDate (r : Construction.Path k q) (dates : Finset (Fin k))
  | twoDates (r t : Construction.Path k q) (dates : Finset (Fin k × Fin k))
  | sharedAndOneDate (r t : Construction.Path k q) (dates : Finset (Fin k))

namespace RivalPiece
variable {k q : ℕ}

def admissible (i : Fin k) (col : Column k q) : RivalPiece k q → Prop
  | .one r => r i ≠ col
  | .two r t => r i ≠ col ∧ t i ≠ col
  | .three r t u => r i ≠ col ∧ t i ≠ col ∧ u i ≠ col
  | .sameColumn r t => r i = col ∧ t i = col
  | .oneDate r dates => r i ≠ col ∧ Schedule.early i ∧ ∀ j ∈ dates, Schedule.early j
  | .twoDates r t _ => r i ≠ col ∧ t i ≠ col
  | .sharedAndOneDate r t _ => r i = col ∧ t i ≠ col ∧ Schedule.early i

def accepts (i : Fin k) (x : Good k q) : RivalPiece k q → Prop
  | .one r => misses r x
  | .two r t => misses r x ∨ misses t x
  | .three r t u => misses r x ∨ misses t x ∨ misses u x
  | .sameColumn r t => ∀ j, j ≠ i → x (r j) ≠ j ∧ x (t j) ≠ j
  | .oneDate r dates => misses r x ∨ ∃ j ∈ dates, sole r j x
  | .twoDates r t dates =>
    misses r x ∨ misses t x ∨ ∃ pair ∈ dates, sole r pair.1 x ∧ sole t pair.2 x
  | .sharedAndOneDate r t dates =>
    misses t x ∨ ((∀ j, j ≠ i → x (r j) ≠ j) ∧ ∃ j ∈ dates, sole t j x)

end RivalPiece

def offered {k q : ℕ} (i : Fin k) (col : Column k q) (B : Finset (Good k q)) : Prop :=
  ∃ (s : Construction.Path k q) (p : RivalPiece k q), s i = col ∧ p.admissible i col ∧
    ∀ x, x ∈ B ↔ x col = i ∧ predecessors s i x ∧ p.accepts i x

def localMenu {k q : ℕ} (i : Fin k) (col : Column k q) :
    CoverMenu (Good k q) (Good k q ⊕ {B : Finset (Good k q) // offered i col B}) where
  piece
    | .inl x => {x}
    | .inr B => B.val
  price
    | .inl _ => 1 / ((slice col i).card : ℚ)
    | .inr B =>
      let mass := (B.val.card : ℚ) / (slice col i).card
      max 0 (mass - Schedule.normalizedRebate i mass)
  nonneg j := by cases j <;> positivity
  complete x := ⟨Sum.inl x, mem_singleton_self _⟩

def baseSliceValue {k q : ℕ} (i : Fin k) (col : Column k q) : Valuation (Good k q) := by
  classical
  let h : ℚ := (slice col i).card
  let survival := SubadditiveProphet.Schedule.lam i
  let hs := SubadditiveProphet.Schedule.lam_mem i
  let linear := (Valuation.cardinal (α := Good k q)).scale ((1 - survival) / h)
    (div_nonneg (sub_nonneg.mpr hs.2) (Nat.cast_nonneg _))
  let discounted := (localMenu i col).valuation.scale survival hs.1
  exact (((linear.add discounted).restrictTo (slice col i)).scale h (Nat.cast_nonneg _))

def sliceValue {k q : ℕ} (i : Fin k) (col : Column k q) : Valuation (Good k q) :=
  (baseSliceValue i col).proportional (slice col i)

theorem sliceValue_full {k q : ℕ} (i : Fin k) (col : Column k q) :
    (sliceValue i col).value (slice col i) = (baseSliceValue i col).value (slice col i) :=
  Valuation.proportionalValue_target _ _

theorem baseSliceValue_le_card {k q : ℕ} (i : Fin k) (col : Column k q) (S : Finset (Good k q)) :
    (baseSliceValue i col).value S ≤ ((S ∩ slice col i).card : ℚ) := by
  classical
  let H := slice col i
  let m : ℚ := H.card
  let n : ℚ := (S ∩ H).card
  let survival := SubadditiveProphet.Schedule.lam i
  have hm : 0 < m := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨fun _ => i, mem_slice.mpr rfl⟩
  have hc : (localMenu i col).value (S ∩ H) ≤ n * (1/m) := by
    apply Construction.singleton_bound (localMenu i col).valuation
    intro x _
    exact (localMenu i col).value_le_piece (Sum.inl x) Subset.rfl
  change m * (((1 - survival) / m) * n + survival * (localMenu i col).value (S ∩ H)) ≤ n
  calc
    _ ≤ m * (((1 - survival) / m) * n + survival * (n * (1/m))) := by
      gcongr
      exact (SubadditiveProphet.Schedule.lam_mem i).1
    _ = n := by field_simp; ring

theorem sliceValue_le_card {k q : ℕ} (i : Fin k) (col : Column k q) (S : Finset (Good k q)) :
    (sliceValue i col).value S ≤ ((S ∩ slice col i).card : ℚ) := by
  classical
  exact ((baseSliceValue i col).proportionalValue_le _ _).trans (by
    simpa only [inter_assoc, inter_self] using baseSliceValue_le_card i col (S ∩ slice col i))

def earlyBuyer {k q : ℕ} (i : Fin k) (hq : 0 < q) : Buyer (Good k q) :=
  Construction.sliceBuyer sliceValue i hq

abbrev RegularRecord (k q : ℕ) := {R : SalesRecord k q // R.regularFor 4}

private instance {k q : ℕ} : Finite (SalesRecord k q) :=
  Finite.of_injective (fun R : SalesRecord k q => (R.witness, R.sold)) (by
    intro A B h
    cases A
    cases B
    simpa using h)

def recordCredit {k q : ℕ} (R : SalesRecord k q) : ℚ :=
  ∑ i, (sliceValue i (R.witness i)).value (R.sold i)

def openingPrice (k q : ℕ) : ℚ := Fintype.card (Good k q) * Schedule.openingOnGrid k

def finalMenu (k q : ℕ) : CoverMenu (Good k q) (Option (RegularRecord k q)) where
  piece
    | none => univ
    | some R => R.val.leftover
  price
    | none => max 0 (openingPrice k q)
    | some R => max 0 (openingPrice k q - recordCredit R.val)
  nonneg j := by cases j <;> exact le_max_left ..
  complete x := ⟨none, mem_univ x⟩

def lastValue (k q : ℕ) : Valuation (Good k q) := by
  classical
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  exact (finalMenu k q).valuation

def market (n : ℕ) : Market := by
  classical
  let k := n+2
  let q := k^12
  have hk : 0 < k := by dsimp [k]; omega
  have hq : 0 < q := pow_pos hk _
  let buyers := List.ofFn (fun i : Fin k => earlyBuyer i hq) ++ [rareBuyer (lastValue k q) k hk]
  let e := Fintype.equivFin (Good k q)
  exact ⟨_,buyers.map fun b => { b with valuation := fun t => (b.valuation t).relabel e }⟩

end
end SubadditiveProphet.Refined
