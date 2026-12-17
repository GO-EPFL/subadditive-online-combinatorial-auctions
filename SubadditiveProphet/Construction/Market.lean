import SubadditiveProphet.Construction.Schedule
import SubadditiveProphet.Records
import SubadditiveProphet.Valuations

namespace SubadditiveProphet.Construction
open Finset CommonPartition
noncomputable section

abbrev Path (k q : ℕ) := Fin k ↪ Column k q

def predecessors {k q} (s : Path k q) (i : Fin k) (x : Good k q) : Prop :=
  ∀ h < i, x (s h) ≠ h

def misses {k q} (s : Path k q) (x : Good k q) : Prop := ∀ h, x (s h) ≠ h
def sole {k q} (s : Path k q) (i : Fin k) (x : Good k q) : Prop :=
  ∀ h, x (s h) = h ↔ h = i

/-- Local piece descriptions. A menu can offer every choice of eligible dates.
The two- and three-date selectors in the estimates choose particular subfamilies. -/
inductive RivalPiece (k q : ℕ) where
  | one (r : Path k q)
  | two (r t : Path k q)
  | synchronous (r t : Path k q)
  | oneDate (r : Path k q) (dates : Finset (Fin k))
  | twoDates (r t : Path k q) (dates : Finset (Fin k × Fin k))

namespace RivalPiece
variable {k q : ℕ}

def admissible (i : Fin k) (col : Column k q) : RivalPiece k q → Prop
  | .one r => r i ≠ col
  | .two r t => r i ≠ col ∧ t i ≠ col
  | .synchronous r t => r i = col ∧ t i = col
  | .oneDate r J => r i ≠ col ∧ Schedule.early i ∧ ∀ h ∈ J, Schedule.early h
  | .twoDates r t J => r i ≠ col ∧ t i ≠ col ∧ Schedule.tripleDate i ∧
      ∀ pair ∈ J, Schedule.tripleDate pair.1 ∧ Schedule.tripleDate pair.2

def accepts (i : Fin k) (x : Good k q) : RivalPiece k q → Prop
  | .one r => misses r x
  | .two r t => misses r x ∨ misses t x
  | .synchronous r t => ∀ h, h ≠ i → x (r h) ≠ h ∧ x (t h) ≠ h
  | .oneDate r J => misses r x ∨ ∃ h ∈ J, sole r h x
  | .twoDates r t J => misses r x ∨ misses t x ∨ ∃ pair ∈ J, sole r pair.1 x ∧ sole t pair.2 x

end RivalPiece

def offered {k q} (i : Fin k) (col : Column k q) (B : Finset (Good k q)) : Prop :=
  ∃ (s : Path k q) (p : RivalPiece k q), s i = col ∧ p.admissible i col ∧
    ∀ x, x ∈ B ↔ x col = i ∧ predecessors s i x ∧ p.accepts i x

/-- All costs are expressed in units of a slice. The nonnegative part supplies
a total finite definition even on the first, coarse grids. -/
def localMenu {k q} (i : Fin k) (col : Column k q) :
    CoverMenu (Good k q) (Good k q ⊕ {B : Finset (Good k q) // offered i col B}) where
  piece
    | .inl x => {x}
    | .inr B => B.val
  price
    | .inl _ => 1/((slice col i).card : ℚ)
    | .inr B =>
      let mass := (B.val.card : ℚ) / (slice col i).card
      max 0 (mass-Schedule.rebate i mass/Schedule.lam i)
  nonneg j := by cases j <;> positivity
  complete x := ⟨Sum.inl x, mem_singleton_self _⟩

def sliceValue {k q} (i : Fin k) (col : Column k q) : Valuation (Good k q) := by
  classical
  let h := ((slice col i).card : ℚ)
  let linear := Valuation.cardinal (α := Good k q) |>.scale ((1-Schedule.lam i)/h)
    (div_nonneg (sub_nonneg.mpr (Schedule.lam_mem i).2) (Nat.cast_nonneg _))
  let discounted := (localMenu i col).valuation.scale (Schedule.lam i) (Schedule.lam_mem i).1
  exact (((linear.add discounted).restrictTo (slice col i)).scale h (Nat.cast_nonneg _))

def sliceBuyer {k q} (v : Fin k → Column k q → Valuation (Good k q))
    (i : Fin k) (hq : 0 < q) : Buyer (Good k q) where
  typeCount := q
  law := Law.uniform q hq
  valuation t := by
    classical
    letI : Nonempty {col : Column k q // usable i t col} := ⟨⟨fun _ => t,rfl⟩⟩
    exact Valuation.maximum fun col : {col : Column k q // usable i t col} => v i col.val

def earlyBuyer {k q} (i : Fin k) (hq : 0 < q) : Buyer (Good k q) :=
  sliceBuyer sliceValue i hq

private instance {k q} : Finite (SalesRecord k q) := by
  apply Finite.of_injective (fun R : SalesRecord k q => (R.witness, R.sold))
  intro a b h
  cases a; cases b; simpa using h

abbrev RegularRecord (k q : ℕ) := {R : SalesRecord k q // R.regular}

def recordCredit {k q} (R : SalesRecord k q) : ℚ :=
  ∑ i, (sliceValue i (R.witness i)).value (R.sold i)

def openingPrice (k q : ℕ) : ℚ := Fintype.card (Good k q) * Schedule.opening k

def finalMenu (k q : ℕ) : CoverMenu (Good k q) (Option (RegularRecord k q)) where
  piece
    | none => univ
    | some R => R.val.leftover
  price
    | none => max 0 (openingPrice k q)
    | some R => max 0 (openingPrice k q - recordCredit R.val)
  nonneg j := by cases j <;> exact le_max_left ..
  complete x := ⟨none,mem_univ x⟩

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
end SubadditiveProphet.Construction
