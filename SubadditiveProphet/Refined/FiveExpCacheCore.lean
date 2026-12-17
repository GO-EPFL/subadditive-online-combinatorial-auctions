import SubadditiveProphet.Budgets.Grid

namespace SubadditiveProphet.Budgets.Interval.Grid

/-- An ordered lookup is only a performance hint. Soundness needs the
checked value at each node and does not need an ordering hypothesis. -/
inductive ExpTable where
  | empty
  | node (key : ℤ) (val : Grid) (low high : ExpTable)

def ExpTable.find (table : ExpTable) (z : ℤ) : Option Grid :=
  match table with
  | .empty => none
  | .node key value low high =>
    if z < key then low.find z else if key < z then high.find z else some value

private def sameGrid (a b : Grid) : Bool := decide (a.lo = b.lo ∧ a.hi = b.hi)

private theorem sameGrid_sound {a b : Grid} (h : sameGrid a b = true) : a = b := by
  obtain ⟨hlo,hhi⟩ := of_decide_eq_true h
  cases a
  cases b
  congr

def ExpTable.check : ExpTable → Bool
  | .empty => true
  | .node key val low high => sameGrid val (expAtTight key) && (low.check && high.check)

private theorem ExpTable.find_sound {table : ExpTable} (h : table.check = true) (z : ℤ) :
    (table.find z).getD (expAtTight z) = expAtTight z := by
  induction table with
  | empty => rfl
  | node key val low high ihl ihr =>
    obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hL,hH⟩ := Bool.and_eq_true_iff.mp hb
    unfold ExpTable.find
    split_ifs with hl hh
    · exact ihl hL
    · exact ihr hH
    · change val = expAtTight z
      rw [show z = key from le_antisymm (not_lt.mp hh) (not_lt.mp hl)]
      exact sameGrid_sound hv

structure CheckedExpTable where
  table : ExpTable
  checked : table.check = true

def CheckedExpTable.lookup (C : CheckedExpTable) (z : ℤ) : Grid :=
  (C.table.find z).getD (expAtTight z)

theorem CheckedExpTable.lookup_eq (C : CheckedExpTable) (z : ℤ) : C.lookup z = expAtTight z :=
  ExpTable.find_sound C.checked z

def CheckedExpTable.empty : CheckedExpTable := ⟨.empty,rfl⟩

def CheckedExpTable.node (key : ℤ) (value : Grid) (lo hi : CheckedExpTable)
    (h : (ExpTable.node key value .empty .empty).check = true) : CheckedExpTable :=
  ⟨.node key value lo.table hi.table,by
    have hv := (Bool.and_eq_true_iff.mp h).1
    exact Bool.and_eq_true_iff.mpr ⟨hv,Bool.and_eq_true_iff.mpr ⟨lo.checked,hi.checked⟩⟩⟩

end SubadditiveProphet.Budgets.Interval.Grid
