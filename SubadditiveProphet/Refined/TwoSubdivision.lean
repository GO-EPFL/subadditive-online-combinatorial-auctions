import SubadditiveProphet.Refined.TwoGridData

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval

/-- Both children of each split are verified using the same midpoint rule. -/
inductive Subdivision where
  | leaf (fine : Bool) (earlyThreshold lateThreshold : ℚ)
  | split (first second : Subdivision)

def leafPasses (fine : Bool) (R : Rectangle) (te tz : ℚ) : Bool :=
  if fine then passesWith 512 bins512 R te tz else passesWith 128 bins128 R te tz

def Subdivision.Valid (R : Rectangle) : Subdivision → Prop
  | .leaf fine te tz => leafPasses fine R te tz = true
  | .split l r => l.Valid R.firstHalf ∧ r.Valid R.secondHalf

theorem Subdivision.cover {R : Rectangle} {u v : ℝ} {S : Subdivision} (h : S.Valid R)
    (hu : R.x.Contains u) (hv : R.y.Contains v) :
    ∃ B : Rectangle, B.x.Contains u ∧ B.y.Contains v ∧ ∃ fine te tz, leafPasses fine B te tz = true := by
  induction S generalizing R with
  | leaf fine te tz => exact ⟨R, hu, hv, fine, te, tz, h⟩
  | split l r il ir =>
    change l.Valid R.firstHalf ∧ r.Valid R.secondHalf at h
    rcases Rectangle.half_cover hu hv with h' | h'
    · exact il h.1 h'.1 h'.2
    · exact ir h.2 h'.1 h'.2

def subrect (R : Rectangle) (path : List Bool) : Rectangle :=
  path.foldl (fun r b => if b then r.secondHalf else r.firstHalf) R

end SubadditiveProphet.Refined.TwoBaseline
