import SubadditiveProphet.Refined.FiveGridSubdivision

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval

/-- The proposed endpoints at every leaf are checked against the tree. This
lets the arithmetic checker work on literal endpoints after the check. -/
def gridStamp (xl xh zl zh sl sh ml mh : ℤ) : GridAxes :=
  ⟨⟨xl,xh⟩,⟨zl,zh⟩,⟨sl,sh⟩,⟨ml,mh⟩⟩

def sameAxes (A B : GridAxes) : Bool :=
  decide (A.x = B.x ∧ A.z = B.z ∧ A.s = B.s ∧ A.m = B.m)

theorem sameAxes_sound {A B : GridAxes} (h : sameAxes A B = true) : A = B := by
  obtain ⟨hx,hz,hs,hm⟩ := of_decide_eq_true h
  cases A
  cases B
  congr

def eraseStamp : BoxTree 4 GridAxes → BoxTree 4 Unit
  | .leaf _ => .leaf ()
  | .split i lo hi => .split i (eraseStamp lo) (eraseStamp hi)

def stampedCheck : BoxTree 4 GridAxes → GridAxes → Bool
  | .leaf A, B => sameAxes A B && gridAccept A
  | .split i lo hi, B => stampedCheck lo (B.split i false) && stampedCheck hi (B.split i true)

theorem stampedCheck_sound (T : BoxTree 4 GridAxes) (B : GridAxes) (h : stampedCheck T B = true) :
    gridChecked (eraseStamp T) B := by
  induction T generalizing B with
  | leaf A =>
    have hh := Bool.and_eq_true_iff.mp h
    have he := sameAxes_sound hh.1
    simpa only [eraseStamp, gridChecked, ← he] using hh.2
  | split i lo hi hl hh =>
    have h' := Bool.and_eq_true_iff.mp h
    exact ⟨hl _ h'.1, hh _ h'.2⟩

end SubadditiveProphet.Refined.Five
