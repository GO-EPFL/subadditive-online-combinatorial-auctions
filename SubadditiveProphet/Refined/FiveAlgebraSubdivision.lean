import SubadditiveProphet.Refined.FiveAlgebraGrid

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval

def algebraChecked : BoxTree 4 GridAxes → GridAxes → Prop
  | .leaf A, B => A = B ∧ algebraAccept A = true
  | .split i lo hi, B => algebraChecked lo (B.split i false) ∧ algebraChecked hi (B.split i true)

def algebraCheckTree : BoxTree 4 GridAxes → GridAxes → Bool
  | .leaf A, B => sameAxes A B && algebraAccept A
  | .split i lo hi, B => algebraCheckTree lo (B.split i false) && algebraCheckTree hi (B.split i true)

theorem algebraCheckTree_sound (T : BoxTree 4 GridAxes) (B : GridAxes) (h : algebraCheckTree T B = true) :
    algebraChecked T B := by
  induction T generalizing B with
  | leaf A =>
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨sameAxes_sound hh.1,hh.2⟩
  | split i lo hi hl hh =>
    have h' := Bool.and_eq_true_iff.mp h
    exact ⟨hl _ h'.1, hh _ h'.2⟩

structure AlgebraBranch (addr : List (Fin 4 × Bool)) where
  tree : BoxTree 4 GridAxes
  correct : algebraChecked tree (gridChild addr)

def AlgebraBranch.combine (addr : List (Fin 4 × Bool)) (axis : Fin 4)
    (lo : AlgebraBranch (addr ++ [(axis,false)])) (hi : AlgebraBranch (addr ++ [(axis,true)])) : AlgebraBranch addr :=
  ⟨.split axis lo.tree hi.tree,⟨by simpa only [gridChild,List.foldl_append,List.foldl_cons,List.foldl_nil] using lo.correct,
    by simpa only [gridChild,List.foldl_append,List.foldl_cons,List.foldl_nil] using hi.correct⟩⟩

theorem algebraChecked.budget {T : BoxTree 4 GridAxes} {B : GridAxes} {x z s m : ℝ}
    (h : algebraChecked T B) (hB : B.Contains x z s m)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  induction T generalizing B with
  | leaf A =>
    obtain ⟨rfl,hA⟩ := h
    exact algebraAccept_sound hA hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hσ hₘ hms hxz
  | split i L R hL hR =>
    change algebraChecked L (B.split i false) ∧ algebraChecked R (B.split i true) at h
    exact (GridAxes.split_cover hB i).elim (hL h.1) (hR h.2)

theorem AlgebraBranch.budget (T : AlgebraBranch []) {x z s m : ℝ}
    (hx : x ∈ Set.Icc 0 (26/100)) (hz : z ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m :=
  algebraChecked.budget T.correct (GridAxes.root_contains hx hz hs hm) hσ hₘ hms hxz

end SubadditiveProphet.Refined.Five
