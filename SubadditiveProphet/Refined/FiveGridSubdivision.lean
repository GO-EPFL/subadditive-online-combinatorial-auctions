import SubadditiveProphet.Refined.FiveGridCheck

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval

namespace GridAxes

def root : GridAxes := ⟨⟨0,260000000⟩,⟨0,Grid.unit⟩,⟨0,Grid.unit⟩,⟨0,Grid.unit⟩⟩

def Contains (B : GridAxes) (x z s m : ℝ) : Prop :=
  B.x.Contains x ∧ B.z.Contains z ∧ B.s.Contains s ∧ B.m.Contains m

private def half (I : Grid) (right : Bool) : Grid :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩

def split (B : GridAxes) (i : Fin 4) (right : Bool) : GridAxes :=
  match i.val with
  | 0 => { B with x := half B.x right }
  | 1 => { B with z := half B.z right }
  | 2 => { B with s := half B.s right }
  | _ => { B with m := half B.m right }

private theorem half_cover {I : Grid} {x : ℝ} (h : I.Contains x) :
    (half I false).Contains x ∨ (half I true).Contains x := by
  rcases le_total x (Grid.value ((I.lo+I.hi)/2):ℝ) with hl | hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

theorem split_cover {B : GridAxes} {x z s m : ℝ} (h : B.Contains x z s m) (i : Fin 4) :
    (B.split i false).Contains x z s m ∨ (B.split i true).Contains x z s m := by
  obtain ⟨hx,hz,hs,hm⟩ := h
  fin_cases i
  · rcases half_cover hx with h | h
    · exact Or.inl ⟨h,hz,hs,hm⟩
    · exact Or.inr ⟨h,hz,hs,hm⟩
  · rcases half_cover hz with h | h
    · exact Or.inl ⟨hx,h,hs,hm⟩
    · exact Or.inr ⟨hx,h,hs,hm⟩
  · rcases half_cover hs with h | h
    · exact Or.inl ⟨hx,hz,h,hm⟩
    · exact Or.inr ⟨hx,hz,h,hm⟩
  · rcases half_cover hm with h | h
    · exact Or.inl ⟨hx,hz,hs,h⟩
    · exact Or.inr ⟨hx,hz,hs,h⟩

theorem root_contains {x z s m : ℝ} (hx : x ∈ Set.Icc 0 (26/100)) (hz : z ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) : root.Contains x z s m := by
  have h₀ (t : ℝ) (ht : t ∈ Set.Icc 0 1) : (⟨0,Grid.unit⟩ : Grid).Contains t := by
    change (Grid.value 0:ℝ) ≤ t ∧ t ≤ (Grid.value Grid.unit:ℝ)
    norm_num [Grid.value,Grid.unit]
    exact ht
  refine ⟨?_,h₀ z hz,h₀ s hs,h₀ m hm⟩
  change (Grid.value 0:ℝ) ≤ x ∧ x ≤ (Grid.value 260000000:ℝ)
  norm_num [Grid.value,Grid.unit] at hx ⊢
  exact hx

end GridAxes

def gridChild (P : List (Fin 4 × Bool)) : GridAxes :=
  P.foldl (fun B (i,h) => B.split i h) GridAxes.root

def gridChecked : BoxTree 4 Unit → GridAxes → Prop
  | .leaf _, B => gridAccept B = true
  | .split i L R, B => gridChecked L (B.split i false) ∧ gridChecked R (B.split i true)

def gridCheckTree : BoxTree 4 Unit → GridAxes → Bool
  | .leaf _, B => gridAccept B
  | .split i L R, B => gridCheckTree L (B.split i false) && gridCheckTree R (B.split i true)

theorem gridCheckTree_sound (T : BoxTree 4 Unit) (B : GridAxes) (h : gridCheckTree T B = true) :
    gridChecked T B := by
  induction T generalizing B with
  | leaf _ => exact h
  | split i L R hL hR =>
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨hL _ hh.1,hR _ hh.2⟩

structure GridBranch (addr : List (Fin 4 × Bool)) where
  tree : BoxTree 4 Unit
  correct : gridChecked tree (gridChild addr)

def GridBranch.combine (addr : List (Fin 4 × Bool)) (axis : Fin 4)
    (lo : GridBranch (addr ++ [(axis,false)])) (hi : GridBranch (addr ++ [(axis,true)])) : GridBranch addr :=
  ⟨.split axis lo.tree hi.tree,⟨by simpa only [gridChild,List.foldl_append,List.foldl_cons,List.foldl_nil] using lo.correct,
    by simpa only [gridChild,List.foldl_append,List.foldl_cons,List.foldl_nil] using hi.correct⟩⟩

theorem gridChecked.budget {T : BoxTree 4 Unit} {B : GridAxes} {x z s m : ℝ}
    (h : gridChecked T B) (hB : B.Contains x z s m)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  induction T generalizing B with
  | leaf _ => exact gridAccept_sound h hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hσ hₘ hms hxz
  | split i L R hL hR =>
    change gridChecked L (B.split i false) ∧ gridChecked R (B.split i true) at h
    exact (GridAxes.split_cover hB i).elim (hL h.1) (hR h.2)

theorem GridBranch.budget (T : GridBranch []) {x z s m : ℝ}
    (hx : x ∈ Set.Icc 0 (26/100)) (hz : z ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m :=
  gridChecked.budget T.correct (GridAxes.root_contains hx hz hs hm) hσ hₘ hms hxz

end SubadditiveProphet.Refined.Five
