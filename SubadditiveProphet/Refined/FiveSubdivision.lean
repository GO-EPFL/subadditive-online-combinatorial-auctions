import SubadditiveProphet.Budgets.BoxTree
import SubadditiveProphet.Refined.FiveChecker

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval Box

def DomainBox.ofAxes (B : Fin 4 → Box) : DomainBox := ⟨B 0,B 1,B 2,B 3⟩

def root (j : Fin 4) : Box := if j = 0 then ⟨0,26/100⟩ else ⟨0,1⟩

def exclusion (B : DomainBox) : Prop :=
  0 < ((B.x.add ((pt (3/5)).mul B.z)).sub B.sigma).lo ∨
  0 < ((B.x.add ((pt (1/3)).mul B.z)).sub B.outside).lo ∨
  0 < (B.outside.sub B.sigma).lo ∨ 0 < ((B.x.add B.z).sub (pt 1)).lo

instance (B : DomainBox) : Decidable (exclusion B) := by unfold exclusion; infer_instance

private theorem exclusion_false {B : DomainBox} {x z s m : ℝ} (h : B.Contains x z s m)
    (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m) (hms : m ≤ s) (hz : x+z ≤ 1) : ¬ exclusion B := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have Hs := (h₁.add ((contains_pt (3/5)).mul h₂)).sub h₃
  have Hm := (h₁.add ((contains_pt (1/3)).mul h₂)).sub h₄
  have Hms := h₄.sub h₃
  have Hz := (h₁.add h₂).sub (contains_pt 1)
  rintro (hp | hp | hp | hp)
  · have h := Hs.pos hp; push_cast at h; linarith only [h,hs]
  · have h := Hm.pos hp; push_cast at h; linarith only [h,hm]
  · exact (not_lt_of_ge hms) (sub_pos.mp (Hms.pos hp))
  · have h := Hz.pos hp; push_cast at h; linarith only [h,hz]

def positiveCheck (B : DomainBox) : Prop :=
  B.x.hi ≤ 5/16 ∧ 0 < B.x.neg.fiveExp.lo ∧ 0 < (harrisDenom B).lo ∧ 0 < (excessBox B true).lo

instance (B : DomainBox) : Decidable (positiveCheck B) := by unfold positiveCheck; infer_instance

def acceptFiveBox (B : Fin 4 → Box) : Bool :=
  decide (exclusion (DomainBox.ofAxes B) ∨ positiveCheck (DomainBox.ofAxes B))

theorem acceptFiveBox_sound {B : Fin 4 → Box} {x z s m : ℝ}
    (h : acceptFiveBox B = true) (hB : (DomainBox.ofAxes B).Contains x z s m)
    (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m) (hms : m ≤ s) (hz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  obtain ⟨ht,hq,hh,hp⟩ := (of_decide_eq_true h).elim (fun he => (exclusion_false hB hs hm hms hz he).elim) id
  have hTime : (((DomainBox.ofAxes B).x.hi:ℚ):ℝ) ≤ window := by
    simpa [window] using (Rat.cast_le (K := ℝ)).mpr ht
  exact sub_pos.mp ((excess_sound hB true (hB.1.2.trans hTime) hq hh).pos hp)

/-- The proof for a subtree can be checked independently, then reused in
the subdivision theorem. -/
def Checked : BoxTree 4 Unit → (Fin 4 → Box) → Prop
  | .leaf _, B => acceptFiveBox B = true
  | .split i L R, B => Checked L (BoxTree.lowerHalf B i) ∧ Checked R (BoxTree.upperHalf B i)

theorem Checked.leaf_sound {T : BoxTree 4 Unit} {B : Fin 4 → Box} (h : Checked T B)
    {R v} (hR : (R,v) ∈ T.leaves B) : acceptFiveBox R = true := by
  induction T generalizing B with
  | leaf a =>
    have hEq := List.mem_singleton.mp hR
    rw [(Prod.mk.inj hEq).1]
    exact h
  | split i L R hL hR' =>
    rcases List.mem_append.mp hR with hl | hr
    · exact hL h.1 hl
    · exact hR' h.2 hr

def decode (fuel : ℕ) (code : List Char) : Option (BoxTree 4 Unit × List Char) :=
  match fuel, code with
  | 0, _ | _, [] => none
  | n+1, ch::rest =>
    if ch = '.' then some (.leaf (),rest)
    else
      let axis := ch.toNat - '0'.toNat
      if h : '0' ≤ ch ∧ axis < 4 then do
        let (L, middle) ← decode n rest
        let (R, tail) ← decode n middle
        return (.split ⟨axis,h.2⟩ L R, tail)
      else none

def fromCode (code : String) : Option (BoxTree 4 Unit) := do
  let (tree,more) ← decode (code.length+1) code.toList
  if more.isEmpty then some tree else none

def childBox (P : List (Fin 4 × Bool)) : Fin 4 → Box :=
  P.foldl (fun B (i,h) => if h then BoxTree.upperHalf B i else BoxTree.lowerHalf B i) root

def checkTree : BoxTree 4 Unit → (Fin 4 → Box) → Bool
  | .leaf _, B => acceptFiveBox B
  | .split i L R, B => checkTree L (BoxTree.lowerHalf B i) && checkTree R (BoxTree.upperHalf B i)

theorem checkTree_sound (T : BoxTree 4 Unit) (B : Fin 4 → Box) (h : checkTree T B = true) : Checked T B := by
  induction T generalizing B with
  | leaf _ => exact h
  | split i L R hL hR =>
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨hL _ hh.1,hR _ hh.2⟩

structure Branch (addr : List (Fin 4 × Bool)) where
  tree : BoxTree 4 Unit
  correct : Checked tree (childBox addr)

def Branch.combine (addr : List (Fin 4 × Bool)) (axis : Fin 4)
    (lo : Branch (addr ++ [(axis,false)])) (hi : Branch (addr ++ [(axis,true)])) : Branch addr :=
  ⟨.split axis lo.tree hi.tree,⟨by simpa only [childBox,List.foldl_append,List.foldl_cons,
    List.foldl_nil, Bool.false_eq_true, if_false] using lo.correct,
    by simpa only [childBox,List.foldl_append,List.foldl_cons,List.foldl_nil,if_true] using hi.correct⟩⟩

/-- A checked subdivision proves the real small-overlap estimate. The
excluded boxes are ruled out by the overlap constraints themselves. -/
theorem budget_of_checked_subdivision (T : BoxTree 4 Unit)
    (hT : ∀ B v, (B,v) ∈ T.leaves root → acceptFiveBox B = true)
    {x z s m : ℝ} (hx : x ∈ Set.Icc 0 (26/100)) (hz : z ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  let v : Fin 4 → ℝ := ![x,z,s,m]
  have hv (i : Fin 4) : (root i).Contains (v i) := by
    fin_cases i
    · simpa [root,v,Box.Contains] using hx
    · simpa [root,v,Box.Contains] using hz
    · simpa [root,v,Box.Contains] using hs
    · simpa [root,v,Box.Contains] using hm
  obtain ⟨B,w,hB,hV⟩ := T.exists_covering_leaf root v hv
  exact acceptFiveBox_sound (hT B w hB) ⟨hV 0,hV 1,hV 2,hV 3⟩ hσ hₘ hms hxz

end SubadditiveProphet.Refined.Five
