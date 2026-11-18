import SubadditiveProphet.Budgets.GridRectangles
import Mathlib.Order.Monotone.Union

namespace SubadditiveProphet.Budgets.ThreeRecords
open Interval

inductive Constant where
  | r | early | e

noncomputable def realConstant : Constant → ℝ
  | .r => SubadditiveProphet.r
  | .early => earlyExp
  | .e => Real.exp 1

def constantBox : Constant → Box
  | .r => ⟨0.36787944117144232159,0.36787944117144232160⟩
  | .early => ⟨0.833601340415735308741,0.833601340415735308742⟩
  | .e => ⟨2.71828182845904523535,2.71828182845904523538⟩

private theorem constantBox_sound (a : Constant) : (constantBox a).Contains (realConstant a) := by
  cases a with
  | r =>
    have h := Box.contains_expPoint (-1) 24 (by decide) (by norm_num)
    simpa only [realConstant,r,Rat.cast_neg,Rat.cast_one] using
      h.weaken (J := constantBox .r) (by decide +kernel) (by decide +kernel)
  | early =>
    have h := Box.contains_expPoint (-(91/500)) 18 (by decide) (by norm_num)
    simpa only [realConstant,earlyExp,T,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using
      h.weaken (J := constantBox .early) (by decide +kernel) (by decide +kernel)
  | e =>
    have h := Box.contains_expPoint 1 24 (by decide) (by norm_num)
    simpa only [realConstant,Rat.cast_one] using
      h.weaken (J := constantBox .e) (by decide +kernel) (by decide +kernel)

/-- The continuum shortfall on the three-record overlap triangle. The flags
record whether the synchronous deduction and the early boost recovery apply. -/
def lossExpr (synchronous recover : Bool) : Expr Constant :=
  let s : Expr Constant := .x
  let t : Expr Constant := .y
  let R := Expr.fixed Constant.r
  let c := 1-R
  let E := Expr.fixed Constant.early
  let e := Expr.fixed Constant.e
  let u := (-s).exp
  let X := s.exp
  let Y := (-t).exp
  let K := Expr.rat (1/2)*R^3*c
  let J := Expr.rat (7/25)*R^3*c*E*(1-E)
  let Q := ((1-u)*(3-2*R)-(1-u*u)*(Expr.rat (1/2)*R)+s*R^2)*R^3
  let W := ((X-1)*(1-u)-(X-1-s)*R)*(3*R^4)
  let old := 3*Q+(u-u*Y)*(2*R^3*c) -
    ((s+t*Expr.rat (1/3)).exp-1)*(3*(R^2-R^4*c)) + (((2*s+t).exp-1)*R^3)-W
  let smooth := (3*(1-u)*(1-u)+2*(u-u*Y)-(u*u-u*u*Y*Y))*K + X*(t.exp-1)*(K*c*R)
  let recovery := if recover then 6-3*R else 6
  let boostLoss := s*(recovery*J)+t*(2*J)+((X-1)*3+t*e)*(Expr.rat (7/25)*(1-E)^2*R^4)
  let deduct := if synchronous then
    X*((1-u)*(2*R)-(1-u*u)*(Expr.rat (1/2)*R^2))*(3*R^3)-(2*s+t).exp*s*R^3
  else 0
  let gap := 6+c-6*R-X*(if synchronous then 9*R-6*R^2 else 3*R)-(4+X*(3*R))*(c*Expr.rat (1/2))
  old-deduct + smooth + boostLoss + (-gap).posPart*s*(R^3*c)

noncomputable def shortfall (synchronous recover : Bool) (x y : ℝ) : ℝ :=
  Expr.eval realConstant x y (lossExpr synchronous recover)

def xGrid : Fin 3 → Box := ![⟨0,1/500⟩, ⟨1/500,21/100⟩, ⟨21/100,1⟩]
def yGrid : Fin 4 → Box := ![⟨0,1/500⟩, ⟨1/500,1/5⟩, ⟨1/5,3/10⟩, ⟨3/10,1⟩]
def tile (i : Fin 3) (j : Fin 4) : Rectangle := ⟨xGrid i,yGrid j⟩

def arbitraryAccept (D : Rectangle) : Bool :=
  decide (1 < D.x.lo+D.y.lo ∨ Expr.gridUpper constantBox D (lossExpr false false) ≤ 27/10000)

def synchronousBox (D : Rectangle) : Bool := decide (D.x.hi ≤ 21/100 ∧ D.y.hi ≤ 3/10)
def recoveryBox (D : Rectangle) : Bool := synchronousBox D && decide (D.y.hi ≤ 1/5)

def coverAccept (D : Rectangle) : Bool :=
  decide (1 < D.x.lo+D.y.lo ∨
    Expr.gridUpper constantBox D (lossExpr (synchronousBox D) (recoveryBox D)) ≤ -(22/10^7:ℚ))

def smallTile (i j : Fin 4) : Rectangle :=
  ⟨⟨(i.val:ℚ)/2000, (i.val+1:ℚ)/2000⟩, ⟨(j.val:ℚ)/2000, (j.val+1:ℚ)/2000⟩⟩

def smallTilePass (i j : Fin 4) : Bool :=
  let d := Expr.gridEnclosure constantBox (smallTile i j) (lossExpr true true)
  decide (d.dx.hi ≤ -1100000 ∧ d.dy.hi ≤ -1100000)

private theorem tile_cover {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ∃ i j, (tile i j).x.Contains x ∧ (tile i j).y.Contains y := by
  have hx' : ∃ i, (xGrid i).Contains x := by
    by_cases h₀ : x ≤ 1/500
    · exact ⟨0,by simpa [xGrid,Box.Contains] using And.intro hx.1 h₀⟩
    by_cases h₁ : x ≤ 21/100
    · exact ⟨1,by simpa [xGrid,Box.Contains] using And.intro (le_of_lt (lt_of_not_ge h₀)) h₁⟩
    · exact ⟨2,by simpa [xGrid,Box.Contains] using And.intro (le_of_lt (lt_of_not_ge h₁)) hx.2⟩
  have hy' : ∃ j, (yGrid j).Contains y := by
    by_cases h₀ : y ≤ 1/500
    · exact ⟨0,by simpa [yGrid,Box.Contains] using And.intro hy.1 h₀⟩
    by_cases h₁ : y ≤ 1/5
    · exact ⟨1,by simpa [yGrid,Box.Contains] using And.intro (le_of_lt (lt_of_not_ge h₀)) h₁⟩
    by_cases h₂ : y ≤ 3/10
    · exact ⟨2,by simpa [yGrid,Box.Contains] using And.intro (le_of_lt (lt_of_not_ge h₁)) h₂⟩
    · exact ⟨3,by simpa [yGrid,Box.Contains] using And.intro (le_of_lt (lt_of_not_ge h₂)) hy.2⟩
  obtain ⟨i,hi⟩ := hx'
  obtain ⟨j,hj⟩ := hy'
  exact ⟨i,j,hi,hj⟩

private theorem not_outside {D : Rectangle} {x y : ℝ}
    (hx : D.x.Contains x) (hy : D.y.Contains y) (hs : x+y ≤ 1) : ¬ 1 < D.x.lo + D.y.lo := by
  intro bad
  have hb := (Rat.cast_lt (K := ℝ)).mpr bad
  push_cast at hb
  linarith only [hx.1,hy.1,hs,hb]

private theorem small_tile_coord (i : Fin 4) (x : ℝ) :
    (smallTile i i).x.Contains x ↔ x ∈ Set.Icc ((i.val:ℝ)/2000) ((i.val+1:ℝ)/2000) := by
  simp [smallTile,Box.Contains]

private theorem quarter_cover {x : ℝ} (hx : x ∈ Set.Icc 0 (1/500)) :
    ∃ i : Fin 4, x ∈ Set.Icc ((i.val:ℝ)/2000) ((i.val+1:ℝ)/2000) := by
  by_cases h₁ : x ≤ 1/2000
  · exact ⟨0,by norm_num; exact ⟨hx.1,h₁⟩⟩
  by_cases h₂ : x ≤ 1/1000
  · exact ⟨1,by norm_num; exact ⟨le_of_not_ge h₁,h₂⟩⟩
  by_cases h₃ : x ≤ 3/2000
  · exact ⟨2,by norm_num; exact ⟨le_of_not_ge h₂,h₃⟩⟩
  · exact ⟨3,by norm_num; exact ⟨le_of_not_ge h₃,by linarith [hx.2]⟩⟩

private theorem antitone_grid (f : ℝ → ℝ) {n : ℕ}
    (h : ∀ i < n, AntitoneOn f (Set.Icc ((i:ℝ)/2000) ((i+1:ℝ)/2000))) :
    AntitoneOn f (Set.Icc 0 ((n:ℝ)/2000)) := by
  induction n with
  | zero =>
    intro x hx y hy hxy
    have he : x=y := by linarith [hx.1,hx.2,hy.1,hy.2]
    rw [he]
  | succ n ih =>
    have h0 : (0:ℝ) ≤ (n:ℝ)/2000 := by positivity
    have h1 : (n:ℝ)/2000 ≤ ((n:ℝ)+1)/2000 := by linarith
    rw [Nat.cast_succ, ← Set.Icc_union_Icc_eq_Icc h0 h1]
    exact AntitoneOn.union_right (ih (fun i hi => h i (by omega))) (h n (by omega))
      ⟨⟨h0,le_rfl⟩,fun _ hx => hx.2⟩ ⟨⟨le_rfl,h1⟩,fun _ hx => hx.1⟩

private noncomputable def adjusted (x y : ℝ) : ℝ := shortfall true true x y + (11/10000)*(x+y)

private theorem local_antitone {i j : Fin 4} (h : smallTilePass i j = true) :
    (∀ y, (smallTile i j).y.Contains y → AntitoneOn (fun x => adjusted x y)
      (Set.Icc ((i.val:ℝ)/2000) ((i.val+1:ℝ)/2000))) ∧
    (∀ x, (smallTile i j).x.Contains x → AntitoneOn (adjusted x)
      (Set.Icc ((j.val:ℝ)/2000) ((j.val+1:ℝ)/2000))) := by
  let J := Expr.gridEnclosure constantBox (smallTile i j) (lossExpr true true)
  have hj : J.Sound (smallTile i j) (shortfall true true) :=
    Expr.gridEnclosure_sound constantBox_sound _ _
  have hb : J.dx.hi ≤ -1100000 ∧ J.dy.hi ≤ -1100000 := of_decide_eq_true h
  have hcap (z : ℤ) (hz : z ≤ -1100000) : (Grid.value z:ℝ) ≤ -(11/10000:ℝ) := by
    have hz' : (z:ℝ) ≤ -1100000 := by exact_mod_cast hz
    unfold Grid.value
    push_cast
    norm_num [Grid.unit]
    linarith only [hz']
  have hx := hcap _ hb.1
  have hy := hcap _ hb.2
  constructor
  · intro y hy' a ha b hab hab'
    obtain ⟨p,q,hp,_,hs⟩ := hj.2 b y a y ((small_tile_coord i b).mpr hab) hy'
      ((small_tile_coord i a).mpr ha) hy'
    have hp' : p ≤ (Grid.value J.dx.hi:ℝ) := hp.2
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (show p+11/10000 ≤ 0 by linarith only [hp',hx]) (sub_nonneg.mpr hab')
    unfold adjusted
    nlinarith only [hs,hmul]
  · intro x hx' a ha b hab hab'
    obtain ⟨p,q,_,hq,hs⟩ := hj.2 x b x a hx' ((small_tile_coord j b).mpr hab) hx'
      ((small_tile_coord j a).mpr ha)
    have hq' : q ≤ (Grid.value J.dy.hi:ℝ) := hq.2
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (show q+11/10000 ≤ 0 by linarith only [hq',hy]) (sub_nonneg.mpr hab')
    unfold adjusted
    nlinarith only [hs,hmul]

theorem small_shortfall_of_check (h : ∀ i j, smallTilePass i j = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 (1/500)) (hy : y ∈ Set.Icc 0 (1/500)) :
    shortfall true true x y ≤ -(11/10000)*(x+y) := by
  obtain ⟨j,hj⟩ := quarter_cover hy
  have hv : AntitoneOn (fun z => adjusted z y) (Set.Icc 0 (((4:ℕ):ℝ)/2000)) := by
    apply antitone_grid
    intro i hi
    exact (local_antitone (h ⟨i,hi⟩ j)).1 _ ((small_tile_coord j y).mpr hj)
  have hh : AntitoneOn (adjusted 0) (Set.Icc 0 (((4:ℕ):ℝ)/2000)) := by
    apply antitone_grid
    intro i hi
    exact (local_antitone (h 0 ⟨i,hi⟩)).2 _ (by norm_num [smallTile,Box.Contains])
  have h0 : (0:ℝ) ∈ Set.Icc 0 (((4:ℕ):ℝ)/2000) := by norm_num
  have hx' : x ∈ Set.Icc 0 (((4:ℕ):ℝ)/2000) := by norm_num at hx ⊢; exact hx
  have hy' : y ∈ Set.Icc 0 (((4:ℕ):ℝ)/2000) := by norm_num at hy ⊢; exact hy
  have hw := (hv h0 hx' hx.1).trans (hh h0 hy' hy.1)
  have hz : adjusted 0 0 = 0 := by simp [adjusted,shortfall,lossExpr,Expr.eval]
  rw [hz] at hw
  unfold adjusted at hw
  linarith

theorem arbitrary_shortfall_of_check (n : ℕ)
    (h : ∀ i j, Rectangle.check arbitraryAccept n (tile i j) = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    shortfall false false x y ≤ 27/10000 := by
  obtain ⟨i,j,hi,hj⟩ := tile_cover ⟨hx,by linarith⟩ ⟨hy,by linarith⟩
  refine Rectangle.of_check arbitraryAccept (fun a b => a+b≤1 → shortfall false false a b≤27/10000)
    ?_ n (tile i j) (h i j) hi hj hs
  intro D hD a b ha hb hab
  have hq := (of_decide_eq_true hD).resolve_left (not_outside ha hb hab)
  exact (Expr.gridUpper_sound constantBox_sound ha hb).trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hq)

def AdmissibleFlags (synchronous recover : Bool) (x y : ℝ) : Prop :=
  (synchronous = true → x ≤ 21/100 ∧ y ≤ 3/10) ∧
  (recover = true → synchronous = true ∧ y ≤ 1/5)

theorem cover_shortfall_of_check (n : ℕ)
    (h : ∀ i j, i ≠ 0 ∨ j ≠ 0 → Rectangle.check coverAccept n (tile i j) = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1)
    (ho : 1/500 < x ∨ 1/500 < y) :
    ∃ synchronous recover, AdmissibleFlags synchronous recover x y ∧ shortfall synchronous recover x y ≤ -beta := by
  obtain ⟨i,j,hi,hj⟩ := tile_cover ⟨hx,by linarith⟩ ⟨hy,by linarith⟩
  have hij : i ≠ 0 ∨ j ≠ 0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have hx' := hi.2
    have hy' := hj.2
    norm_num [tile,xGrid,yGrid] at hx' hy'
    exact ho.elim (fun h => not_lt_of_ge hx' h) (fun h => not_lt_of_ge hy' h)
  refine Rectangle.of_check coverAccept
    (fun a b => a+b≤1 → ∃ sync rec, AdmissibleFlags sync rec a b ∧ shortfall sync rec a b ≤ -beta)
    ?_ n (tile i j) (h i j hij) hi hj hs
  intro D hD a b ha hb hab
  have hq := (of_decide_eq_true hD).resolve_left (not_outside ha hb hab)
  refine ⟨synchronousBox D,recoveryBox D,⟨?_,?_⟩,?_⟩
  · intro sy
    have hp : D.x.hi ≤ (21/100:ℚ) ∧ D.y.hi ≤ (3/10:ℚ) := of_decide_eq_true sy
    exact ⟨ha.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hp.1),
      hb.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hp.2)⟩
  · intro rec
    obtain ⟨sy,he⟩ := Bool.and_eq_true_iff.mp rec
    have hp : D.y.hi ≤ (1/5:ℚ) := of_decide_eq_true he
    exact ⟨sy,hb.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hp)⟩
  · unfold shortfall beta
    exact (Expr.gridUpper_sound constantBox_sound ha hb).trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hq)

end SubadditiveProphet.Budgets.ThreeRecords
