import SubadditiveProphet.Budgets.Rectangles

namespace SubadditiveProphet.Budgets.Interval

namespace Grid

/-- Exponentiation on the integer lattice, with range reduction for the
larger arguments occurring in the three-record check. -/
def compactExp (I : Grid) : Grid :=
  if |I.lo| ≤ unit ∧ |I.hi| ≤ unit then I.expTight
  else if |I.lo| ≤ 4*unit ∧ |I.hi| ≤ 4*unit then
    ((I.divInt 4).expTight).pow 4
  else fromBox I.toBox.expAny

theorem Contains.compactExp {I : Grid} {x : ℝ} (h : I.Contains x) :
    I.compactExp.Contains (Real.exp x) := by
  unfold Grid.compactExp
  split_ifs with hsmall hg
  · exact h.expTight hsmall.1 hsmall.2
  · have h₁ : |(I.divInt 4).lo| ≤ unit := by
      change |I.lo/4| ≤ unit
      have hv := abs_le.mp hg.1
      rw [abs_le]
      omega
    have h₂ : |(I.divInt 4).hi| ≤ unit := by
      change |-((-I.hi)/4)| ≤ unit
      have hv := abs_le.mp hg.2
      rw [abs_le]
      omega
    have he := ((h.divInt 4 (by norm_num)).expTight h₁ h₂).pow 4
    rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ)*(x/(4:ℤ))=x by norm_num; ring] at he
    exact he
  · exact Grid.Contains.fromBox (Box.Contains.expAny (I := I.toBox) h)

end Grid

structure GridJet where
  value : Grid
  dx : Grid
  dy : Grid

namespace GridJet

def toJet (J : GridJet) : Jet := ⟨J.value.toBox,J.dx.toBox,J.dy.toBox⟩

def Sound (J : GridJet) (R : Rectangle) (f : ℝ → ℝ → ℝ) : Prop :=
  J.toJet.Sound R.x R.y f

def constant (I : Grid) : GridJet := ⟨I,Grid.pt 0,Grid.pt 0⟩
def left (X : Box) : GridJet := ⟨Grid.fromBox X,Grid.pt 1,Grid.pt 0⟩
def right (Y : Box) : GridJet := ⟨Grid.fromBox Y,Grid.pt 0,Grid.pt 1⟩
def add (J K : GridJet) : GridJet := ⟨J.value.add K.value,J.dx.add K.dx,J.dy.add K.dy⟩
def neg (J : GridJet) : GridJet := ⟨J.value.neg,J.dx.neg,J.dy.neg⟩
def mul (J K : GridJet) : GridJet := ⟨J.value.mul K.value,
  (J.dx.mul K.value).add (J.value.mul K.dx),
  (J.dy.mul K.value).add (J.value.mul K.dy)⟩
def exp (J : GridJet) : GridJet :=
  let e := J.value.compactExp
  ⟨e,e.mul J.dx,e.mul J.dy⟩
def posPart (J : GridJet) : GridJet :=
  if J.value.hi ≤ 0 then constant (Grid.pt 0)
  else if 0 ≤ J.value.lo then J
  else
    let slope : Grid := ⟨0,Grid.unit⟩
    ⟨J.value.maximum (Grid.pt 0),slope.mul J.dx,slope.mul J.dy⟩

private theorem sound_constant {I : Grid} {R : Rectangle} {x : ℝ} (h : I.Contains x) :
    (constant I).Sound R (fun _ _ => x) := by
  refine ⟨fun _ _ _ _ => h,fun _ _ _ _ _ _ _ _ => ⟨0,0,?_,?_,by ring⟩⟩ <;>
    simpa only [Grid.Contains,constant,toJet,Rat.cast_zero] using Grid.contains_pt 0

private theorem sound_left (R : Rectangle) : (left R.x).Sound R (fun x _ => x) := by
  refine ⟨fun _ _ hx _ => Grid.Contains.fromBox hx,fun x y u v _ _ _ _ => ⟨1,0,?_,?_,by ring⟩⟩
  · simpa only [Grid.Contains,left,toJet,Rat.cast_one] using Grid.contains_pt 1
  · simpa only [Grid.Contains,left,toJet,Rat.cast_zero] using Grid.contains_pt 0

private theorem sound_right (R : Rectangle) : (right R.y).Sound R (fun _ y => y) := by
  refine ⟨fun _ _ _ hy => Grid.Contains.fromBox hy,fun x y u v _ _ _ _ => ⟨0,1,?_,?_,by ring⟩⟩
  · simpa only [Grid.Contains,right,toJet,Rat.cast_zero] using Grid.contains_pt 0
  · simpa only [Grid.Contains,right,toJet,Rat.cast_one] using Grid.contains_pt 1

private theorem Sound.add {J K : GridJet} {R : Rectangle} {f g : ℝ → ℝ → ℝ}
    (hj : J.Sound R f) (hk : K.Sound R g) : (J.add K).Sound R (fun x y => f x y+g x y) := by
  refine ⟨fun x y hx hy => Grid.Contains.add (hj.1 x y hx hy) (hk.1 x y hx hy),?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := hj.2 x y u v hx hy hu hv
  obtain ⟨c,d,hc,hd,hf⟩ := hk.2 x y u v hx hy hu hv
  exact ⟨a+c,b+d,Grid.Contains.add ha hc,Grid.Contains.add hb hd,by linear_combination he+hf⟩

private theorem Sound.neg {J : GridJet} {R : Rectangle} {f : ℝ → ℝ → ℝ}
    (hj : J.Sound R f) : J.neg.Sound R (fun x y => -(f x y)) := by
  refine ⟨fun x y hx hy => Grid.Contains.neg (hj.1 x y hx hy),?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := hj.2 x y u v hx hy hu hv
  exact ⟨-a,-b,Grid.Contains.neg ha,Grid.Contains.neg hb,by linear_combination -he⟩

private theorem Sound.mul {J K : GridJet} {R : Rectangle} {f g : ℝ → ℝ → ℝ}
    (hj : J.Sound R f) (hk : K.Sound R g) : (J.mul K).Sound R (fun x y => f x y*g x y) := by
  refine ⟨fun x y hx hy => Grid.Contains.mul (hj.1 x y hx hy) (hk.1 x y hx hy),?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := hj.2 x y u v hx hy hu hv
  obtain ⟨c,d,hc,hd,hf⟩ := hk.2 x y u v hx hy hu hv
  have hg : K.value.Contains (g x y) := hk.1 x y hx hy
  have hF : J.value.Contains (f u v) := hj.1 u v hu hv
  exact ⟨a*g x y+f u v*c,b*g x y+f u v*d,(Grid.Contains.mul ha hg).add (hF.mul hc),
    (Grid.Contains.mul hb hg).add (hF.mul hd),by linear_combination (g x y)*he+(f u v)*hf⟩

private theorem Sound.exp {J : GridJet} {R : Rectangle} {f : ℝ → ℝ → ℝ}
    (hj : J.Sound R f) : J.exp.Sound R (fun x y => Real.exp (f x y)) := by
  have he x y hx hy := Grid.Contains.compactExp (hj.1 x y hx hy)
  refine ⟨he,?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,hab⟩ := hj.2 x y u v hx hy hu hv
  obtain ⟨c,hc,h⟩ := Jet.exp_secant (he x y hx hy) (he u v hu hv)
  exact ⟨c*a,c*b,Grid.Contains.mul hc ha,Grid.Contains.mul hc hb,by linear_combination h+c*hab⟩

private theorem Sound.posPart {J : GridJet} {R : Rectangle} {f : ℝ → ℝ → ℝ}
    (hj : J.Sound R f) : J.posPart.Sound R (fun x y => max (f x y) 0) := by
  unfold GridJet.posPart
  split_ifs with hneg hpos
  · apply (show (constant (Grid.pt 0)).toJet.Sound R.x R.y (fun _ _ => 0) from
      sound_constant (R := R) (by simpa only [Rat.cast_zero] using Grid.contains_pt 0)).congrOn
    intro x y hx hy
    have h : (Grid.value J.value.hi:ℝ) ≤ 0 := by unfold Grid.value; exact_mod_cast
      (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (by norm_num [Grid.unit]) :
        ((J.value.hi:ℚ)/(Grid.unit:ℚ)) ≤ (0:ℚ))
    exact (max_eq_right ((hj.1 x y hx hy).2.trans h)).symm
  · apply (show J.toJet.Sound R.x R.y f from hj).congrOn
    intro x y hx hy
    have h : (0:ℝ) ≤ (Grid.value J.value.lo:ℝ) := by unfold Grid.value; exact_mod_cast
      (div_nonneg (by exact_mod_cast hpos) (by norm_num [Grid.unit]) :
        (0:ℚ) ≤ (J.value.lo:ℚ)/(Grid.unit:ℚ))
    exact (max_eq_left (h.trans (hj.1 x y hx hy).1)).symm
  · have hz : (Grid.pt 0).Contains (0:ℝ) := by simpa using Grid.contains_pt 0
    refine ⟨fun x y hx hy => Grid.Contains.maximum (hj.1 x y hx hy) hz,?_⟩
    intro x y u v hx hy hu hv
    obtain ⟨a,b,ha,hb,hab⟩ := hj.2 x y u v hx hy hu hv
    obtain ⟨c,hc,h⟩ := Jet.pospart_secant (f x y) (f u v)
    have hc' : (⟨0,Grid.unit⟩:Grid).Contains c := by
      simpa [Grid.Contains,Grid.toBox,Grid.value,Grid.unit,Box.Contains] using hc
    exact ⟨c*a,c*b,hc'.mul ha,hc'.mul hb,by linear_combination h+c*hab⟩

end GridJet

namespace Expr
variable {σ : Type}

def gridEnclosure (B : σ → Box) (R : Rectangle) : Expr σ → GridJet
  | .rat z => GridJet.constant (Grid.pt z)
  | .fixed a => GridJet.constant (Grid.fromBox (B a))
  | .x => GridJet.left R.x
  | .y => GridJet.right R.y
  | .add a b => (gridEnclosure B R a).add (gridEnclosure B R b)
  | .neg a => (gridEnclosure B R a).neg
  | .mul a b => (gridEnclosure B R a).mul (gridEnclosure B R b)
  | .exp a => (gridEnclosure B R a).exp
  | .posPart a => (gridEnclosure B R a).posPart

theorem gridEnclosure_sound {B : σ → Box} {c : σ → ℝ} (hc : ∀ a, (B a).Contains (c a))
    (R : Rectangle) (e : Expr σ) : (gridEnclosure B R e).Sound R (fun x y => eval c x y e) := by
  induction e with
  | rat z => exact GridJet.sound_constant (Grid.contains_pt z)
  | fixed a => exact GridJet.sound_constant (Grid.Contains.fromBox (hc a))
  | x => exact GridJet.sound_left R
  | y => exact GridJet.sound_right R
  | add a b ha hb => exact ha.add hb
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact ha.mul hb
  | exp a ha => exact ha.exp
  | posPart a ha => exact ha.posPart

def gridUpper (B : σ → Box) (R : Rectangle) (e : Expr σ) : ℚ :=
  let J := gridEnclosure B R e
  let a := Box.pt (Rectangle.midpoint R.x)
  let b := Box.pt (Rectangle.midpoint R.y)
  let center := (gridEnclosure B ⟨a,b⟩ e).value
  let deltaX := Grid.fromBox (R.x.sub a)
  let deltaY := Grid.fromBox (R.y.sub b)
  min (Grid.value J.value.hi) (Grid.value ((center.add (J.dx.mul deltaX)).add (J.dy.mul deltaY)).hi)

theorem gridUpper_sound {B : σ → Box} {c : σ → ℝ} (hc : ∀ a, (B a).Contains (c a))
    {R : Rectangle} {e : Expr σ} {x y : ℝ} (hx : R.x.Contains x) (hy : R.y.Contains y) :
    eval c x y e ≤ (gridUpper B R e : ℝ) := by
  let a := Rectangle.midpoint R.x
  let b := Rectangle.midpoint R.y
  have main := gridEnclosure_sound hc R e
  obtain ⟨dx,dy,hdx,hdy,h⟩ := main.2 x y (a:ℝ) (b:ℝ) hx hy
    (Rectangle.contains_midpoint hx) (Rectangle.contains_midpoint hy)
  have hcenter := (gridEnclosure_sound hc ⟨Box.pt a,Box.pt b⟩ e).1 (a:ℝ) (b:ℝ)
    (Box.contains_pt a) (Box.contains_pt b)
  have hsum := (Grid.Contains.add (I := (gridEnclosure B ⟨Box.pt a,Box.pt b⟩ e).value) hcenter
    (Grid.Contains.mul (I := (gridEnclosure B R e).dx) hdx
      (Grid.Contains.fromBox (hx.sub (Box.contains_pt a))))).add
    (Grid.Contains.mul (I := (gridEnclosure B R e).dy) hdy
      (Grid.Contains.fromBox (hy.sub (Box.contains_pt b))))
  unfold gridUpper
  rw [Rat.cast_min]
  refine le_min (main.1 x y hx hy).2 ?_
  change _ ≤ (Grid.value _ : ℝ)
  have hh := hsum.2
  change _ ≤ (Grid.value _ : ℝ) at hh
  linarith only [hh,h]

end Expr
end SubadditiveProphet.Budgets.Interval
