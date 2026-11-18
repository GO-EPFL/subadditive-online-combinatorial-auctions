import SubadditiveProphet.Budgets.Secants

namespace SubadditiveProphet.Budgets.Interval

structure Rectangle where
  x : Box
  y : Box

namespace Rectangle

def midpoint (I : Box) : ℚ := (I.lo+I.hi)/2

theorem contains_midpoint {I : Box} {a : ℝ} (h : I.Contains a) : I.Contains (midpoint I : ℝ) := by
  unfold Box.Contains at h ⊢
  push_cast [midpoint]
  constructor <;> linarith [h.1,h.2]

def firstHalf (R : Rectangle) : Rectangle :=
  if R.y.hi-R.y.lo ≤ R.x.hi-R.x.lo then ⟨⟨R.x.lo,midpoint R.x⟩,R.y⟩
  else ⟨R.x,⟨R.y.lo,midpoint R.y⟩⟩

def secondHalf (R : Rectangle) : Rectangle :=
  if R.y.hi-R.y.lo ≤ R.x.hi-R.x.lo then ⟨⟨midpoint R.x,R.x.hi⟩,R.y⟩
  else ⟨R.x,⟨midpoint R.y,R.y.hi⟩⟩

theorem half_cover {R : Rectangle} {x y : ℝ} (hx : R.x.Contains x) (hy : R.y.Contains y) :
    (R.firstHalf.x.Contains x ∧ R.firstHalf.y.Contains y) ∨
      (R.secondHalf.x.Contains x ∧ R.secondHalf.y.Contains y) := by
  unfold firstHalf secondHalf
  split_ifs
  · rcases le_total x (midpoint R.x : ℝ) with h | h
    · exact Or.inl ⟨⟨hx.1,h⟩,hy⟩
    · exact Or.inr ⟨⟨h,hx.2⟩,hy⟩
  · rcases le_total y (midpoint R.y : ℝ) with h | h
    · exact Or.inl ⟨hx,⟨hy.1,h⟩⟩
    · exact Or.inr ⟨hx,⟨h,hy.2⟩⟩

def check (accept : Rectangle → Bool) : ℕ → Rectangle → Bool
  | 0, R => accept R
  | n+1, R => accept R || (check accept n R.firstHalf && check accept n R.secondHalf)

theorem of_check (accept : Rectangle → Bool) (P : ℝ → ℝ → Prop)
    (hp : ∀ R, accept R = true → ∀ x y, R.x.Contains x → R.y.Contains y → P x y)
    (n : ℕ) (R : Rectangle) (h : check accept n R = true)
    {x y : ℝ} (hx : R.x.Contains x) (hy : R.y.Contains y) : P x y := by
  induction n generalizing R with
  | zero => exact hp R h x y hx hy
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hp R h x y hx hy
    · obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp h
      rcases half_cover hx hy with hl | hr
      · exact ih _ hL hl.1 hl.2
      · exact ih _ hR hr.1 hr.2

end Rectangle

inductive Expr (σ : Type) where
  | rat (x : ℚ)
  | fixed (a : σ)
  | x | y
  | add (a b : Expr σ)
  | neg (a : Expr σ)
  | mul (a b : Expr σ)
  | exp (a : Expr σ)
  | posPart (a : Expr σ)

namespace Expr
variable {σ : Type}

instance : Add (Expr σ) := ⟨add⟩
instance : Neg (Expr σ) := ⟨neg⟩
instance : Sub (Expr σ) := ⟨fun a b => add a (neg b)⟩
instance : Mul (Expr σ) := ⟨mul⟩
instance (n : ℕ) : OfNat (Expr σ) n := ⟨rat n⟩

def pow (a : Expr σ) : ℕ → Expr σ
  | 0 => rat 1
  | n+1 => a.mul (a.pow n)

instance : HPow (Expr σ) ℕ (Expr σ) := ⟨pow⟩

noncomputable def eval (c : σ → ℝ) (x y : ℝ) : Expr σ → ℝ
  | .rat z => z
  | .fixed a => c a
  | .x => x
  | .y => y
  | .add a b => eval c x y a + eval c x y b
  | .neg a => -(eval c x y a)
  | .mul a b => eval c x y a * eval c x y b
  | .exp a => Real.exp (eval c x y a)
  | .posPart a => max (eval c x y a) 0

@[simp] theorem eval_add (c : σ → ℝ) (x y : ℝ) (a b : Expr σ) :
    eval c x y (a+b) = eval c x y a+eval c x y b := rfl

@[simp] theorem eval_sub (c : σ → ℝ) (x y : ℝ) (a b : Expr σ) :
    eval c x y (a-b) = eval c x y a-eval c x y b := rfl

@[simp] theorem eval_mul (c : σ → ℝ) (x y : ℝ) (a b : Expr σ) :
    eval c x y (a*b) = eval c x y a*eval c x y b := rfl

@[simp] theorem eval_neg (c : σ → ℝ) (x y : ℝ) (a : Expr σ) :
    eval c x y (-a) = -(eval c x y a) := rfl

@[simp] theorem eval_pow (c : σ → ℝ) (x y : ℝ) (a : Expr σ) (n : ℕ) :
    eval c x y (a^n) = (eval c x y a)^n := by
  induction n with
  | zero =>
    change ((1:ℚ):ℝ) = (eval c x y a)^(0:ℕ)
    simp
  | succ n ih => change eval c x y a * eval c x y (a^n) = (eval c x y a)^(n+1)
                 rw [ih,pow_succ']

@[simp] theorem eval_nat (c : σ → ℝ) (x y : ℝ) (n : ℕ) :
    eval c x y (OfNat.ofNat n : Expr σ) = (n:ℝ) := by
  change ((n:ℚ):ℝ) = (n:ℝ)
  exact Rat.cast_natCast n

def enclosure (B : σ → Box) (R : Rectangle) : Expr σ → Jet
  | .rat z => Jet.constant (Box.pt z)
  | .fixed a => Jet.constant (B a)
  | .x => Jet.left R.x
  | .y => Jet.right R.y
  | .add a b => ((enclosure B R a).add (enclosure B R b)).round
  | .neg a => (enclosure B R a).neg
  | .mul a b => ((enclosure B R a).mul (enclosure B R b)).round
  | .exp a => (enclosure B R a).exp.round
  | .posPart a => (enclosure B R a).posPart

theorem enclosure_sound {B : σ → Box} {c : σ → ℝ} (hc : ∀ a, (B a).Contains (c a))
    (R : Rectangle) (e : Expr σ) : (enclosure B R e).Sound R.x R.y (fun x y => eval c x y e) := by
  induction e with
  | rat z => exact Jet.sound_constant (Box.contains_pt z)
  | fixed a => exact Jet.sound_constant (hc a)
  | x => exact Jet.sound_left ..
  | y => exact Jet.sound_right ..
  | add a b ha hb => exact (ha.add hb).round
  | neg a ha => exact ha.neg
  | mul a b ha hb => exact (ha.mul hb).round
  | exp a ha => exact ha.exp.round
  | posPart a ha => exact ha.posPart

def upper (B : σ → Box) (R : Rectangle) (e : Expr σ) : ℚ :=
  let J := enclosure B R e
  let a := Box.pt (Rectangle.midpoint R.x)
  let b := Box.pt (Rectangle.midpoint R.y)
  let center := (enclosure B ⟨a,b⟩ e).value
  min J.value.hi ((center.add (J.dx.mul (R.x.sub a))).add (J.dy.mul (R.y.sub b))).hi

theorem upper_sound {B : σ → Box} {c : σ → ℝ} (hc : ∀ a, (B a).Contains (c a))
    {R : Rectangle} {e : Expr σ} {x y : ℝ} (hx : R.x.Contains x) (hy : R.y.Contains y) :
    eval c x y e ≤ (upper B R e : ℝ) := by
  let a := Rectangle.midpoint R.x
  let b := Rectangle.midpoint R.y
  have main := enclosure_sound hc R e
  obtain ⟨dx,dy,hdx,hdy,h⟩ := main.2 x y (a:ℝ) (b:ℝ) hx hy
    (Rectangle.contains_midpoint hx) (Rectangle.contains_midpoint hy)
  have hcenter := (enclosure_sound hc ⟨Box.pt a,Box.pt b⟩ e).1 (a:ℝ) (b:ℝ)
    (Box.contains_pt a) (Box.contains_pt b)
  have hsum := (hcenter.add (hdx.mul (hx.sub (Box.contains_pt a)))).add (hdy.mul (hy.sub (Box.contains_pt b)))
  unfold upper
  rw [Rat.cast_min]
  exact le_min (main.1 x y hx hy).2 (by linarith only [hsum.2,h])

end Expr
end SubadditiveProphet.Budgets.Interval
