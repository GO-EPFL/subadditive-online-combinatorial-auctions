import SubadditiveProphet.Budgets.IntervalRound
import SubadditiveProphet.Budgets.Grid

/-! Interval bounds on two-point differences. Derivative rules are replaced by
exact secant decompositions, so the positive part is covered at its kink. -/
namespace SubadditiveProphet.Budgets.Interval
open Filter

namespace Box

private def expPointScaled (a : ℚ) : Box :=
  let n := ⌈|a|⌉₊ + 1
  (expPoint (a/n) 20).pow n

private theorem contains_expPointScaled (a : ℚ) : (expPointScaled a).Contains (Real.exp (a:ℝ)) := by
  let n := ⌈|a|⌉₊ + 1
  have hn : (0:ℚ) < n := by dsimp [n]; positivity
  have habs : |a/n| ≤ 1 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
    exact (Nat.le_ceil _).trans (by dsimp [n]; push_cast; linarith)
  have h := (contains_expPoint (a/n) 20 (by decide) habs).pow n
  have he : Real.exp ((a/n : ℚ):ℝ)^n = Real.exp (a : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  exact he ▸ h

def expAny (I : Box) : Box := ⟨(expPointScaled I.lo).lo,(expPointScaled I.hi).hi⟩

set_option maxHeartbeats 2000000 in
theorem Contains.expAny {I : Box} {x : ℝ} (h : I.Contains x) : I.expAny.Contains (Real.exp x) := by
  unfold Box.expAny Box.Contains
  exact ⟨(contains_expPointScaled I.lo).1.trans (Real.exp_le_exp.mpr h.1),
    (Real.exp_le_exp.mpr h.2).trans (contains_expPointScaled I.hi).2⟩

def fastExp (I : Box) : Box :=
  let J := Grid.fromBox I
  if |I.lo| ≤ 1/100 ∧ |I.hi| ≤ 1/100 then I.exp 8
  else if |J.lo| ≤ 4*Grid.unit ∧ |J.hi| ≤ 4*Grid.unit then
    (((J.divInt 4).exp).pow 4).toBox
  else I.expAny

theorem Contains.fastExp {I : Box} {x : ℝ} (h : I.Contains x) : I.fastExp.Contains (Real.exp x) := by
  let J := Grid.fromBox I
  unfold Box.fastExp
  by_cases ht : |I.lo| ≤ 1/100 ∧ |I.hi| ≤ 1/100
  · rw [if_pos ht]
    exact h.exp (by decide) (ht.1.trans (by norm_num)) (ht.2.trans (by norm_num))
  rw [if_neg ht]
  by_cases hj : |J.lo| ≤ 4*Grid.unit ∧ |J.hi| ≤ 4*Grid.unit
  · rw [if_pos hj]
    have hlo : |(J.divInt 4).lo| ≤ Grid.unit := by
      change |J.lo/4| ≤ Grid.unit
      have hh := abs_le.mp hj.1
      rw [abs_le]
      norm_num [Grid.unit] at hh ⊢
      omega
    have hhi : |(J.divInt 4).hi| ≤ Grid.unit := by
      change |-((-J.hi)/4)| ≤ Grid.unit
      have hh := abs_le.mp hj.2
      rw [abs_le]
      norm_num [Grid.unit] at hh ⊢
      omega
    have hd := Grid.Contains.exp (Grid.Contains.divInt (Grid.Contains.fromBox h) 4 (by norm_num)) hlo hhi
    have he := hd.pow 4
    change (((J.divInt 4).exp).pow 4).toBox.Contains (Real.exp (x/(4:ℝ))^4) at he
    rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ)*(x/4) = x by ring] at he
    exact he
  · rw [if_neg hj]
    exact h.expAny

end Box

structure Jet where
  value : Box
  dx : Box
  dy : Box

namespace Jet

def Sound (J : Jet) (X Y : Box) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, X.Contains x → Y.Contains y → J.value.Contains (f x y)) ∧
  ∀ x y u v, X.Contains x → Y.Contains y → X.Contains u → Y.Contains v →
    ∃ dx dy, J.dx.Contains dx ∧ J.dy.Contains dy ∧ f x y-f u v = dx*(x-u)+dy*(y-v)

def constant (I : Box) : Jet := ⟨I,Box.pt 0, Box.pt 0⟩
def left (X : Box) : Jet := ⟨X,Box.pt 1,Box.pt 0⟩
def right (Y : Box) : Jet := ⟨Y,Box.pt 0,Box.pt 1⟩
def add (J K : Jet) : Jet := ⟨J.value.add K.value,J.dx.add K.dx,J.dy.add K.dy⟩
def neg (J : Jet) : Jet := ⟨J.value.neg,J.dx.neg,J.dy.neg⟩
def sub (J K : Jet) : Jet := J.add K.neg
def mul (J K : Jet) : Jet := ⟨J.value.mul K.value,
  (J.dx.mul K.value).add (J.value.mul K.dx),
  (J.dy.mul K.value).add (J.value.mul K.dy)⟩
def exp (J : Jet) : Jet := let e := J.value.fastExp; ⟨e,e.mul J.dx,e.mul J.dy⟩
def posPart (J : Jet) : Jet :=
  if J.value.hi ≤ 0 then constant (Box.pt 0)
  else if 0 ≤ J.value.lo then J
  else ⟨J.value.maximum (Box.pt 0), (Box.mk 0 1).mul J.dx, (Box.mk 0 1).mul J.dy⟩

def round (J : Jet) : Jet := ⟨J.value.roundOut,J.dx.roundOut,J.dy.roundOut⟩

theorem Sound.round {J : Jet} {X Y : Box} {f : ℝ → ℝ → ℝ} (h : J.Sound X Y f) : J.round.Sound X Y f := by
  refine ⟨fun x y hx hy => (h.1 x y hx hy).roundOut, ?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := h.2 x y u v hx hy hu hv
  exact ⟨a,b,ha.roundOut,hb.roundOut,he⟩

theorem sound_constant {I X Y : Box} {z : ℝ} (h : I.Contains z) :
    (constant I).Sound X Y (fun _ _ => z) := by
  refine ⟨fun _ _ _ _ => h, fun _ _ _ _ _ _ _ _ => ⟨0,0,?_,?_,?_⟩⟩ <;> simp [constant,Box.pt,Box.Contains]

theorem sound_left (X Y : Box) : (left X).Sound X Y (fun x _ => x) := by
  refine ⟨fun _ _ hx _ => hx, fun _ _ _ _ _ _ _ _ => ⟨1,0,?_,?_,?_⟩⟩ <;> simp [left,Box.pt,Box.Contains]

theorem sound_right (X Y : Box) : (right Y).Sound X Y (fun _ y => y) := by
  refine ⟨fun _ _ _ hy => hy, fun _ _ _ _ _ _ _ _ => ⟨0,1,?_,?_,?_⟩⟩ <;> simp [right,Box.pt,Box.Contains]

theorem Sound.congrOn {J : Jet} {X Y : Box} {f g : ℝ → ℝ → ℝ} (h : J.Sound X Y f)
    (he : ∀ x y, X.Contains x → Y.Contains y → f x y = g x y) : J.Sound X Y g := by
  refine ⟨fun x y hx hy => he x y hx hy ▸ h.1 x y hx hy, ?_⟩
  intro x y u v hx hy hu hv
  simpa only [he x y hx hy, he u v hu hv] using h.2 x y u v hx hy hu hv

theorem Sound.add {J K : Jet} {X Y : Box} {f g : ℝ → ℝ → ℝ}
    (h : J.Sound X Y f) (h' : K.Sound X Y g) : (J.add K).Sound X Y (fun x y => f x y+g x y) := by
  refine ⟨fun x y hx hy => (h.1 x y hx hy).add (h'.1 x y hx hy), ?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := h.2 x y u v hx hy hu hv
  obtain ⟨c,d,hc,hd,hf⟩ := h'.2 x y u v hx hy hu hv
  exact ⟨a+c,b+d,ha.add hc,hb.add hd,by linear_combination he + hf⟩

theorem Sound.neg {J : Jet} {X Y : Box} {f : ℝ → ℝ → ℝ}
    (h : J.Sound X Y f) : J.neg.Sound X Y (fun x y => -(f x y)) := by
  refine ⟨fun x y hx hy => (h.1 x y hx hy).neg, ?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := h.2 x y u v hx hy hu hv
  exact ⟨-a,-b,ha.neg,hb.neg,by linear_combination -he⟩

theorem Sound.sub {J K : Jet} {X Y : Box} {f g : ℝ → ℝ → ℝ}
    (h : J.Sound X Y f) (h' : K.Sound X Y g) : (J.sub K).Sound X Y (fun x y => f x y-g x y) := by
  simpa only [Jet.sub,sub_eq_add_neg] using h.add h'.neg

theorem Sound.mul {J K : Jet} {X Y : Box} {f g : ℝ → ℝ → ℝ}
    (h : J.Sound X Y f) (h' : K.Sound X Y g) : (J.mul K).Sound X Y (fun x y => f x y*g x y) := by
  refine ⟨fun x y hx hy => (h.1 x y hx hy).mul (h'.1 x y hx hy), ?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := h.2 x y u v hx hy hu hv
  obtain ⟨c,d,hc,hd,hf⟩ := h'.2 x y u v hx hy hu hv
  have hg := h'.1 x y hx hy
  have hF := h.1 u v hu hv
  exact ⟨a*g x y+f u v*c,b*g x y+f u v*d,(ha.mul hg).add (hF.mul hc),(hb.mul hg).add (hF.mul hd),
    by linear_combination (g x y)*he + (f u v)*hf⟩

private theorem exp_slope_bounds {a b : ℝ} :
    Real.exp a*(b-a) ≤ Real.exp b-Real.exp a ∧ Real.exp b-Real.exp a ≤ Real.exp b*(b-a) := by
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  have hu := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [← Real.exp_add, show a+(b-a)=b by ring] at hl
  rw [← Real.exp_add, show b+(a-b)=a by ring] at hu
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

private theorem slope_exists {I : Box} (f : ℝ → ℝ) {a b : ℝ}
    (ha : a < b) (hl : (I.lo:ℝ)*(b-a) ≤ f b-f a) (hh : f b-f a ≤ (I.hi:ℝ)*(b-a)) :
    ∃ t, I.Contains t ∧ f b-f a = t*(b-a) := by
  have hab := sub_pos.mpr ha
  exact ⟨(f b-f a)/(b-a), ⟨(le_div_iff₀ hab).mpr hl,(div_le_iff₀ hab).mpr hh⟩,
    (div_mul_cancel₀ _ hab.ne').symm⟩

theorem exp_secant {I : Box} {a b : ℝ} (ha : I.Contains (Real.exp a)) (hb : I.Contains (Real.exp b)) :
    ∃ v, I.Contains v ∧ Real.exp a-Real.exp b = v*(a-b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨v,hv,he⟩ := slope_exists Real.exp h
      ((mul_le_mul_of_nonneg_right ha.1 (sub_nonneg.mpr h.le)).trans exp_slope_bounds.1)
      (exp_slope_bounds.2.trans (mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr h.le)))
    exact ⟨v,hv,by linear_combination -he⟩
  · exact ⟨Real.exp a,ha,by simp⟩
  · exact slope_exists Real.exp h
      ((mul_le_mul_of_nonneg_right hb.1 (sub_nonneg.mpr h.le)).trans exp_slope_bounds.1)
      (exp_slope_bounds.2.trans (mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr h.le)))

theorem Sound.exp {J : Jet} {X Y : Box} {f : ℝ → ℝ → ℝ} (h : J.Sound X Y f) :
    J.exp.Sound X Y (fun x y => Real.exp (f x y)) := by
  refine ⟨fun x y hx hy => (h.1 x y hx hy).fastExp, ?_⟩
  intro x y u v hx hy hu hv
  obtain ⟨a,b,ha,hb,he⟩ := h.2 x y u v hx hy hu hv
  obtain ⟨m,hm,hs⟩ := exp_secant (h.1 x y hx hy).fastExp (h.1 u v hu hv).fastExp
  exact ⟨m*a,m*b,hm.mul ha,hm.mul hb,by linear_combination hs + m*he⟩

private theorem max_slope_bounds {a b : ℝ} (h : a ≤ b) :
    0 ≤ max b 0-max a 0 ∧ max b 0-max a 0 ≤ b-a := by
  refine ⟨sub_nonneg.mpr (max_le_max_right 0 h), ?_⟩
  exact (max_sub_max_le_max b 0 a 0).trans (by simp [sub_nonneg.mpr h])

theorem pospart_secant (a b : ℝ) :
    ∃ v, (Box.mk 0 1).Contains v ∧ max a 0-max b 0 = v*(a-b) := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨v,hv,he⟩ := slope_exists (I := ⟨0,1⟩) (fun t => max t 0) h
      (by simpa using (max_slope_bounds h.le).1) (by simpa using (max_slope_bounds h.le).2)
    exact ⟨v,hv,by linear_combination -he⟩
  · exact ⟨0,by simp [Box.Contains],by simp⟩
  · exact slope_exists (fun t => max t 0) h
      (by simpa using (max_slope_bounds h.le).1) (by simpa using (max_slope_bounds h.le).2)

theorem Sound.posPart {J : Jet} {X Y : Box} {f : ℝ → ℝ → ℝ} (h : J.Sound X Y f) :
    J.posPart.Sound X Y (fun x y => max (f x y) 0) := by
  have hz : (Box.pt 0).Contains (0:ℝ) := by simpa only [Rat.cast_zero] using Box.contains_pt 0
  unfold Jet.posPart
  split_ifs with hneg hpos
  · apply (sound_constant hz).congrOn
    intro x y hx hy
    have hn : (J.value.hi:ℝ) ≤ 0 := by exact_mod_cast hneg
    exact (max_eq_right ((h.1 x y hx hy).2.trans hn)).symm
  · apply h.congrOn
    intro x y hx hy
    have hp : 0 ≤ (J.value.lo:ℝ) := by exact_mod_cast hpos
    exact (max_eq_left (hp.trans (h.1 x y hx hy).1)).symm
  · refine ⟨fun x y hx hy => (h.1 x y hx hy).maximum hz, ?_⟩
    intro x y u v hx hy hu hv
    obtain ⟨a,b,ha,hb,he⟩ := h.2 x y u v hx hy hu hv
    obtain ⟨m,hm,hs⟩ := pospart_secant (f x y) (f u v)
    exact ⟨m*a,m*b,hm.mul ha,hm.mul hb,by linear_combination hs + m*he⟩

end Jet
end SubadditiveProphet.Budgets.Interval
