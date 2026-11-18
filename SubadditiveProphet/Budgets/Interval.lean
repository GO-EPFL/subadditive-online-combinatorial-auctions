import SubadditiveProphet.Constants

/-! Rational boxes and their sound interpretation over the reals. -/
namespace SubadditiveProphet.Budgets.Interval

structure Box where
  lo : ℚ
  hi : ℚ

namespace Box

def Contains (I : Box) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def pt (a : ℚ) : Box := ⟨a,a⟩

def add (I J : Box) : Box := ⟨I.lo + J.lo, I.hi + J.hi⟩

def neg (I : Box) : Box := ⟨-I.hi,-I.lo⟩

def sub (I J : Box) : Box := add I (neg J)

def mul (I J : Box) : Box :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
    max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))⟩

def inv (I : Box) : Box := ⟨I.hi⁻¹,I.lo⁻¹⟩

def div (I J : Box) : Box := mul I (inv J)

def pow (I : Box) : ℕ → Box
  | 0 => pt 1
  | n + 1 => mul (pow I n) I

def maximum (I J : Box) : Box := ⟨max I.lo J.lo,max I.hi J.hi⟩

theorem contains_pt (a : ℚ) : (pt a).Contains (a : ℝ) := ⟨le_rfl,le_rfl⟩

theorem Contains.add {I J : Box} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.add J).Contains (x+y) := by
  change (((I.lo + J.lo : ℚ) : ℝ) ≤ x+y ∧ x+y ≤ ((I.hi + J.hi : ℚ) : ℝ))
  push_cast
  exact ⟨add_le_add hI.1 hJ.1,add_le_add hI.2 hJ.2⟩

theorem Contains.neg {I : Box} {x : ℝ} (hI : I.Contains x) : I.neg.Contains (-x) := by
  simpa only [Contains,Box.neg,Rat.cast_neg] using And.intro (neg_le_neg hI.2) (neg_le_neg hI.1)

theorem Contains.sub {I J : Box} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Box.sub,sub_eq_add_neg] using hI.add hJ.neg

private theorem mul_mono_segment (t : ℝ) {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (t*l) (t*h) ≤ t*x ∧ t*x ≤ max (t*l) (t*h) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hl ht),
      (mul_le_mul_of_nonneg_left hh ht).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hh ht),
      (mul_le_mul_of_nonpos_left hl ht).trans (le_max_left ..)⟩

theorem Contains.mul {I J : Box} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  have hx := mul_mono_segment y hI.1 hI.2
  have hl := mul_mono_segment (I.lo : ℝ) hJ.1 hJ.2
  have hh := mul_mono_segment (I.hi : ℝ) hJ.1 hJ.2
  simp only [Contains,Box.mul,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  exact ⟨(min_le_min hl.1 hh.1).trans (by simpa only [mul_comm y] using hx.1),
    (by simpa only [mul_comm y] using hx.2 :
      x*y ≤ max ((I.lo : ℝ)*y) ((I.hi : ℝ)*y)).trans (max_le_max hl.2 hh.2)⟩

theorem Contains.inv {I : Box} {x : ℝ} (hI : I.Contains x) (h : 0 < I.lo) :
    I.inv.Contains x⁻¹ := by
  have hp : 0 < (I.lo : ℝ) := by exact_mod_cast h
  simpa only [Contains,Box.inv,Rat.cast_inv] using
    And.intro (inv_anti₀ (hp.trans_le hI.1) hI.2) (inv_anti₀ hp hI.1)

theorem Contains.div {I J : Box} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y)
    (h : 0 < J.lo) : (I.div J).Contains (x/y) := by
  simpa only [Box.div,div_eq_mul_inv] using hI.mul (hJ.inv h)

theorem Contains.pow {I : Box} {x : ℝ} (hI : I.Contains x) (n : ℕ) :
    (I.pow n).Contains (x^n) := by
  induction n with
  | zero => simp [Box.pow,pt,Contains]
  | succ n ih => simpa only [Box.pow,pow_succ] using ih.mul hI

theorem Contains.maximum {I J : Box} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.maximum J).Contains (max x y) := by
  simp only [Contains,Box.maximum,Rat.cast_max]
  exact ⟨max_le_max hI.1 hJ.1,max_le_max hI.2 hJ.2⟩

theorem Contains.pos {I : Box} {x : ℝ} (hI : I.Contains x) (h : 0 < I.lo) : 0 < x :=
  (Rat.cast_pos.2 h).trans_le hI.1

theorem Contains.neg_of_hi {I : Box} {x : ℝ} (hI : I.Contains x) (h : I.hi < 0) : x < 0 :=
  hI.2.trans_lt (by exact_mod_cast h)

theorem Contains.weaken {I J : Box} {x : ℝ} (hI : I.Contains x) (hl : J.lo ≤ I.lo) (hh : I.hi ≤ J.hi) :
    J.Contains x :=
  ⟨(Rat.cast_le.2 hl).trans hI.1,hI.2.trans (Rat.cast_le.2 hh)⟩

def expPoint (z : ℚ) (n : ℕ) : Box :=
  let s := ∑ m ∈ Finset.range n, z^m / (m.factorial : ℚ)
  let er := |z|^n * (((n+1 : ℕ) : ℚ) / ((n.factorial : ℚ)*n))
  ⟨s-er,s+er⟩

theorem contains_expPoint (z : ℚ) (n : ℕ) (hn : 0 < n) (hz : |z| ≤ 1) :
    (expPoint z n).Contains (Real.exp (z : ℝ)) := by
  have h := Real.exp_bound (x := (z : ℝ)) (n := n) (by exact_mod_cast hz) hn
  simp only [Contains,expPoint,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    Rat.cast_abs,Rat.cast_natCast,Rat.cast_sum,Nat.cast_succ]
  simp only [abs_le,Nat.cast_succ] at h
  constructor <;> linarith [h.1,h.2]

def exp (I : Box) (n : ℕ) : Box := ⟨(expPoint I.lo n).lo,(expPoint I.hi n).hi⟩

theorem Contains.exp {I : Box} {x : ℝ} (hI : I.Contains x) {n : ℕ} (hn : 0 < n)
    (hl : |I.lo| ≤ 1) (hh : |I.hi| ≤ 1) : (I.exp n).Contains (Real.exp x) :=
  ⟨(contains_expPoint I.lo n hn hl).1.trans (Real.exp_le_exp.mpr hI.1),
    (Real.exp_le_exp.mpr hI.2).trans (contains_expPoint I.hi n hn hh).2⟩

end Box
end SubadditiveProphet.Budgets.Interval
