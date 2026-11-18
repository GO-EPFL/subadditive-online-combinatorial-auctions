import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! The limiting opening price and prophet benchmark in the manuscript. -/
namespace SubadditiveProphet
noncomputable section

def r : ℝ := Real.exp (-1)
def c : ℝ := 1 - r
def T : ℝ := 91 / 500
def earlyExp : ℝ := Real.exp (-T)
def boost : ℝ := 7 / 25 * r^3 * c * earlyExp * (1 - earlyExp)
def H : ℝ := r^3 * c^3 / 4 + boost * T
def Z : ℝ := 2 * r^3 * c - r^4 * (1 - r^2) / 2
def Dstar : ℝ := 2 * Z - r^3 * c
def b : ℝ := r * c^2
def dbar : ℝ := r^3 * c^2
def beta : ℝ := 22 / 10^7
def b₂ : ℝ := 8703 / 10^8
def U : ℝ := c + b - Z - 3 * dbar - 4 * H - beta
def G : ℝ := 2 * b + c^2 - 6 * dbar - 6 * H - 2 * beta
def opening : ℝ := U + b₂
def benchmark : ℝ := 1 - Dstar - 3 * H + G + 3 * b₂
def rho : ℝ := opening / benchmark
def cutoff : ℝ := 0.444210995037080

private structure Bounds (x lo hi : ℝ) : Prop where
  lower : lo ≤ x
  upper : x ≤ hi

private theorem pt (x : ℝ) : Bounds x x x := ⟨le_rfl, le_rfl⟩

private theorem Bounds.add {x l h y m n : ℝ} (a : Bounds x l h) (b : Bounds y m n) :
    Bounds (x+y) (l+m) (h+n) :=
  ⟨add_le_add a.lower b.lower, add_le_add a.upper b.upper⟩

private theorem Bounds.sub {x l h y m n : ℝ} (a : Bounds x l h) (b : Bounds y m n) :
    Bounds (x-y) (l-n) (h-m) :=
  ⟨sub_le_sub a.lower b.upper, sub_le_sub a.upper b.lower⟩

private theorem Bounds.mul {x l h y m n : ℝ} (a : Bounds x l h) (b : Bounds y m n)
    (hl : 0 ≤ l := by norm_num) (hm : 0 ≤ m := by norm_num) :
    Bounds (x*y) (l*m) (h*n) :=
  ⟨mul_le_mul a.lower b.lower hm (hl.trans a.lower),
    mul_le_mul a.upper b.upper (hm.trans b.lower) (hl.trans (a.lower.trans a.upper))⟩

private theorem Bounds.pow {x l h : ℝ} (a : Bounds x l h) (i : ℕ)
    (hl : 0 ≤ l := by norm_num) : Bounds (x^i) (l^i) (h^i) :=
  ⟨pow_le_pow_left₀ hl a.lower i, pow_le_pow_left₀ (hl.trans a.lower) a.upper i⟩

private theorem Bounds.div {x l h y m n : ℝ} (a : Bounds x l h) (b : Bounds y m n)
    (hl : 0 ≤ l := by norm_num) (hm : 0 < m := by norm_num) :
    Bounds (x/y) (l/n) (h/m) :=
  ⟨div_le_div₀ (hl.trans a.lower) a.lower (hm.trans_le b.lower) b.upper,
    div_le_div₀ (hl.trans (a.lower.trans a.upper)) a.upper hm b.lower⟩

set_option maxHeartbeats 4000000 in
private theorem r_bounds : Bounds r 0.36787944117144232159 0.36787944117144232160 := by
  have h := Real.exp_bound (x := -1) (by norm_num) (n := 24) (by decide)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> unfold r <;> linarith

set_option maxHeartbeats 4000000 in
private theorem earlyExp_bounds :
    Bounds earlyExp 0.833601340415735308741 0.833601340415735308742 := by
  have h := Real.exp_bound (x := -(91/500)) (by norm_num) (n := 18) (by decide)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> unfold earlyExp T <;> linarith

set_option maxHeartbeats 5000000 in
private theorem price_enclosures :
    Bounds opening 0.6510306185269823 0.6510306185269825 ∧
    Bounds benchmark 1.465582 1.466 ∧
    0.444210995037079 < rho ∧ rho < cutoff := by
  have hr := r_bounds
  have he := earlyExp_bounds
  have hc := (pt 1).sub hr
  have hj := (((((pt (7/25)).mul (hr.pow 3)).mul hc).mul he).mul ((pt 1).sub he))
  have hH := (((hr.pow 3).mul (hc.pow 3)).div (pt 4)).add (hj.mul (pt (91/500)))
  have hZ := (((pt 2).mul (hr.pow 3)).mul hc).sub
    (((hr.pow 4).mul ((pt 1).sub (hr.pow 2))).div (pt 2))
  have hD := ((pt 2).mul hZ).sub ((hr.pow 3).mul hc)
  have hb := hr.mul (hc.pow 2)
  have hd := (hr.pow 3).mul (hc.pow 2)
  have hU := (((((hc.add hb).sub hZ).sub ((pt 3).mul hd)).sub ((pt 4).mul hH))).sub
    (pt (22/10^7))
  have hG := (((((pt 2).mul hb).add (hc.pow 2)).sub ((pt 6).mul hd)).sub
    ((pt 6).mul hH)).sub ((pt 2).mul (pt (22/10^7)))
  have hP := hU.add (pt (8703/10^8))
  have hO := ((((pt 1).sub hD).sub ((pt 3).mul hH)).add hG).add
    ((pt 3).mul (pt (8703/10^8)))
  have hR := hP.div hO
  refine ⟨⟨le_trans ?_ hP.lower, le_trans hP.upper ?_⟩,
    ⟨le_trans ?_ hO.lower, le_trans hO.upper ?_⟩,
    lt_of_lt_of_le ?_ hR.lower, lt_of_le_of_lt hR.upper ?_⟩ <;> norm_num [cutoff]

theorem opening_pos : 0 < opening :=
  lt_of_lt_of_le (by norm_num) price_enclosures.1.lower

theorem benchmark_pos : 0 < benchmark :=
  lt_of_lt_of_le (by norm_num) price_enclosures.2.1.lower

/-- Both strict decimal endpoints in the last display of the appendix. -/
theorem rho_interval : 0.444210995037079 < rho ∧ rho < cutoff :=
  price_enclosures.2.2

theorem r_coarse : 0.3678 < r ∧ r < 0.368 :=
  ⟨lt_of_lt_of_le (by norm_num) r_bounds.lower, lt_of_le_of_lt r_bounds.upper (by norm_num)⟩

theorem earlyExp_coarse : 5/6 < earlyExp ∧ earlyExp < 1 :=
  ⟨lt_of_lt_of_le (by norm_num) earlyExp_bounds.lower, lt_of_le_of_lt earlyExp_bounds.upper (by norm_num)⟩

theorem opening_gt_c : c < opening := by
  unfold c
  linarith [price_enclosures.1.lower,r_coarse.1]

theorem twoRecord_slack_at_zero :
    4/1000 < r^2/2 + r^3*c*(1-r) - r^3*(2-r) - boost := by
  have hr := r_bounds
  have hc := (pt 1).sub hr
  have he := earlyExp_bounds
  have hj := (((((pt (7/25)).mul (hr.pow 3)).mul hc).mul he).mul ((pt 1).sub he))
  have h := (((((hr.pow 2).div (pt 2)).add (((hr.pow 3).mul hc).mul hc)).sub
    ((hr.pow 3).mul ((pt 2).sub hr))).sub hj).lower
  exact lt_of_lt_of_le (by norm_num) h

theorem cutoff_lt_four_ninths : cutoff < 4/9 := by norm_num [cutoff]

end
end SubadditiveProphet
