import Mathlib.Tactic
import Mathlib.Data.Rat.Floor

namespace SubadditiveProphet.Refined.ThreeDyadic

def unit : ℤ := 1099511627776

def value (x : ℤ) : ℚ := (x:ℚ)/unit

def mul (x y : ℤ) : ℤ := x*y/unit
def up (x y : ℤ) : ℤ := -mul (-x) y

def divLo (x y : ℤ) : ℤ := x*unit/y
def divHi (x y : ℤ) : ℤ := -divLo (-x) y

theorem value_mul_le (a b : ℤ) : value (mul a b) ≤ value a * value b := by
  have hu : (0:ℚ) < unit := by norm_num [unit]
  have he := Int.ediv_mul_le (a*b) (show unit ≠ 0 by norm_num [unit])
  have h : ((a*b/unit:ℤ):ℚ)*unit ≤ ((a*b:ℤ):ℚ) := by exact_mod_cast he
  calc
    value (mul a b) ≤ ((((a*b:ℤ):ℚ)/unit)/unit) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hu).2 h) hu.le
    _ = value a * value b := by unfold value; push_cast; field_simp

theorem mul_le_value_up (a b : ℤ) : value a * value b ≤ value (up a b) := by
  have h := value_mul_le (-a) b
  unfold value up at *
  push_cast at *
  rw [neg_div] at h ⊢
  simpa only [neg_mul,neg_neg] using neg_le_neg h

theorem value_divLo_le (a b : ℤ) (hb : 0 < b) : value (divLo a b) ≤ value a / value b := by
  have hu : (0:ℚ) < unit := by norm_num [unit]
  have hb' : (0:ℚ) < b := by exact_mod_cast hb
  have he := Int.ediv_mul_le (a*unit) hb.ne'
  have h : ((a*unit/b:ℤ):ℚ)*b ≤ ((a*unit:ℤ):ℚ) := by exact_mod_cast he
  calc
    value (divLo a b) ≤ ((((a*unit:ℤ):ℚ)/b)/unit) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hb').2 h) hu.le
    _ = value a / value b := by unfold value; push_cast; field_simp

theorem div_le_value_divHi (a b : ℤ) (hb : 0 < b) : value a / value b ≤ value (divHi a b) := by
  have h := value_divLo_le (-a) b hb
  unfold value divHi at *
  push_cast at *
  rw [neg_div] at h ⊢
  simpa only [neg_div,neg_neg] using neg_le_neg h


def roundTerm (x term d : ℤ) (upper : Bool) : ℤ :=
  if upper then (up term x+d-1)/d else mul term x/d

def taylorState (x : ℤ) (upper : Bool) : ℕ → ℤ × ℤ
  | 0 => (unit,unit)
  | n+1 =>
    let before := taylorState x upper n
    let term := roundTerm x before.2 (n+1:ℕ) upper
    (before.1+term,term)

/-- Taylor terms are rounded at each step. The upper polynomial includes
twice the first omitted term on the domain used by the scalar checker. -/
def expNonneg (x : ℤ) (upper : Bool) : ℤ :=
  let terms := taylorState x upper 24
  if upper then terms.1+2*roundTerm x terms.2 25 true else terms.1

def exponential (x : ℤ) (upper : Bool) : ℤ :=
  if x < 0 then
    if upper then divHi unit (expNonneg (-x) false) else divLo unit (expNonneg (-x) true)
  else expNonneg x upper

def phi (x : ℤ) (upper : Bool) : ℤ :=
  if x=0 then unit else
    if upper then divHi (exponential x true-unit) x
    else divLo (exponential x false-unit) x

def r : ℤ := exponential (-unit) false
def rhi : ℤ := exponential (-unit) true
def r2 : ℤ := mul r r
def r2hi : ℤ := up rhi rhi
def r3hi : ℤ := up r2hi rhi
def window : ℤ := 5*unit/16

end SubadditiveProphet.Refined.ThreeDyadic
