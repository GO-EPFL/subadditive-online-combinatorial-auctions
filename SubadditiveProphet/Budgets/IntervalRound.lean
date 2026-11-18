import SubadditiveProphet.Budgets.Interval

/-! Outward rounding on a rational grid keeps the box computations small. -/
namespace SubadditiveProphet.Budgets.Interval.Box

private def grid : ℚ := 10^9

def roundOut (I : Box) : Box :=
  ⟨(⌊I.lo*grid⌋ : ℚ)/grid,(⌈I.hi*grid⌉ : ℚ)/grid⟩

theorem Contains.roundOut {I : Box} {v : ℝ} (h : I.Contains v) :
    I.roundOut.Contains v := by
  apply h.weaken
  · exact (div_le_iff₀ (by norm_num [grid])).2 (Int.floor_le _)
  · exact (le_div_iff₀ (by norm_num [grid])).2 (Int.le_ceil _)

def roundedExp (I : Box) : Box := (I.exp 10).roundOut

def roundedDiv (I J : Box) : Box := (I.div J).roundOut

theorem Contains.roundedExp {I : Box} {v : ℝ} (h : I.Contains v)
    (hl : |I.lo| ≤ 1) (hh : |I.hi| ≤ 1) : I.roundedExp.Contains (Real.exp v) :=
  (h.exp (by decide) hl hh).roundOut

theorem Contains.roundedDiv {I J : Box} {v w : ℝ} (h : I.Contains v) (hJ : J.Contains w)
    (hp : 0 < J.lo) : (I.roundedDiv J).Contains (v/w) :=
  (h.div hJ hp).roundOut

end SubadditiveProphet.Budgets.Interval.Box
