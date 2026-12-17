import SubadditiveProphet.Refined.ComplementaryRebate
import SubadditiveProphet.Budgets.AffineBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace SubadditiveProphet.Refined
open Budgets.Interval Box

noncomputable section

def unanimousSlope : ℝ := 13 / 20

/-- Conditional lower bound on the probability of both rival hits after
suppressing earlier focal hits and all third-rival hits. -/
def thirdMass (z : ℝ) : ℝ := (max 0 (1 - Real.exp (2*z-1)))^2

def thirdRoom (v s σ l : ℝ) : ℝ :=
  2*v-v^2*r*Real.exp (-s)-2+r*Real.exp σ-unanimousSlope*l

def roomAdjustment (z : ℝ) : ℝ :=
  if z ≤ 56/100 then r*(Real.exp z-1)-unanimousSlope*z else -89/1000

/-- The lower bounds on the extra premium divided by \(r^3\), for each
of the sixteen equal date bins. -/
def thirdRate (z : ℝ) (i : Fin 16) : ℝ :=
  if i.val < 5 then earlySurvival * min (thirdMass z) (33/100)
  else
    let a : ℝ := i.val / 16
    let b : ℝ := (i.val+1 : ℝ) / 16
    Real.exp (-b) * min (thirdMass z) (max (29/1000) (r*(1-Real.exp (-a))+roomAdjustment z))

private theorem rPositive : 0 < r := Real.exp_pos _

private def rInterval : Box := expPoint (-1) 24
private def earlyExpInterval : Box := expPoint (5/16) 24
private def earlySurvivalInterval : Box := expPoint (-(5/16)) 24
private def factorInterval : Box := pt (21/16)

private theorem rInterval_contains : rInterval.Contains r := by
  simpa [rInterval,r] using contains_expPoint (-1) 24 (by decide) (by norm_num)

private theorem earlyExpInterval_contains : earlyExpInterval.Contains (Real.exp window) := by
  simpa [earlyExpInterval,window] using contains_expPoint (5/16) 24 (by decide) (by norm_num)

private theorem earlySurvivalInterval_contains : earlySurvivalInterval.Contains earlySurvival := by
  simpa [earlySurvivalInterval,earlySurvival,window] using contains_expPoint (-(5/16)) 24 (by decide) (by norm_num)

private theorem factorInterval_contains : factorInterval.Contains earlyFactor := by
  norm_num [factorInterval,earlyFactor,window,Contains,pt]

private theorem twiceFactor_pos : unanimousSlope < 2*earlyFactor*r := by
  have h := (((contains_pt 2).mul factorInterval_contains).mul rInterval_contains).sub (contains_pt (13/20))
  exact sub_pos.mp (by simpa [unanimousSlope] using h.pos (by decide +kernel))

private theorem twiceR_pos : unanimousSlope < 2*r := by
  have h := ((contains_pt 2).mul rInterval_contains).sub (contains_pt (13/20))
  exact sub_pos.mp (by simpa [unanimousSlope] using h.pos (by decide +kernel))

private theorem windowExp_lt_slope : r*Real.exp window < unanimousSlope := by
  have h := (contains_pt (13/20)).sub (rInterval_contains.mul earlyExpInterval_contains)
  exact sub_pos.mp (by simpa [unanimousSlope] using h.pos (by decide +kernel))

private theorem earlyRoom_at_zero : (33/100:ℝ) ≤ 2*earlyFactor-earlyFactor^2*r-2+r := by
  have h := (((((contains_pt 2).mul factorInterval_contains).sub
    ((factorInterval_contains.pow 2).mul rInterval_contains)).sub (contains_pt 2)).add rInterval_contains).sub
      (contains_pt (33/100))
  exact sub_nonneg.mp (by simpa using (h.pos (by decide +kernel)).le)

private theorem lateRoom_at_window : (29/1000:ℝ) ≤
    r*(Real.exp window-earlySurvival)-unanimousSlope*window := by
  have hWindow : (pt (5/16)).Contains window := by simpa [window] using contains_pt (5/16)
  have h := ((rInterval_contains.mul (earlyExpInterval_contains.sub earlySurvivalInterval_contains)).sub
      ((contains_pt (13/20)).mul hWindow)).sub (contains_pt (29/1000))
  exact sub_nonneg.mp (by simpa [unanimousSlope] using (h.pos (by decide +kernel)).le)

private theorem exp_weight_sum (v l : ℝ) :
    2*v ≤ v^2*Real.exp (-l)+Real.exp l := by
  have h := sq_nonneg (v*Real.exp (-l/2)-Real.exp (l/2))
  have on := Real.exp_add (-l/2) (l/2)
  have left := Real.exp_add (-l/2) (-l/2)
  have right := Real.exp_add (l/2) (l/2)
  rw [show -l/2+l/2=0 by ring, Real.exp_zero] at on
  rw [show -l/2+-l/2=-l by ring] at left
  rw [show l/2+l/2=l by ring] at right
  have hcalc : (v*Real.exp (-l/2)-Real.exp (l/2))^2 =
      v^2*Real.exp (-l)+Real.exp l-2*v := by
    rw [left, right, show 2*v = 2*v*(Real.exp (-l/2)*Real.exp (l/2)) by rw [← on,mul_one]]
    ring
  rw [hcalc] at h
  linarith only [h]

private theorem hasDerivAt_exp_neg (l : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-l)) l := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-l)).comp l (hasDerivAt_neg l)

private theorem earlyRoom_monotone :
    Monotone (fun l : ℝ => -earlyFactor^2*r*Real.exp (-l)+r*Real.exp l-unanimousSlope*l) := by
  let f (l : ℝ) := -earlyFactor^2*r*Real.exp (-l)+r*Real.exp l-unanimousSlope*l
  have hderiv (l : ℝ) :
      HasDerivAt f (earlyFactor^2*r*Real.exp (-l)+r*Real.exp l-unanimousSlope) l := by
    have h := (((hasDerivAt_exp_neg l).const_mul (-earlyFactor^2*r)).add
      ((Real.hasDerivAt_exp l).const_mul r)).sub ((hasDerivAt_id l).const_mul unanimousSlope)
    rw [show -earlyFactor^2*r * -Real.exp (-l) + r*Real.exp l - unanimousSlope*1 =
      earlyFactor^2*r*Real.exp (-l)+r*Real.exp l-unanimousSlope by ring] at h
    exact h
  apply monotone_of_deriv_nonneg (fun l => (hderiv l).differentiableAt)
  intro l
  rw [(hderiv l).deriv]
  have h := mul_le_mul_of_nonneg_left (exp_weight_sum earlyFactor l) rPositive.le
  nlinarith only [h, twiceFactor_pos]

private theorem lateRoom_monotone :
    Monotone (fun l : ℝ => r*(Real.exp l-Real.exp (-l))-unanimousSlope*l) := by
  let f (l : ℝ) := r*(Real.exp l-Real.exp (-l))-unanimousSlope*l
  have hderiv (l : ℝ) :
      HasDerivAt f (r*(Real.exp l+Real.exp (-l))-unanimousSlope) l := by
    have h := (((Real.hasDerivAt_exp l).sub (hasDerivAt_exp_neg l)).const_mul r).sub
      ((hasDerivAt_id l).const_mul unanimousSlope)
    rw [show r*(Real.exp l - -Real.exp (-l))-unanimousSlope*1 =
      r*(Real.exp l+Real.exp (-l))-unanimousSlope by ring] at h
    exact h
  apply monotone_of_deriv_nonneg (fun l => (hderiv l).differentiableAt)
  intro l
  rw [(hderiv l).deriv]
  have h := mul_le_mul_of_nonneg_left (exp_weight_sum 1 l) rPositive.le
  nlinarith only [h, twiceR_pos]

theorem thirdRoom_early {s σ l : ℝ} (hl : 0 ≤ l) (hls : l ≤ s) (hlσ : l ≤ σ) :
    (33/100:ℝ) ≤ thirdRoom earlyFactor s σ l := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hls))
    (mul_nonneg (sq_nonneg earlyFactor) rPositive.le)
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlσ) rPositive.le
  have h₃ := earlyRoom_monotone (a := 0) hl
  simp only [neg_zero, Real.exp_zero, mul_one, mul_zero, sub_zero] at h₃
  unfold thirdRoom
  linarith only [earlyRoom_at_zero,h₁,h₂,h₃]

/-- The prefix credit fits on the late schedule even before the cutoff,
which occurs on the grid cell crossing the cutoff. -/
theorem thirdRoom_late_nonneg {s σ l : ℝ} (hl : 0 ≤ l) (hls : l ≤ s) (hlσ : l ≤ σ) :
    0 ≤ thirdRoom 1 s σ l := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hls)) rPositive.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlσ) rPositive.le
  have h₃ := lateRoom_monotone (a := 0) hl
  simp only [neg_zero,Real.exp_zero,sub_self,mul_zero] at h₃
  unfold thirdRoom
  linarith only [h₁,h₂,h₃]

theorem thirdRoom_late {s σ l : ℝ} (hT : window ≤ s) (hls : l ≤ s) (hlσ : l ≤ σ) :
    (29/1000:ℝ) ≤ thirdRoom 1 s σ l := by
  have hσ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlσ) rPositive.le
  have h₀ := lateRoom_at_window
  unfold earlySurvival at h₀
  rcases le_total l window with hl | hl
  · have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hT)) rPositive.le
    have h₂ := mul_le_mul_of_nonneg_left (Budgets.exp_tangent window l) rPositive.le
    have h₄ := mul_le_mul_of_nonneg_right windowExp_lt_slope.le (sub_nonneg.mpr hl)
    unfold thirdRoom
    nlinarith only [h₀,hσ,h₁,h₂,h₄]
  · have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hls)) rPositive.le
    have h₂ := lateRoom_monotone hl
    unfold thirdRoom
    nlinarith only [h₀,hσ,h₁,h₂]

private def cutoffExpInterval : Box := expPoint (56/100) 24
private def trialExpInterval : Box := expPoint (57/100) 24

private theorem cutoffExpInterval_contains : cutoffExpInterval.Contains (Real.exp (56/100)) := by
  simpa [cutoffExpInterval] using contains_expPoint (56/100) 24 (by decide) (by norm_num)

private theorem trialExpInterval_contains : trialExpInterval.Contains (Real.exp (57/100)) := by
  simpa [trialExpInterval] using contains_expPoint (57/100) 24 (by decide) (by norm_num)

private theorem cutoffExp_lt_slope : r*Real.exp (56/100) < unanimousSlope := by
  have h := (contains_pt (13/20)).sub (rInterval_contains.mul cutoffExpInterval_contains)
  exact sub_pos.mp (by simpa [unanimousSlope] using h.pos (by decide +kernel))

private theorem trialExp_gt_slope : unanimousSlope < r*Real.exp (57/100) := by
  have h := (rInterval_contains.mul trialExpInterval_contains).sub (contains_pt (13/20))
  exact sub_pos.mp (by simpa [unanimousSlope] using h.pos (by decide +kernel))

private theorem trialIntercept_lower : (-89/1000:ℝ) ≤ r*(Real.exp (57/100)*(1-57/100)-1) := by
  have h := (rInterval_contains.mul
    ((trialExpInterval_contains.mul ((contains_pt 1).sub (contains_pt (57/100)))).sub
      (contains_pt 1))).sub (contains_pt (-89/1000))
  exact sub_nonneg.mp (by simpa using (h.pos (by decide +kernel)).le)

theorem roomAdjustment_lower {z l : ℝ} (hl : 0 ≤ l) (hlz : l ≤ z) :
    roomAdjustment z ≤ r*(Real.exp l-1)-unanimousSlope*l := by
  by_cases hz : z ≤ 56/100
  · rw [roomAdjustment,if_pos hz]
    have h₁ := mul_le_mul_of_nonneg_left (Budgets.exp_tangent z l) rPositive.le
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) rPositive.le
    have h₃ := mul_le_mul_of_nonneg_right (h₂.trans cutoffExp_lt_slope.le) (sub_nonneg.mpr hlz)
    nlinarith only [h₁,h₃]
  · rw [roomAdjustment,if_neg hz]
    have h₁ := mul_le_mul_of_nonneg_left (Budgets.exp_tangent (57/100) l) rPositive.le
    have h₂ := mul_le_mul_of_nonneg_right trialExp_gt_slope.le hl
    nlinarith only [trialIntercept_lower,h₁,h₂]

theorem thirdRoom_late_adjusted {s σ l z : ℝ} (hl : 0 ≤ l) (hlσ : l ≤ σ) (hlz : l ≤ z) :
    r*(1-Real.exp (-s))+roomAdjustment z ≤ thirdRoom 1 s σ l := by
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlσ) rPositive.le
  unfold thirdRoom
  nlinarith only [roomAdjustment_lower hl hlz,h]

/-- Both affine portions of the rebate schedule have slope at least the
first breakpoint until the plateau. -/
theorem cappedRebate_gain {b m n : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : m ≤ b*(2-b)) (hn : 0 ≤ n) :
    cappedRebate b m+b*min n (b*(2-b)-m) ≤ cappedRebate b (m+n) := by
  let d := min n (b*(2-b)-m)
  have hd : 0 ≤ d := le_min hn (sub_nonneg.mpr hm)
  have hd' : d ≤ n := min_le_left _ _
  have hdm : d ≤ b*(2-b)-m := min_le_right _ _
  change cappedRebate b m + b*d ≤
    min (b*(2-b)*(m+n)) (min (b^2*(1-b)+b*(m+n)) (b^2*(3-2*b)))
  apply le_min
  · have h := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) hd
    have h' := mul_le_mul_of_nonneg_left hd' (show 0 ≤ b*(2-b) from mul_nonneg hb (by linarith))
    nlinarith only [h,h',cappedRebate_le_tangent b m]
  · apply le_min
    · have h := mul_le_mul_of_nonneg_left hd' hb
      nlinarith only [h,cappedRebate_le_middle b m]
    · have h := mul_le_mul_of_nonneg_left hdm hb
      nlinarith only [h,cappedRebate_le_middle b m]

theorem thirdRate_nonneg (z : ℝ) (i : Fin 16) : 0 ≤ thirdRate z i := by
  have hm : 0 ≤ thirdMass z := sq_nonneg _
  unfold thirdRate
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (le_min hm (by norm_num))
  · exact mul_nonneg (Real.exp_pos _).le (le_min hm ((by norm_num : (0:ℝ) ≤ 29/1000).trans (le_max_left _ _)))

/-- The bin rate is a lower bound throughout the early part of that bin. -/
theorem thirdRate_early_lower {z s σ l : ℝ} {i : Fin 16} (hi : i.val < 5)
    (hs : s ≤ window) (hl : 0 ≤ l) (hls : l ≤ s) (hlσ : l ≤ σ) :
    thirdRate z i ≤ Real.exp (-s)*min (thirdMass z) (thirdRoom earlyFactor s σ l) := by
  rw [thirdRate,if_pos hi]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hs)) (min_le_min le_rfl (thirdRoom_early hl hls hlσ))
    (le_min (sq_nonneg _) (by norm_num)) (Real.exp_pos _).le

/-- The bin rate is a lower bound throughout a late date bin. -/
theorem thirdRate_late_lower {z s σ l : ℝ} {i : Fin 16} (hi : ¬ i.val < 5)
    (hT : window ≤ s) (ha : (i.val:ℝ)/16 ≤ s) (hb : s ≤ (i.val+1 : ℝ)/16)
    (hl : 0 ≤ l) (hls : l ≤ s) (hlσ : l ≤ σ) (hlz : l ≤ z) :
    thirdRate z i ≤ Real.exp (-s)*min (thirdMass z) (thirdRoom 1 s σ l) := by
  rw [thirdRate,if_neg hi]
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ha)) rPositive.le
  have h₁ := thirdRoom_late hT hls hlσ
  have h₂ := thirdRoom_late_adjusted (s := s) hl hlσ hlz
  have hr : max (29/1000) (r*(1-Real.exp (-(i.val/16)))+roomAdjustment z) ≤ thirdRoom 1 s σ l :=
    max_le h₁ (by linarith only [he,h₂])
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hb)) (min_le_min le_rfl hr)
    (le_min (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 29/1000).trans (le_max_left _ _))) (Real.exp_pos _).le

end
end SubadditiveProphet.Refined
