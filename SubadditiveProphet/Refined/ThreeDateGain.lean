import SubadditiveProphet.Refined.ThreeDateCertificate

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open SubadditiveProphet

def boxedGain : ℚ := (totalWeight : ℚ)/(scale*bins^3 : ℕ)
def boxedVolume : ℚ := (totalCount : ℚ)/(bins^3 : ℕ)
def maximumSectionGain : ℚ := (rowWeight[0]?.getD 0 : ℕ)/(scale*bins^2 : ℕ)
def earlySectionArea : ℚ := (rowCount[0]?.getD 0 : ℕ)/(bins^2 : ℕ)
def lateSectionArea : ℚ := (rowCount[30]?.getD 0 : ℕ)/(bins^2 : ℕ)

private theorem boxedGain_nonneg : 0 ≤ boxedGain := by unfold boxedGain; positivity
private theorem boxedVolume_nonneg : 0 ≤ boxedVolume := by unfold boxedVolume; positivity
private theorem maximumSectionGain_nonneg : 0 ≤ maximumSectionGain := by unfold maximumSectionGain; positivity

private theorem gain_numeric : (725/1000000 : ℚ) < rLo^3 * boxedGain := by decide +kernel

private theorem x_cost_numeric :
    3*rHi^3*maximumSectionGain+2*rHi^3*boxedVolume*stretchUpper < (266/10000 : ℚ) := by decide +kernel

private theorem y_cost_numeric :
    3*rHi^3*maximumSectionGain+rHi^3*boxedVolume*stretchUpper < (182/10000 : ℚ) := by decide +kernel

/-- Numerical estimate for the three-date gain after removing coincident dates
and increasing the all-hit return by its overlap factor. -/
theorem net_gain_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (725/1000000 : ℝ) - (266/10000 : ℝ)*x - (182/10000 : ℝ)*y <
      r^3 * ((boxedGain : ℝ) - 3*(x+y)*(maximumSectionGain : ℝ) -
        (boxedVolume : ℝ)*Real.exp (1/10)*(2*x+y)) := by
  have hr : 0 < r := Real.exp_pos _
  have hrLo : 0 ≤ (rLo : ℝ) := by exact_mod_cast (show 0 ≤ rLo by norm_num [rLo])
  have hpowLo := pow_le_pow_left₀ hrLo r_lower 3
  have hpowHi := pow_le_pow_left₀ hr.le r_upper 3
  have hP : 0 ≤ (boxedGain : ℝ) := by exact_mod_cast boxedGain_nonneg
  have hA : 0 ≤ (maximumSectionGain : ℝ) := by exact_mod_cast maximumSectionGain_nonneg
  have hB : 0 ≤ (boxedVolume : ℝ) := by exact_mod_cast boxedVolume_nonneg
  have hg : (725/1000000 : ℝ) < (rLo : ℝ)^3 * (boxedGain : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr gain_numeric
    push_cast at h
    exact h
  have h₁ : (rLo : ℝ)^3 * (boxedGain : ℝ) ≤ r^3 * (boxedGain : ℝ) :=
    mul_le_mul_of_nonneg_right hpowLo hP
  have h₂ : 3*r^3*(maximumSectionGain : ℝ) ≤ 3*(rHi : ℝ)^3*(maximumSectionGain : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowHi (by norm_num)) hA
  have h₃ : r^3*(boxedVolume : ℝ)*Real.exp (1/10) ≤ (rHi : ℝ)^3*(boxedVolume : ℝ)*(stretchUpper : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hpowHi hB) stretch_upper (Real.exp_pos _).le
      (by exact mul_nonneg (pow_nonneg (hr.le.trans r_upper) _) hB)
  have hX := (Rat.cast_lt (K := ℝ)).mpr x_cost_numeric
  have hY := (Rat.cast_lt (K := ℝ)).mpr y_cost_numeric
  push_cast at hX hY
  have hxcoef : 3*r^3*(maximumSectionGain : ℝ)+2*r^3*(boxedVolume : ℝ)*Real.exp (1/10) ≤ 266/10000 := by
    linarith only [h₂,h₃,hX]
  have hycoef : 3*r^3*(maximumSectionGain : ℝ)+r^3*(boxedVolume : ℝ)*Real.exp (1/10) ≤ 182/10000 := by
    linarith only [h₂,h₃,hY]
  nlinarith only [hg,h₁,mul_le_mul_of_nonneg_right hxcoef hx,mul_le_mul_of_nonneg_right hycoef hy]

private theorem early_room_numeric :
    (1-rLo)*(85/1000) + rHi*stretchUpper*earlySectionArea <
      2*(21/16)-(21/16)^2*rHi-(2-rLo) := by decide +kernel

private theorem late_room_numeric :
    (1-rLo)*(85/1000) + rHi*stretchUpper*lateSectionArea < 2-lateBreakpointUpper-(2-rLo) := by
  decide +kernel

private theorem area_cost_upper {A : ℚ} (hA : 0 ≤ (A : ℝ)) :
    (1-r)*(85/1000) + r*Real.exp (1/10)*(A : ℝ) ≤ (1-(rLo : ℝ))*(85/1000) +
      (rHi : ℝ)*(stretchUpper : ℝ)*(A : ℝ) := by
  refine add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub_left r_lower _) (by norm_num)) ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul r_upper stretch_upper (Real.exp_pos _).le ((Real.exp_pos _).le.trans r_upper)) hA

theorem early_room {a : ℝ} (ha : a ≤ r) :
    (1-r)*(85/1000) + r*Real.exp (1/10)*(earlySectionArea : ℝ) <
      2*(21/16)-(21/16)^2*a-(2-r) := by
  have hc := area_cost_upper (A := earlySectionArea) (by
    exact_mod_cast (show 0 ≤ earlySectionArea by unfold earlySectionArea; positivity))
  have h := (Rat.cast_lt (K := ℝ)).mpr early_room_numeric
  push_cast at h
  linarith only [hc,h,ha,r_lower,r_upper]

theorem late_room {a : ℝ} (ha : a ≤ r*Real.exp (-(5/16))) :
    (1-r)*(85/1000) + r*Real.exp (1/10)*(lateSectionArea : ℝ) <
      2-a-(2-r) := by
  have hc := area_cost_upper (A := lateSectionArea) (by
    exact_mod_cast (show 0 ≤ lateSectionArea by unfold lateSectionArea; positivity))
  have h := (Rat.cast_lt (K := ℝ)).mpr late_room_numeric
  push_cast at h
  linarith only [hc,h,ha.trans late_breakpoint_upper,r_lower]

end SubadditiveProphet.Refined.ThreeDateCertificate
