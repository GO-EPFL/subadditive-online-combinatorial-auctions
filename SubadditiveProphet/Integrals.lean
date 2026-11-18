import SubadditiveProphet.Constants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Closed forms of the three rebate integrals. -/
namespace SubadditiveProphet
open Real intervalIntegral
noncomputable section

private theorem survival_integral (n : ℝ) (hn : n ≠ 0) :
    (∫ s in (0:ℝ)..1, exp (n*s)) = (exp n-1)/n := by
  rw [integral_comp_mul_left exp hn]
  simp [integral_exp,div_eq_inv_mul]

private theorem survival_one : (∫ s in (0:ℝ)..1, exp (-s)) = c := by
  simp [c,r]

private theorem survival_two : (∫ s in (0:ℝ)..1, exp (-s)^2) = (1-r^2)/2 := by
  have hf (s : ℝ) : exp (-s)^2 = exp ((-2)*s) := by
    rw [sq,← exp_add]; ring_nf
  rw [intervalIntegral.integral_congr (fun s _ => hf s),survival_integral _ (by norm_num)]
  have hr : exp (-2) = r^2 := by simpa [r] using (hf 1).symm
  rw [hr]; ring

private theorem integral_quadratic (a b : ℝ) :
    (∫ s in (0:ℝ)..1, a*exp (-s)-b*exp (-s)^2) = a*c-b*((1-r^2)/2) := by
  rw [integral_sub, integral_const_mul, integral_const_mul,survival_one,survival_two]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem integral_base_rebate :
    (∫ s in (0:ℝ)..1, r^3*exp (-s)*(2-r*exp (-s))) = Z := by
  calc
    _ = ∫ s in (0:ℝ)..1, (2*r^3)*exp (-s)-r^4*exp (-s)^2 := by
      apply integral_congr; intro s _; ring
    _ = _ := by rw [integral_quadratic]; unfold Z; ring

theorem integral_two_rival_premium :
    (∫ s in (0:ℝ)..1, (r^3*c)*exp (-s)) = dbar := by
  rw [integral_const_mul, survival_one]; unfold dbar; ring

/-- Split off the rectangle on [0,T] so its endpoint convention is immaterial. -/
theorem integral_additional_rebate :
    (∫ s in (0:ℝ)..1, (r^3*c/2)*exp (-s)*(1-exp (-s))) + boost*T = H := by
  have h : (∫ s in (0:ℝ)..1, (r^3*c/2)*exp (-s)*(1-exp (-s))) =
      (r^3*c/2)*c-(r^3*c/2)*((1-r^2)/2) := by
    rw [← integral_quadratic]; apply integral_congr; intro s _; ring
  rw [h]; unfold H c; ring

end
end SubadditiveProphet
