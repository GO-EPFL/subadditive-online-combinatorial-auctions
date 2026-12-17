import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace SubadditiveProphet.Refined.ThreeRecords

/-- Completing the square controls the loss from the largest pair imbalance. -/
theorem variance_absorbs_pair_imbalance {R D V a y dmax : ℝ}
    (hR : 0 < R) (hD : 0 ≤ D) (hV : 0 ≤ V) (ha : a ≤ 2*y/3)
    (haV : a^2 ≤ 2*V/3) (hDmax : D ≤ dmax*y) :
    max 0 ((2-dmax/R)/3) * y*D ≤ R/2*V + (2*y/3-a)*D := by
  have hbase : 0 ≤ R/2*V + (2*y/3-a)*D :=
    add_nonneg (mul_nonneg (by positivity) hV) (mul_nonneg (sub_nonneg.mpr ha) hD)
  have hsq : a*D ≤ (3*R/4)*a^2 + D^2/(3*R) := by
    have hp : 0 < 12*R := by positivity
    have h := div_nonneg (sq_nonneg (3*R*a-2*D)) hp.le
    have he : (3*R*a-2*D)^2/(12*R) = (3*R/4)*a^2 + D^2/(3*R)-a*D := by
      field_simp [hR.ne']
      ring
    rw [he] at h
    linarith only [h]
  have hv := mul_le_mul_of_nonneg_left haV (show 0 ≤ 3*R/4 by positivity)
  have hD2 : D^2/(3*R) ≤ dmax*y*D/(3*R) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hDmax hD
  have haD : a*D ≤ R/2*V+dmax*y*D/(3*R) := by
    nlinarith only [hsq,hv,hD2]
  by_cases hz : 0 ≤ (2-dmax/R)/3
  · rw [max_eq_right hz]
    have he : (2-dmax/R)/3*y*D = 2*y/3*D - dmax*y*D/(3*R) := by
      field_simp [hR.ne']
    rw [he]
    linarith only [haD]
  · rw [max_eq_left (le_of_lt (lt_of_not_ge hz)), zero_mul, zero_mul]
    exact hbase

/-- The largest squared deviation is bounded by two thirds of the variance
when the three deviations sum to zero. -/
theorem deviation_sq_le {a b c : ℝ} (hs : a+b+c = 0) :
    a^2 ≤ (2/3)*(a^2+b^2+c^2) := by
  have he : a = -(b+c) := by linarith only [hs]
  rw [he]
  nlinarith only [sq_nonneg (b-c)]


open Set Finset
open scoped BigOperators

private theorem exp_minus_quadratic_convex :
    ConvexOn ℝ (Ici 0) (fun x => Real.exp x-x^2/2) := by
  let f (x : ℝ) := Real.exp x-x^2/2
  have hDeriv (x : ℝ) : HasDerivAt f (Real.exp x - x) x := by
    have h := (Real.hasDerivAt_exp x).sub ((hasDerivAt_pow 2 x).div_const 2)
    have h₂ : ((2:ℕ):ℝ)*x^(2-1)/2=x := by norm_num
    rw [h₂] at h
    exact h
  have h' : deriv f = (fun x => Real.exp x-x) := funext fun x => (hDeriv x).deriv
  have h'' (x : ℝ) : HasDerivAt (fun x => Real.exp x-x) (Real.exp x-1) x :=
    (Real.hasDerivAt_exp x).sub (hasDerivAt_id x)
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) ?_ ?_ ?_ ?_
  · exact (fun x _ => (hDeriv x).continuousAt.continuousWithinAt)
  · exact (fun x _ => (hDeriv x).differentiableAt.differentiableWithinAt)
  · rw [h']
    exact (fun x _ => (h'' x).differentiableAt.differentiableWithinAt)
  · intro x hx
    change 0 ≤ deriv (deriv f) x
    rw [h', (h'' x).deriv]
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (interior_subset hx))

/-- The exponential Jensen gap is at least half the variance on
nonnegative arguments. This keeps the factor exp(x) outside the variance. -/
theorem exponential_pair_variance {x a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3*(Real.exp (x+(a+b+c)/3)-1)+
       Real.exp x*((a-(a+b+c)/3)^2+(b-(a+b+c)/3)^2+(c-(a+b+c)/3)^2)/2 ≤
      (Real.exp (x+a)-1)+(Real.exp (x+b)-1)+(Real.exp (x+c)-1) := by
  let p : Fin 3 → ℝ := ![a,b,c]
  have hmem : ∀ j ∈ (univ : Finset (Fin 3)), p j ∈ Set.Ici 0 := by
    intro j _
    fin_cases j <;> assumption
  have hJ := exp_minus_quadratic_convex.map_sum_le (t := (univ : Finset (Fin 3))) (p := p)
    (w := fun _ : Fin 3 => (1/3:ℝ)) (fun _ _ => by norm_num) (by norm_num) hmem
  simp only [Fin.sum_univ_three,smul_eq_mul] at hJ
  change Real.exp (1/3*a+1/3*b+1/3*c)-(1/3*a+1/3*b+1/3*c)^2/2 ≤
    1/3*(Real.exp a-a^2/2)+1/3*(Real.exp b-b^2/2)+1/3*(Real.exp c-c^2/2) at hJ
  let m := (a+b+c)/3
  rw [show 1/3*a+1/3*b+1/3*c=m by dsimp [m]; ring] at hJ
  have hg : 3*Real.exp m+((a-m)^2+(b-m)^2+(c-m)^2)/2 ≤ Real.exp a+Real.exp b+Real.exp c := by
    dsimp [m] at *
    nlinarith only [hJ]
  have hmul := mul_le_mul_of_nonneg_left hg (Real.exp_pos x).le
  simp only [Real.exp_add]
  change 3*(Real.exp x*Real.exp m-1)+Real.exp x*((a-m)^2+(b-m)^2+(c-m)^2)/2 ≤ _
  nlinarith only [hmul]

end SubadditiveProphet.Refined.ThreeRecords
