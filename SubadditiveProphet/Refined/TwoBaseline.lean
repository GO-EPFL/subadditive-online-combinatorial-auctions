import SubadditiveProphet.Budgets.Rectangles
import SubadditiveProphet.Refined.Constants

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset

/-- A dual bound for the average over a subset of equal-width bins.
The candidate threshold is arbitrary, so the arithmetic verifier need not
trust the sorting routine used to choose it. -/
theorem weighted_sum_le_of_threshold {ι : Type} (s : Finset ι) {v μ : ι → ℝ}
    {width mass floor level average : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ width)
    (hmass : ∑ i ∈ s, μ i = mass) (hfloor : floor ≤ mass)
    (havg : level ≤ average)
    (hdual : width * (∑ i ∈ s, max 0 (v i - level)) ≤ (average - level) * floor) :
    ∑ i ∈ s, v i * μ i ≤ average * mass := by
  have hi (i : ι) (hi : i ∈ s) : (v i - level) * μ i ≤ width * max 0 (v i - level) := by
    calc
      _ ≤ max 0 (v i - level) * μ i :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hμ i hi).1
      _ ≤ max 0 (v i - level) * width :=
        mul_le_mul_of_nonneg_left (hμ i hi).2 (le_max_left _ _)
      _ = _ := mul_comm _ _
  have hs := sum_le_sum hi
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hmass] at hs
  have htail := mul_le_mul_of_nonneg_left hfloor (sub_nonneg.mpr havg)
  linarith only [hs, hdual, htail, show
    (average - level) * mass = average * mass - level * mass by ring]

theorem weighted_sum_le_of_uniform {ι : Type} (s : Finset ι) {v μ : ι → ℝ}
    {mass average : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hv : ∀ i ∈ s, v i ≤ average)
    (hmass : ∑ i ∈ s, μ i = mass) :
    ∑ i ∈ s, v i * μ i ≤ average * mass := by
  calc
    _ ≤ ∑ i ∈ s, average * μ i := sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hv i hi) (hμ i hi)
    _ = _ := by rw [← mul_sum, hmass]

/-- Truncation of the Taylor series for the divided difference of the exponential
at zero, used to bound the overlap gain also in boxes meeting the origin. -/
def expSlopeLower (n : ℕ) (t : ℚ) : ℚ :=
  ∑ j ∈ range n, t^j / ((j+1).factorial : ℚ)

theorem expSlopeLower_nonneg (n : ℕ) {t : ℚ} (ht : 0 ≤ t) :
    0 ≤ expSlopeLower n t :=
  sum_nonneg fun _ _ => div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)

theorem mul_expSlopeLower_le {x : ℝ} {t : ℚ} (ht : 0 ≤ t) (hx : (t : ℝ) ≤ x) (n : ℕ) :
    x * (expSlopeLower n t : ℝ) ≤ Real.exp x - 1 := by
  have ht' : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hx' : 0 ≤ x := ht'.trans hx
  have h := Real.sum_le_exp_of_nonneg hx' (n+1)
  rw [sum_range_succ'] at h
  have h0 : x^0 / ((0:ℕ).factorial : ℝ) = 1 := by norm_num
  rw [h0] at h
  have hSum : x * (expSlopeLower n t : ℝ) ≤ ∑ j ∈ range n, x^(j+1) / ((j+1).factorial : ℝ) := by
    unfold expSlopeLower
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_div_assoc, pow_succ']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht' hx j) hx') (Nat.cast_nonneg _)
  linarith only [hSum,h]

/-- The shifted two-record excess on fixing the early and late coincidence
lengths, the integral of the early baseline, and the two weighted losses. -/
noncomputable def excess (e z periodIntegral lossEarly lossLate : ℝ) : ℝ :=
  r^2 * (1-window^2) * (Real.exp (e+z)-1) +
    r^2*Real.exp (e+z)*e*(2*window-e) -
    2*e*periodIntegral-lossEarly-lossLate

/-- On a box, the two margins follow from upper affine coefficients for
the negative excess. This isolates the sign choices in the box test. -/
theorem neg_excess_le {e z earlyIntegral earlyLoss lateLoss f φ earlyBound lateBound Z H : ℝ}
    (he : 0 ≤ e) (heT : e ≤ window)
    (hWindow : 0 ≤ window ∧ window ≤ 1)
    (hBase : φ*(e+z) ≤ r^2*(1-window^2)*(Real.exp (e+z)-1))
    (hHit : f ≤ r^2*Real.exp (e+z)) (hf : 0 ≤ f)
    (hRemainder : H ≤ 2*window-e)
    (hEarlyInt : earlyIntegral ≤ Z)
    (hEarly : earlyLoss ≤ earlyBound*e) (hLate : lateLoss ≤ lateBound*z) :
    -excess e z earlyIntegral earlyLoss lateLoss ≤
      (earlyBound+2*Z-f*H-φ)*e + (lateBound-φ)*z := by
  have hp : 0 ≤ 2*window-e := by linarith only [heT, hWindow.1]
  have hProd := (mul_le_mul_of_nonneg_left hRemainder hf).trans
    (mul_le_mul_of_nonneg_right hHit hp)
  have hProd' := mul_le_mul_of_nonneg_right hProd he
  have hEarlyInt' := mul_le_mul_of_nonneg_left hEarlyInt he
  unfold excess
  nlinarith only [hBase,hProd',hEarlyInt',hEarly,hLate]

/-- Pointwise estimate on the integrand for coincident dates. The tail bound
is paid only for complete future bins, which is sound for every current date. -/
theorem loss_bound {X Xhi X0 X0lo e elo q x xhi f fhi tail tailLo : ℝ}
    (hX : X ≤ Xhi) (hX₀ : X0lo ≤ X0)
    (he : elo ≤ e) (he0 : 0 ≤ elo) (hXNonneg : 0 ≤ X0)
    (hq : 0 ≤ q) (hx : x ≤ xhi)
    (hf : f ≤ fhi) (ht : tailLo ≤ tail)
    (early : Bool) :
    2*(X - (if early then e*X0 else 0)) - 2*tail - max (-2*q*x) (2*X0-f) ≤
      2*(Xhi - (if early then elo*X0lo else 0)) - 2*tailLo - max (-2*q*xhi) (2*X0lo-fhi) := by
  have hq' := mul_le_mul_of_nonneg_left hx hq
  have hm : max (-2*q*xhi) (2*X0lo-fhi) ≤ max (-2*q*x) (2*X0-f) :=
    max_le_max (by linarith only [hq']) (by linarith only [hX₀,hf])
  have hprod : elo * X0lo ≤ e * X0 := by
    simpa only [mul_comm] using mul_le_mul hX₀ he he0 hXNonneg
  cases early <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    linarith only [hX, ht, hm, hprod]


end SubadditiveProphet.Refined.TwoBaseline
