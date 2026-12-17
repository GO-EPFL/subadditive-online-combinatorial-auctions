import SubadditiveProphet.Refined.ComplementaryRebate

namespace SubadditiveProphet.Refined.TwoBaseline

theorem cappedRebate_mono {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    Monotone (cappedRebate b) := by
  intro x y hxy
  have h : 0 ≤ b*(2-b) := mul_nonneg hb (by linarith only [hb'])
  unfold cappedRebate
  exact min_le_min (mul_le_mul_of_nonneg_left hxy h)
    (min_le_min (by linarith only [mul_le_mul_of_nonneg_left hxy hb]) le_rfl)

theorem cappedRebate_lipschitz {b x y : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hxy : x ≤ y) :
    cappedRebate b y ≤ cappedRebate b x + b*(2-b)*(y-x) := by
  have h0 : 0 ≤ b*(2-b) := mul_nonneg hb (by linarith only [hb'])
  have h1 : b ≤ b*(2-b) := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb')]
  unfold cappedRebate
  rw [← min_add_add_right, ← min_add_add_right]
  refine le_min ?_ (le_min ?_ ?_)
  · have h := min_le_left (b*(2-b)*y) (min (b^2*(1-b)+b*y) (b^2*(3-2*b)))
    linarith only [h]
  · have h := (min_le_right (b*(2-b)*y) _).trans
      (min_le_left (b^2*(1-b)+b*y) (b^2*(3-2*b)))
    have h' := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hxy)
    linarith only [h,h']
  · have h := (min_le_right (b*(2-b)*y) _).trans
      (min_le_right (b^2*(1-b)+b*y) (b^2*(3-2*b)))
    have h' := mul_nonneg h0 (sub_nonneg.mpr hxy)
    linarith only [h,h']

theorem cappedRebate_at_small {b v : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hv : v ≤ b) :
    cappedRebate b v = b*(2-b)*v := by
  apply min_eq_left
  apply le_min
  · nlinarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sub_nonneg.mpr hv)]
  · have h : 0 ≤ b*(2-b) := mul_nonneg hb (by linarith only [hb'])
    nlinarith only [mul_nonneg h (sub_nonneg.mpr hv), mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb')]

/-- The full per-date baseline at a small starting piece, even if the enlargement
reaches the plateau. The computational rate must be affordable throughout the
box, independently of the coincidence length realized at this date. -/
theorem cappedRebate_with_prefix_gain {b R u a l x q v : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hR : 0 ≤ R) (ha : 0 ≤ a) (hu : u ≤ b)
    (hl : 0 ≤ l ∧ l ≤ x) (hq : 0 ≤ q ∧ q ≤ R*b*a)
    (hroom : q*x ≤ R*b^2*(1-b)) (hv : u+a*l ≤ v) :
    R*b*(2-b)*u + q*l ≤ R*cappedRebate b v := by
  have hgain := mul_le_mul_of_nonneg_right hq.2 hl.1
  have hSlope : b ≤ b*(2-b) := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb')]
  have hSlope' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hSlope (mul_nonneg ha hl.1)) hR
  have hprefix := (mul_le_mul_of_nonneg_left ((cappedRebate_mono hb hb') hv) hR)
  have h0 : R*b*(2-b)*u+q*l ≤ R*cappedRebate b (u+a*l) := by
    unfold cappedRebate
    rw [mul_min_of_nonneg _ _ hR, mul_min_of_nonneg _ _ hR]
    refine le_min ?_ (le_min ?_ ?_)
    · nlinarith only [hgain,hSlope']
    · have h := mul_nonneg (mul_nonneg (mul_nonneg hR hb) (sub_nonneg.mpr hb'))
        (sub_nonneg.mpr hu)
      nlinarith only [hgain,h]
    · have h := mul_le_mul_of_nonneg_left hl.2 hq.1
      have hbu := mul_le_mul_of_nonneg_left hu (show 0 ≤ R*b*(2-b) from mul_nonneg (mul_nonneg hR hb) (by linarith only [hb']))
      nlinarith only [h,hroom,hbu]
  exact h0.trans hprefix

/-- If shared early dates take away eligible sole hits, the loss in the
enlargement is charged at the maximum slope of the rebate. -/
theorem cappedRebate_with_prefix_gain_and_erasure {b R a l x q v e : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hl : 0 ≤ l ∧ l ≤ x) (hq : 0 ≤ q ∧ q ≤ R*b*a)
    (hroom : q*x ≤ R*b^2*(1-b)) (hv : b+a*l-a*e ≤ v) :
    R*b^2*(2-b) + q*l - e*(R*b*(2-b)*a) ≤ R*cappedRebate b v := by
  have hErase : v ≤ v+a*e := le_add_of_nonneg_right (mul_nonneg ha he)
  have hPlus : b+a*l ≤ v+a*e := by linarith only [hv]
  have h1 := cappedRebate_with_prefix_gain hb hb' hR ha (u := b) le_rfl hl hq hroom hPlus
  have h2 := mul_le_mul_of_nonneg_left (cappedRebate_lipschitz hb hb' hErase) hR
  nlinarith only [h1,h2]

end SubadditiveProphet.Refined.TwoBaseline
