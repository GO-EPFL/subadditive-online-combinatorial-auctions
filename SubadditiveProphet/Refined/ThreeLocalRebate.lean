import SubadditiveProphet.Refined.ComplementaryRebate

namespace SubadditiveProphet.Refined.ThreeRecords

/-- The minimum of the two rebate slopes up to the plateau is the
breakpoint mass. -/
theorem rebate_gain_before_plateau {b v w : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hvw : v ≤ w) (hw : w ≤ b*(2-b)) :
    cappedRebate b v+b*(w-v) ≤ cappedRebate b w := by
  have hs := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sub_nonneg.mpr hvw)
  have hh := mul_le_mul_of_nonneg_left hw hb
  change _ ≤ min _ (min _ _)
  refine le_min ?_ (le_min ?_ ?_)
  · nlinarith only [cappedRebate_le_tangent b v,hs]
  · linarith only [cappedRebate_le_middle b v]
  · nlinarith only [cappedRebate_le_middle b v,hh]

/-- If a lower estimate for the selected mass crosses the plateau, the
credit can still be gained up to any point on or below the plateau. -/
theorem rebate_credit_from_designated_mass {b v w m : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hvw : v ≤ w) (hw : w ≤ b*(2-b)) (hm : w ≤ m) :
    cappedRebate b v+b*(w-v) ≤ cappedRebate b m := by
  refine (rebate_gain_before_plateau hb hb' hvw hw).trans ?_
  have h := mul_le_mul_of_nonneg_left hm (mul_nonneg hb (show 0 ≤ 2-b by linarith))
  have h' := add_le_add_right (mul_le_mul_of_nonneg_left hm hb) (b^2*(1-b))
  exact min_le_min h (min_le_min h' le_rfl)

/-- The overlap terms credited on an unshared date leave the stated room
for the extra test, using the minimum pair overlap and the limiting miss
probability. -/
theorem starting_mass_bound {x y xs ys yi σ v R : ℝ} (hR : 0 ≤ R) (hx : x ≤ σ)
    (hv : 0 ≤ v) (hv' : v ≤ 1-R) (hxs : xs ≤ x) (hx₀ : 0 ≤ x)
    (hy : ys-yi ≤ y) (hy₀ : 0 ≤ y) :
    2-R*Real.exp σ+(1+v)*xs+v*(ys-yi) ≤ 2-R+(1-R)*(2*x+y) := by
  have hRexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp σ) hR
  have hRx := mul_le_mul_of_nonneg_left (show 1+x ≤ 1+σ by linarith only [hx]) hR
  have hs := mul_le_mul_of_nonneg_left hxs (show 0 ≤ 1+v by positivity)
  have hs' := mul_le_mul_of_nonneg_right (show 1+v ≤ 2-R by linarith only [hv']) hx₀
  have hp := mul_le_mul_of_nonneg_left hy hv
  have hp' := mul_le_mul_of_nonneg_right hv' hy₀
  nlinarith only [hRexp,hRx,hs,hs',hp,hp']

end SubadditiveProphet.Refined.ThreeRecords
