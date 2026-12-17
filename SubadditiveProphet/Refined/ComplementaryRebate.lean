import SubadditiveProphet.Refined.Constants

namespace SubadditiveProphet.Refined

noncomputable section

/-- The two-breakpoint rebate in units of the survival factor. -/
def cappedRebate (b v : ℝ) : ℝ :=
  min (b*(2-b)*v) (min (b^2*(1-b)+b*v) (b^2*(3-2*b)))

theorem cappedRebate_le_tangent (b v : ℝ) :
    cappedRebate b v ≤ b*(2-b)*v :=
  min_le_left ..

theorem cappedRebate_le_middle (b v : ℝ) :
    cappedRebate b v ≤ b^2*(1-b)+b*v :=
  (min_le_right ..).trans (min_le_left ..)

theorem cappedRebate_le_plateau (b v : ℝ) :
    cappedRebate b v ≤ b^2*(3-2*b) :=
  (min_le_right ..).trans (min_le_right ..)

/-- Lower bound on the scalar part of the complementary-cover saving.
The designated piece can move to either side of the first breakpoint. -/
theorem complementary_rebate_slack {b e w : ℝ} (he : 0 ≤ e) :
    (b*(2-b)-e) * max (b-w) 0 ≤ b^2*(3-2*b) - cappedRebate b e - cappedRebate b w + e*w := by
  by_cases hw : w ≤ b
  · rw [max_eq_left (sub_nonneg.mpr hw)]
    nlinarith only [cappedRebate_le_middle b e, cappedRebate_le_tangent b w]
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hw)), mul_zero]
  by_cases he' : b ≤ e
  · have h := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr (le_of_not_ge hw))
    nlinarith only [h, cappedRebate_le_middle b e, cappedRebate_le_middle b w]
  by_cases hh : w ≤ b*(2-b)
  · have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge he')) (sub_nonneg.mpr hh)
    nlinarith only [h, cappedRebate_le_tangent b e, cappedRebate_le_middle b w]
  · have h := mul_nonneg he (sub_nonneg.mpr (le_of_not_ge hh))
    nlinarith only [h, cappedRebate_le_tangent b e, cappedRebate_le_plateau b w]

/-- The proportional reduction pays for the local slack and the complementary
union simultaneously. Here the complementary slack is the sum of the old
values on a grant and its complement minus the full-part value. -/
theorem complementary_rebate_factor {R κ oldSaving slack share : ℝ}
    (hR : 0 < R) (hOld : 0 ≤ oldSaving) (hSlack : 0 ≤ slack)
    (hShare : κ - oldSaving/R ≤ share) (hCap : slack ≤ R*(1-κ)) :
    κ*(oldSaving+slack) ≤ oldSaving+share*slack := by
  have h₁ := mul_le_mul_of_nonneg_right hShare hSlack
  have h₂ := mul_le_mul_of_nonneg_left hCap (div_nonneg hOld hR.le)
  have h₃ : oldSaving/R*R = oldSaving := div_mul_cancel₀ _ hR.ne'
  have h₄ : oldSaving/R*(R*(1-κ)) = oldSaving*(1-κ) := by
    rw [← mul_assoc, h₃]
  rw [h₄] at h₂
  nlinarith only [h₁,h₂]

/-- The local overlap and missing-sale terms paid for by the proportional
discount. All masses in this estimate are relative to the current slice. -/
theorem complementary_grant_saving
    {R b e w sold missing pOverlap complementGranted outsideGrant oldValue otherValue D
      fullError envelopeError : ℝ}
    (hR : 0 < R) (hR' : R ≤ 1) (he : 0 ≤ e)
    (hv : 0 ≤ oldValue) (hv' : 0 ≤ otherValue) (hSold : oldValue ≤ sold)
    (hCap : oldValue + otherValue ≤ 1)
    (hSum : 1-D ≤ oldValue + otherValue)
    (hD : R*(b^2*(3-2*b)) ≤ D+fullError)
    (hMass : e-missing ≤ sold)
    (hCover : 1-sold-otherValue ≤ R*cappedRebate b w-R*complementGranted+envelopeError)
    (hIntersection : pOverlap+outsideGrant ≤ missing+complementGranted)
    (hBasic : 0 ≤ sold-oldValue+R*missing-R*cappedRebate b e)
    (hκ : 0 ≤ e-cappedRebate b e)
    (hRoom : D ≤ R*(1-(e-cappedRebate b e))) :
    R*(e-cappedRebate b e)*(pOverlap-e*w+outsideGrant+(b*(2-b)-e)*max (b-w) 0) ≤
      sold-oldValue+R*missing-R*cappedRebate b e +
        (oldValue/(oldValue+otherValue))*(oldValue+otherValue-(1-D)) +
        (e-cappedRebate b e)*(fullError+envelopeError) := by
  let κ := e-cappedRebate b e
  let g₀ := sold-oldValue+R*missing-R*cappedRebate b e
  let slack := oldValue+otherValue-(1-D)
  let share := oldValue/(oldValue+otherValue)
  have hShare : κ-g₀/R ≤ share := by
    have h₀ : κ-g₀/R ≤ oldValue := by
      have hz : sold-oldValue ≤ (sold-oldValue)/R :=
        (le_div_iff₀ hR).mpr (mul_le_of_le_one_right (sub_nonneg.mpr hSold) hR')
      have hg₀ : g₀/R = (sold-oldValue)/R+missing-cappedRebate b e := by
        unfold g₀
        field_simp [hR.ne']
      rw [hg₀]
      unfold κ
      linarith only [hMass,hz]
    apply h₀.trans
    by_cases hz : oldValue+otherValue = 0
    · have hv₀ : oldValue = 0 := by linarith only [hv,hv',hz]
      simp [share,hv₀]
    · apply (le_div_iff₀ (lt_of_le_of_ne (add_nonneg hv hv') (Ne.symm hz))).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hCap hv
  have hS : 0 ≤ slack := sub_nonneg.mpr hSum
  have hSD : slack ≤ R*(1-κ) := by
    change oldValue+otherValue-(1-D) ≤ R*(1-κ)
    linarith only [hCap,hRoom]
  have hFactor := complementary_rebate_factor hR hBasic hS hShare hSD
  have hEnvelope := complementary_rebate_slack (b := b) (w := w) he
  have hWeighted := mul_le_mul_of_nonneg_left hEnvelope hR.le
  have hg : R*(pOverlap-e*w+outsideGrant+(b*(2-b)-e)*max (b-w) 0) ≤
      g₀+slack+(fullError+envelopeError) := by
    have hJoint := mul_le_mul_of_nonneg_left hIntersection hR.le
    dsimp [g₀,slack]
    nlinarith only [hWeighted,hJoint,hCover,hD]
  calc
    _ = κ*(R*(pOverlap-e*w+outsideGrant+(b*(2-b)-e)*max (b-w) 0)) := by unfold κ; ring
    _ ≤ κ*(g₀+slack+(fullError+envelopeError)) := mul_le_mul_of_nonneg_left hg hκ
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left hFactor _

end

end SubadditiveProphet.Refined
