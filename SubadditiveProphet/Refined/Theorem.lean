import SubadditiveProphet.Refined.CertifiedMiddle
import SubadditiveProphet.Refined.ThreeCertificate.Certificate
import SubadditiveProphet.Refined.ThreeCheckedRectangle
import SubadditiveProphet.Refined.TwoSmallOverlap

namespace SubadditiveProphet.Refined

/-- Theorem 1. The refined finite independent markets have limiting
online-to-prophet welfare ratio strictly below the stated cutoff. -/
theorem competitive_upper_bound : HasStrictCompetitiveUpperBound 0.443766804040883 :=
  upper_bound_of_aligned_cover_cases
    (TwoBaseline.aligned_two_cover.union
      (ThreeRecords.aligned_three_cover_of_checked_rectangles
        ThreeScalarReplay.refinedThreeTree ThreeScalarReplay.refinedThreeTree_supported
        ThreeScalarReplay.refinedThreeTree_valid ThreeRecords.uniform_checked_rectangle_cover))
    aligned_middle_cover

theorem competitive_upper_bound_gap : HasStrictCompetitiveUpperBound ((4:ℝ)/9-1/1500) := by
  obtain ⟨markets,hPos,hBound⟩ := competitive_upper_bound
  exact ⟨markets,hPos,hBound.trans cutoff_lt_four_ninths_sub_gap⟩

end SubadditiveProphet.Refined
