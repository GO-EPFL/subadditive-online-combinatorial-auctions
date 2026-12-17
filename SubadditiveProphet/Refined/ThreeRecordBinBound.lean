import Mathlib.Tactic

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset
open scoped BigOperators

/-- The sum of the coefficients over a partial union of equal-width bins is
bounded by a threshold and the total excess above it. The threshold may be
selected by an external search and checked without trusting that search. -/
theorem partial_grid_sum_le_threshold {ι : Type} (J : Finset ι) (f mass : ι → ℝ)
    {width t : ℝ} (hmass : ∀ j ∈ J, 0 ≤ mass j ∧ mass j ≤ width) :
    (∑ j ∈ J, mass j*f j) ≤ t*(∑ j ∈ J, mass j) +
      width*(∑ j ∈ J, max (f j-t) 0) := by
  have h (j) (hj : j ∈ J) :
      mass j * f j ≤ t*mass j + width*max (f j-t) 0 := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (f j-t) 0) (hmass j hj).1
    have h₂ := mul_le_mul_of_nonneg_right (hmass j hj).2 (le_max_right (f j-t) 0)
    nlinarith only [h₁,h₂]
  simpa only [sum_add_distrib,←mul_sum] using sum_le_sum h

/-- Use the lower endpoint of an overlap length when bounding the largest
average on a date set. A zero lower endpoint is handled by any per-bin
upper bound, without dividing by the overlap length. -/
theorem partial_grid_sum_le_length_mul {ι : Type} (J : Finset ι) (f mass : ι → ℝ)
    {width least t : ℝ} (hwidth : 0 ≤ width) (hleast : 0 < least)
    (hmass : ∀ j ∈ J, 0 ≤ mass j ∧ mass j ≤ width) (hsize : least ≤ ∑ j ∈ J, mass j) :
    (∑ j ∈ J, mass j*f j) ≤ (∑ j ∈ J, mass j) *
      (t+width/least*(∑ j ∈ J, max (f j-t) 0)) := by
  have h := partial_grid_sum_le_threshold J f mass hmass (t := t)
  have hd : 1 ≤ (∑ j ∈ J, mass j)/least := (one_le_div hleast).mpr hsize
  have hs : 0 ≤ width*(∑ j ∈ J, max (f j-t) 0) :=
    mul_nonneg hwidth (sum_nonneg (fun _ _ => le_max_right ..))
  have hh := mul_le_mul_of_nonneg_right hd hs
  calc
    _ ≤ t*(∑ j ∈ J, mass j)+(∑ j ∈ J, mass j)/least*
        (width*∑ j ∈ J, max (f j-t) 0) :=
      h.trans (add_le_add le_rfl (by simpa only [one_mul] using hh))
    _ = _ := by ring

/-- The alternative common-date estimate applies the same threshold bound
to a difference over the common dates and a coefficient over the union. -/
theorem disjoint_bin_coupling {ι : Type} (J : Finset ι) (f g a b : ι → ℝ) :
    (∑ j ∈ J, a j*f j) + (∑ j ∈ J, b j*g j) =
      (∑ j ∈ J, a j*(f j-g j)) + (∑ j ∈ J, (a j+b j)*g j) := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

end SubadditiveProphet.Refined.ThreeRecords
