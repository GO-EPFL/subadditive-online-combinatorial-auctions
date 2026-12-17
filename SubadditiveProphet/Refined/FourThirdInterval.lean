import SubadditiveProphet.Refined.FourThirdRate
import SubadditiveProphet.Budgets.DyadicExponential

namespace SubadditiveProphet.Refined
open Budgets.Interval Box

/-- Minimum and exponential with outward bounds on both endpoints. -/
def refinedMinimum (A B : Box) : Box := ((A.neg).maximum (B.neg)).neg

theorem refinedMinimum_contains {A B : Box} {a b : ℝ} (ha : A.Contains a) (hb : B.Contains b) :
    (refinedMinimum A B).Contains (min a b) := by
  have h := (ha.neg.maximum hb.neg).neg
  rcases le_total a b with hab | hba
  · simpa only [refinedMinimum, min_eq_left hab, max_eq_left (neg_le_neg hab), neg_neg] using h
  · simpa only [refinedMinimum, min_eq_right hba, max_eq_right (neg_le_neg hba), neg_neg] using h

def refinedExponential (A : Box) : Box := ⟨(dyadicExpPoint A.lo).lo,(dyadicExpPoint A.hi).hi⟩

theorem refinedExponential_contains {A : Box} {a : ℝ} (h : A.Contains a) :
    (refinedExponential A).Contains (Real.exp a) :=
  ⟨(dyadicExpPoint_contains A.lo).1.trans (Real.exp_le_exp.mpr h.1),
    (Real.exp_le_exp.mpr h.2).trans (dyadicExpPoint_contains A.hi).2⟩

private def rInterval : Box := dyadicExpPoint (-1)
private theorem rInterval_contains : rInterval.Contains r := by
  simpa [rInterval,r] using dyadicExpPoint_contains (-1)

private def earlyExpInterval : Box := dyadicExpPoint (-(5/16))
private theorem earlyExpInterval_contains : earlyExpInterval.Contains earlySurvival := by
  simpa [earlyExpInterval,earlySurvival,window] using dyadicExpPoint_contains (-(5/16))

private def thirdMassInterval (z : ℚ) : Box :=
  (((pt 1).sub (dyadicExpPoint (2*z-1))).maximum (pt 0)).pow 2

private theorem thirdMassInterval_contains (z : ℚ) :
    (thirdMassInterval z).Contains (thirdMass z) := by
  have h := (((contains_pt 1).sub (dyadicExpPoint_contains (2*z-1))).maximum (contains_pt 0)).pow 2
  unfold thirdMassInterval thirdMass
  simpa [max_comm] using h

private def roomAdjustmentInterval (z : ℚ) : Box :=
  if z ≤ 56/100 then
    (rInterval.mul ((dyadicExpPoint z).sub (pt 1))).sub ((pt (13/20)).mul (pt z))
  else pt (-89/1000)

private theorem roomAdjustmentInterval_contains (z : ℚ) :
    (roomAdjustmentInterval z).Contains (roomAdjustment z) := by
  unfold roomAdjustmentInterval roomAdjustment
  by_cases hz : z ≤ 56/100
  · have hz' : (z:ℝ) ≤ 56/100 := by simpa using (Rat.cast_le (K := ℝ)).mpr hz
    rw [if_pos hz,if_pos hz']
    simpa [unanimousSlope] using
      (rInterval_contains.mul ((dyadicExpPoint_contains z).sub (contains_pt 1))).sub
        ((contains_pt (13/20)).mul (contains_pt z))
  · have hz' : ¬ (z:ℝ) ≤ 56/100 := fun h => hz ((Rat.cast_le (K := ℝ)).mp (by simpa using h))
    rw [if_neg hz,if_neg hz']
    simpa using contains_pt (-89/1000)

def thirdRateInterval (z : ℚ) (i : Fin 16) : Box :=
  if i.val < 5 then earlyExpInterval.mul (refinedMinimum (thirdMassInterval z) (pt (33/100)))
  else
    let a : ℚ := i.val/16
    let b : ℚ := (i.val+1:ℚ)/16
    let room := ((rInterval.mul ((pt 1).sub (dyadicExpPoint (-a)))).add
      (roomAdjustmentInterval z)).maximum (pt (29/1000))
    (dyadicExpPoint (-b)).mul (refinedMinimum (thirdMassInterval z) room)

theorem thirdRateInterval_contains (z : ℚ) (i : Fin 16) :
    (thirdRateInterval z i).Contains (thirdRate z i) := by
  unfold thirdRateInterval thirdRate
  by_cases hi : i.val < 5
  · rw [if_pos hi,if_pos hi]
    simpa using earlyExpInterval_contains.mul
      (refinedMinimum_contains (thirdMassInterval_contains z) (contains_pt (33/100)))
  · rw [if_neg hi,if_neg hi]
    let a : ℚ := i.val/16
    let b : ℚ := (i.val+1:ℚ)/16
    have h := (dyadicExpPoint_contains (-b)).mul (refinedMinimum_contains (thirdMassInterval_contains z)
      (((rInterval_contains.mul ((contains_pt 1).sub (dyadicExpPoint_contains (-a)))).add
        (roomAdjustmentInterval_contains z)).maximum (contains_pt (29/1000))))
    simpa [a,b,max_comm] using h

end SubadditiveProphet.Refined
