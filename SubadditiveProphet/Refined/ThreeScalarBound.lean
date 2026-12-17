import SubadditiveProphet.Refined.ThreeRecordBinBound
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace SubadditiveProphet.Refined.ThreeRecords

/-- The exponential lies below its chord from zero. -/
theorem exp_sub_one_le_chord {z upper : ℝ} (hupper : 0 < upper)
    (hz : 0 ≤ z) (hle : z ≤ upper) :
    Real.exp z - 1 ≤ ((Real.exp upper-1)/upper)*z := by
  let t := z/upper
  have ht₀ : 0 ≤ t := div_nonneg hz hupper.le
  have ht₁ : t ≤ 1 := (div_le_one hupper).2 hle
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ upper)
    (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)
  have ht : (1-t)*0+t*upper=z := by
    rw [mul_zero,zero_add]
    exact div_mul_cancel₀ _ hupper.ne'
  simp only [smul_eq_mul,ht,Real.exp_zero,mul_one] at h
  dsimp [t] at *
  linarith only [h,show (Real.exp upper-1)/upper*z =
    z/upper*Real.exp upper-z/upper by ring]

theorem exp_sub_one_ge_chord {lower z : ℝ} (hlower : 0 < lower) (hle : lower ≤ z) :
    ((Real.exp lower-1)/lower)*z ≤ Real.exp z - 1 := by
  have hz := hlower.trans_le hle
  have h := mul_le_mul_of_nonneg_right (exp_sub_one_le_chord hz hlower.le hle) hz.le
  have hr : (Real.exp z-1)/z*lower*z=(Real.exp z-1)*lower := by
    field_simp [hz.ne']
  rw [hr] at h
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hlower).2 h

/-- Endpoint selection for an overlap term. This works for signed
coefficients, including a negative common-date slope. -/
theorem mul_le_scaled_endpoint {x lo hi coefficient : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    coefficient*x ≤ coefficient*(if 0 ≤ coefficient then hi else lo) := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hhi h
  · exact mul_le_mul_of_nonpos_left hlo (le_of_not_ge h)

/-- The analytic loss bound before replacing the time integrals by bin
bounds. Here `commonSlope` bounds the possible loss of the rebate credited
on unanimously shared dates. -/
noncomputable def overlapLoss (x y missCoefficient r3 commonIntegral pairIntegral commonSlope pmax : ℝ) : ℝ :=
  -missCoefficient*(3*(Real.exp (x+y/3)-1))+r3*(Real.exp (2*x+y)-1) +
    commonIntegral+pairIntegral+(x^2/2)*commonSlope+pmax*(x*y+y^2/6)

/-- Aggregate scalar soundness for the separate-average check. The premises
are rectangle-valid inequalities for the exponential contributions, a bound
on the common slope, and the two date-bin estimates. -/
theorem overlap_loss_le_coefficients {x y d r3 IE IP w p K M wX yHi E P : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hyHi : y ≤ yHi)
    (hExpHi : r3*(Real.exp (2*x+y)-1) ≤ K*(2*x+y))
    (hExpLo : M*(3*x+y) ≤ d*(3*(Real.exp (x+y/3)-1)))
    (hw : w*x ≤ 2*wX) (hE : IE ≤ x*E) (hP : IP ≤ y*P) :
    overlapLoss x y d r3 IE IP w p ≤
      x*(2*K-3*M+wX+p*yHi+E)+y*(K-M+p*yHi/6+P) := by
  have hCommon := mul_le_mul_of_nonneg_right hw hx
  have hPair := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyHi hp) hy
  have hCross := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyHi hp) hx
  unfold overlapLoss
  nlinarith only [hExpHi,hExpLo,hCommon,hPair,hCross,hE,hP]

/-- The alternative rectangle uses the sum over all coinciding dates and a
difference over the unanimous dates. -/
theorem overlap_loss_le_joint_coefficients {x y d r3 IE IP w p K M wX yHi E P : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hyHi : y ≤ yHi)
    (hExpHi : r3*(Real.exp (2*x+y)-1) ≤ K*(2*x+y))
    (hExpLo : M*(3*x+y) ≤ d*(3*(Real.exp (x+y/3)-1)))
    (hw : w*x ≤ 2*wX) (hJ : IE+IP ≤ x*E+(x+y)*P) :
    overlapLoss x y d r3 IE IP w p ≤
      x*(2*K-3*M+wX+p*yHi+E+P)+y*(K-M+p*yHi/6+P) := by
  have h := overlap_loss_le_coefficients (IE := x*(E+P)) (IP := y*P)
    hx hy hp hyHi hExpHi hExpLo hw le_rfl le_rfl
  have hle : overlapLoss x y d r3 IE IP w p ≤ overlapLoss x y d r3 (x*(E+P)) (y*P) w p := by
    unfold overlapLoss
    nlinarith only [hJ]
  refine (hle.trans h).trans_eq ?_
  ring

end SubadditiveProphet.Refined.ThreeRecords
