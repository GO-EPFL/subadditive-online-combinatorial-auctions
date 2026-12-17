import SubadditiveProphet.Refined.ThreeRecordVariance

namespace SubadditiveProphet.Refined.ThreeRecords

private theorem max_deviation_sq_le (a b c : ℝ) :
    let m := (a+b+c)/3
    (max a (max b c)-m)^2 ≤
      (2/3)*((a-m)^2+(b-m)^2+(c-m)^2) := by
  let m := (a+b+c)/3
  have hs₁ : (a-m)+(b-m)+(c-m)=0 := by unfold m; ring
  have hs₂ : (b-m)+(a-m)+(c-m)=0 := by unfold m; ring
  have hs₃ : (c-m)+(a-m)+(b-m)=0 := by unfold m; ring
  change (max a (max b c)-m)^2 ≤ (2/3)*((a-m)^2+(b-m)^2+(c-m)^2)
  rcases le_total (max b c) a with hA | hA
  · rw [max_eq_left hA]
    exact deviation_sq_le hs₁
  · rw [max_eq_right hA]
    rcases le_total c b with hB | hB
    · rw [max_eq_left hB]
      have hh := deviation_sq_le hs₂
      nlinarith only [hh]
    · rw [max_eq_right hB]
      have hh := deviation_sq_le hs₃
      nlinarith only [hh]

/-- The global inclusion–exclusion loss, pair-only discounts, and variance
penalty leave the rectangle's nonnegative variance saving. Here the three
nonnegative date integrals correspond to the three singleton choices. -/
theorem exponential_and_pair_saving {x a b c D₁ D₂ D₃ dStar Dcommon pmax dmax : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃)
    (hCommon : 0 ≤ Dcommon) (hP : 0 ≤ pmax) (hResidual : 0 < dStar-pmax)
    (hCap : D₁+D₂+D₃ ≤ dmax*(a+b+c)) :
    let y := a+b+c
    let V := (a-y/3)^2+(b-y/3)^2+(c-y/3)^2
    let ζ := max 0 ((2-dmax/(dStar-pmax))/3)
    (-(dStar+Dcommon)*((Real.exp (x+a)-1)+(Real.exp (x+b)-1)+(Real.exp (x+c)-1)) +
      pmax*V/2-Real.exp x*((y-a)*D₁+(y-b)*D₂+(y-c)*D₃) ≤
      -(dStar+Dcommon)*(3*(Real.exp (x+y/3)-1)) -
        Real.exp x*ζ*y*(D₁+D₂+D₃)) := by
  let y := a+b+c
  let V := (a-y/3)^2+(b-y/3)^2+(c-y/3)^2
  let ζ := max 0 ((2-dmax/(dStar-pmax))/3)
  let l := max a (max b c)
  let D := D₁+D₂+D₃
  let pairIntegral := (y-a)*D₁+(y-b)*D₂+(y-c)*D₃
  have hl : l ≤ y := max_le (by dsimp [y]; linarith only [hb,hc])
    (max_le (by dsimp [y]; linarith only [ha,hc]) (by dsimp [y]; linarith only [ha,hb]))
  have hVa := max_deviation_sq_le a b c
  change (l-y/3)^2 ≤ (2/3)*V at hVa
  have hD : 0 ≤ D := add_nonneg (add_nonneg hD₁ hD₂) hD₃
  have hV : 0 ≤ V := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hSave := variance_absorbs_pair_imbalance hResidual hD hV
    (show l-y/3≤2*y/3 by linarith only [hl]) (by nlinarith only [hVa]) hCap
  have hPair : (y-l)*D ≤ pairIntegral := by
    have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left (le_max_left a (max b c)) y) hD₁
    have h₂ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((le_max_left b c).trans (le_max_right a (max b c))) y) hD₂
    have h₃ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((le_max_right b c).trans (le_max_right a (max b c))) y) hD₃
    unfold D pairIntegral l at *
    nlinarith only [h₁,h₂,h₃]
  have hExp := exponential_pair_variance (x := x) ha hb hc
  change 3*(Real.exp (x+y/3)-1)+Real.exp x*V/2 ≤ _ at hExp
  have hW : 0 ≤ dStar+Dcommon := by linarith only [hResidual,hCommon,hP]
  have hScaled := mul_le_mul_of_nonneg_left hExp hW
  have hExpand := mul_le_mul_of_nonneg_left hSave (Real.exp_pos x).le
  have hPair' := mul_le_mul_of_nonneg_left hPair (Real.exp_pos x).le
  have hExtra := mul_nonneg hCommon (mul_nonneg (Real.exp_pos x).le hV)
  have hPrefix := mul_nonneg (mul_nonneg hP hV)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))
  change -(dStar+Dcommon)*_+pmax*V/2-Real.exp x*pairIntegral ≤ _-Real.exp x*ζ*y*D
  have hArg : 2*y/3-(l-y/3)=y-l := by ring
  rw [hArg] at hExpand
  nlinarith only [hScaled,hExpand,hPair',hExtra,hPrefix]

end SubadditiveProphet.Refined.ThreeRecords
