import SubadditiveProphet.Budgets.Interval

namespace SubadditiveProphet.Refined

open Budgets.Interval Box

noncomputable section

def window : ℝ := 5 / 16
def earlyFactor : ℝ := 1 + window
def earlySurvival : ℝ := Real.exp (-window)
def threeRecordSlack : ℝ := 725 / 1000000
def complementaryCredit : ℝ := 31 / 100000

/-- Integral of the local rebate at the first breakpoint over one part of
the schedule, in survival coordinates. -/
def firstBreakpointIntegral (a p q : ℝ) : ℝ :=
  a^2 * r^3 * (2 * (p - q) - a * r * (p^2 - q^2) / 2)

def firstRebateIntegral : ℝ :=
  firstBreakpointIntegral earlyFactor 1 earlySurvival +
    firstBreakpointIntegral 1 earlySurvival r

def twoRivalIntegral : ℝ :=
  firstRebateIntegral + r^3 * (earlyFactor * (1 + c - earlyFactor) * (1 - earlySurvival) +
    c * (earlySurvival - r))

def fullSliceLoss : ℝ :=
  2 * firstRebateIntegral - r^3 * (earlyFactor^2 * (1 - earlySurvival) + earlySurvival - r)

def twoRecordBudget : ℝ := c^2 + 2 * firstRebateIntegral - r^2 * window^2
def threeRecordBudget : ℝ := c^3 + 3 * twoRivalIntegral + threeRecordSlack
def baseOpening : ℝ := c + twoRecordBudget - threeRecordBudget
def baseCover : ℝ := 3 * twoRecordBudget - 2 * threeRecordBudget
def opening : ℝ := baseOpening + complementaryCredit
def benchmark : ℝ := 1 - fullSliceLoss + baseCover + 3 * complementaryCredit
def ratio : ℝ := opening / benchmark
def cutoff : ℝ := 0.443766804040883

theorem two_budget_identity : 2 * (baseOpening - c) + twoRecordBudget = baseCover := by
  unfold baseOpening baseCover
  ring

theorem three_budget_identity : 3 * (baseOpening - c) + threeRecordBudget = baseCover := by
  unfold baseOpening baseCover
  ring

def rBox : Box := ⟨0.36787944117144232159, 0.36787944117144232160⟩
def eBox : Box := ⟨0.73161562894664179115, 0.73161562894664179117⟩
private def windowBox : Box := pt (5 / 16)
private def factorBox : Box := (pt 1).add windowBox
def cBox : Box := (pt 1).sub rBox
private def creditBox : Box := pt (31 / 100000)

theorem r_enclosed : rBox.Contains r := by
  have h := contains_expPoint (-1) 27 (by decide) (by norm_num)
  rw [show (((-1 : ℚ)) : ℝ) = -1 by norm_num] at h
  exact h.weaken (by decide +kernel) (by decide +kernel)

theorem early_survival_enclosed : eBox.Contains earlySurvival := by
  have h := contains_expPoint (-(5 / 16)) 22 (by decide) (by norm_num)
  have h' : eBox.Contains (Real.exp (((-(5 / 16)) : ℚ) : ℝ)) :=
    h.weaken (by decide +kernel) (by decide +kernel)
  convert h' using 2
  norm_num [earlySurvival, window]

private theorem window_enclosed : windowBox.Contains window := by
  simpa [windowBox, window] using contains_pt (5 / 16)

private theorem factor_enclosed : factorBox.Contains earlyFactor := by
  simpa [factorBox, earlyFactor] using (contains_pt 1).add window_enclosed

theorem c_enclosed : cBox.Contains c := by
  simpa [cBox, c] using (contains_pt 1).sub r_enclosed

private theorem credit_enclosed : creditBox.Contains complementaryCredit := by
  simpa [creditBox, complementaryCredit] using contains_pt (31 / 100000)

private def integralBox (a p q : Box) : Box :=
  ((a.pow 2).mul (rBox.pow 3)).mul
    (((pt 2).mul (p.sub q)).sub (((a.mul rBox).mul ((p.pow 2).sub (q.pow 2))).mul (pt (1 / 2))))

private theorem integral_enclosed {A P Q : Box} {a p q : ℝ}
    (ha : A.Contains a) (hp : P.Contains p) (hq : Q.Contains q) :
    (integralBox A P Q).Contains (firstBreakpointIntegral a p q) := by
  have h := ((ha.pow 2).mul (r_enclosed.pow 3)).mul
    (((contains_pt 2).mul (hp.sub hq)).sub
      (((ha.mul r_enclosed).mul ((hp.pow 2).sub (hq.pow 2))).mul (contains_pt (1 / 2))))
  simpa [integralBox, firstBreakpointIntegral, div_eq_mul_inv] using h

private def firstBox : Box := (integralBox factorBox (pt 1) eBox).add (integralBox (pt 1) eBox rBox)
private def rivalBox : Box :=
  firstBox.add ((rBox.pow 3).mul
    (((factorBox.mul (((pt 1).add cBox).sub factorBox)).mul ((pt 1).sub eBox)).add
      (cBox.mul (eBox.sub rBox))))
private def lossBox : Box := ((pt 2).mul firstBox).sub
  ((rBox.pow 3).mul ((((factorBox.pow 2).mul ((pt 1).sub eBox)).add eBox).sub rBox))
private def twoBox : Box := ((cBox.pow 2).add ((pt 2).mul firstBox)).sub ((rBox.pow 2).mul (windowBox.pow 2))
private def threeBox : Box := ((cBox.pow 3).add ((pt 3).mul rivalBox)).add (pt (725 / 1000000))
def baseOpeningBox : Box := (cBox.add twoBox).sub threeBox
def baseCoverBox : Box := ((pt 3).mul twoBox).sub ((pt 2).mul threeBox)
private def openingBox : Box := baseOpeningBox.add creditBox
private def benchmarkBox : Box := (((pt 1).sub lossBox).add baseCoverBox).add ((pt 3).mul creditBox)

private theorem first_enclosed : firstBox.Contains firstRebateIntegral := by
  simpa [firstBox, firstRebateIntegral] using
    (integral_enclosed factor_enclosed (contains_pt 1) early_survival_enclosed).add
      (integral_enclosed (contains_pt 1) early_survival_enclosed r_enclosed)

private theorem rival_enclosed : rivalBox.Contains twoRivalIntegral := by
  have h := first_enclosed.add ((r_enclosed.pow 3).mul
    (((factor_enclosed.mul (((contains_pt 1).add c_enclosed).sub factor_enclosed)).mul
      ((contains_pt 1).sub early_survival_enclosed)).add (c_enclosed.mul (early_survival_enclosed.sub r_enclosed))))
  simpa [rivalBox, twoRivalIntegral] using h

private theorem loss_enclosed : lossBox.Contains fullSliceLoss := by
  have h := ((contains_pt 2).mul first_enclosed).sub ((r_enclosed.pow 3).mul
    ((((factor_enclosed.pow 2).mul ((contains_pt 1).sub early_survival_enclosed)).add
      early_survival_enclosed).sub r_enclosed))
  simpa [lossBox, fullSliceLoss] using h

private theorem two_enclosed : twoBox.Contains twoRecordBudget := by
  simpa [twoBox, twoRecordBudget] using ((c_enclosed.pow 2).add ((contains_pt 2).mul first_enclosed)).sub
    ((r_enclosed.pow 2).mul (window_enclosed.pow 2))

private theorem three_enclosed : threeBox.Contains threeRecordBudget := by
  simpa [threeBox, threeRecordBudget, threeRecordSlack] using
    ((c_enclosed.pow 3).add ((contains_pt 3).mul rival_enclosed)).add (contains_pt (725 / 1000000))

theorem base_opening_enclosed : baseOpeningBox.Contains baseOpening := by
  simpa [baseOpeningBox, baseOpening] using (c_enclosed.add two_enclosed).sub three_enclosed

theorem base_cover_enclosed : baseCoverBox.Contains baseCover := by
  simpa [baseCoverBox, baseCover] using ((contains_pt 3).mul two_enclosed).sub ((contains_pt 2).mul three_enclosed)

private theorem opening_enclosed : openingBox.Contains opening :=
  base_opening_enclosed.add credit_enclosed

private theorem benchmark_enclosed : benchmarkBox.Contains benchmark := by
  simpa [benchmarkBox, benchmark] using
    (((contains_pt 1).sub loss_enclosed).add base_cover_enclosed).add ((contains_pt 3).mul credit_enclosed)

theorem opening_pos : 0 < opening := opening_enclosed.pos (by decide +kernel)
theorem benchmark_pos : 0 < benchmark := benchmark_enclosed.pos (by decide +kernel)
theorem base_cover_pos : 0 < baseCover := base_cover_enclosed.pos (by decide +kernel)

theorem opening_gt_capacity : c < opening :=
  (opening_enclosed.sub c_enclosed).pos (by decide +kernel) |> sub_pos.mp

theorem opening_gt_single_cover : baseCover + 3 * complementaryCredit < opening := by
  have h := opening_enclosed.sub (base_cover_enclosed.add ((contains_pt 3).mul credit_enclosed))
  exact sub_pos.mp (h.pos (by decide +kernel))

set_option maxHeartbeats 2000000 in
theorem ratio_interval : 0.443766804040881 < ratio ∧ ratio < cutoff := by
  have h := opening_enclosed.div benchmark_enclosed (by decide +kernel)
  refine ⟨lt_of_lt_of_le ?_ h.1, lt_of_le_of_lt h.2 ?_⟩
  · rw [show (0.443766804040881 : ℝ) = ((443766804040881 / 10^15 : ℚ) : ℝ) by norm_num]
    exact Rat.cast_lt.mpr (by decide +kernel)
  · unfold cutoff
    rw [show (0.443766804040883 : ℝ) = ((443766804040883 / 10^15 : ℚ) : ℝ) by norm_num]
    exact Rat.cast_lt.mpr (by decide +kernel)

theorem cutoff_lt_four_ninths_sub_gap : cutoff < 4/9 - 1/1500 := by norm_num [cutoff]

def earlyMassIntegral : ℝ := earlyFactor * r * (1 - earlySurvival)
def lateMassIntegral : ℝ := r * (earlySurvival - r)
def maximumBreakpoint : ℝ := earlyFactor * r

private def earlyMassBox : Box := (factorBox.mul rBox).mul ((pt 1).sub eBox)
private def lateMassBox : Box := rBox.mul (eBox.sub rBox)
private def maximumBreakpointBox : Box := factorBox.mul rBox

private theorem earlyMass_enclosed : earlyMassBox.Contains earlyMassIntegral := by
  simpa [earlyMassBox, earlyMassIntegral] using
    (factor_enclosed.mul r_enclosed).mul ((contains_pt 1).sub early_survival_enclosed)

private theorem lateMass_enclosed : lateMassBox.Contains lateMassIntegral :=
  r_enclosed.mul (early_survival_enclosed.sub r_enclosed)

private theorem maximumBreakpoint_enclosed : maximumBreakpointBox.Contains maximumBreakpoint :=
  factor_enclosed.mul r_enclosed

/-- The linear overlap margin absorbs the removed sections in the
complementary two-record calculation. -/
theorem complementary_small_overlap_margin {x : ℝ} (hx : 0 ≤ x) :
    complementaryCredit < x/500 + (44/1000:ℝ)*r^2 *
      (lateMassIntegral^2 + 2*earlyMassIntegral*lateMassIntegral -
        2*maximumBreakpoint*(earlyMassIntegral+lateMassIntegral)*x) := by
  let a := (contains_pt (44/1000)).mul (r_enclosed.pow 2)
  have hlo := a.mul ((lateMass_enclosed.pow 2).add
    (((contains_pt 2).mul earlyMass_enclosed).mul lateMass_enclosed))
  have hcoef := a.mul (((contains_pt 2).mul maximumBreakpoint_enclosed).mul
    (earlyMass_enclosed.add lateMass_enclosed))
  have hp : complementaryCredit < (44/1000:ℝ)*r^2*
      (lateMassIntegral^2+2*earlyMassIntegral*lateMassIntegral) := by
    apply sub_pos.mp
    convert (hlo.sub credit_enclosed).pos (by decide +kernel) using 1
    simp only [Rat.cast_div, Rat.cast_ofNat]
  have hc : (44/1000:ℝ)*r^2* (2*maximumBreakpoint*(earlyMassIntegral+lateMassIntegral)) < 1/500 := by
    apply sub_pos.mp
    convert ((contains_pt (1/500)).sub hcoef).pos (by decide +kernel) using 1
    simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
  nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hc.le) hx]

/-- The integral of the basic one-rival rebate in survival coordinates. -/
def basicRebateIntegral (a p q : ℝ) : ℝ :=
  a * r^3 * (2*(p-q)-a*r*(p^2-q^2)/2)

/-- Base cost of a record after moving the unanimous stages to the beginning. -/
def largeRecordBase (u : ℝ) : ℝ :=
  baseOpening - c + (if u ≤ earlySurvival then basicRebateIntegral 1 u r
    else basicRebateIntegral earlyFactor u earlySurvival + basicRebateIntegral 1 earlySurvival r)

def basicIntegralBox (a p q : Box) : Box :=
  (a.mul (rBox.pow 3)).mul
    (((pt 2).mul (p.sub q)).sub (((a.mul rBox).mul ((p.pow 2).sub (q.pow 2))).mul (pt (1/2))))

theorem basic_integral_enclosed {A P Q : Box} {a p q : ℝ}
    (ha : A.Contains a) (hp : P.Contains p) (hq : Q.Contains q) :
    (basicIntegralBox A P Q).Contains (basicRebateIntegral a p q) := by
  simpa [basicIntegralBox, basicRebateIntegral, div_eq_mul_inv] using
    (ha.mul (r_enclosed.pow 3)).mul
      (((contains_pt 2).mul (hp.sub hq)).sub
        (((ha.mul r_enclosed).mul ((hp.pow 2).sub (hq.pow 2))).mul (contains_pt (1/2))))

theorem earlySurvival_range : r < earlySurvival ∧ earlySurvival < 1 := by
  refine ⟨sub_pos.mp ((early_survival_enclosed.sub r_enclosed).pos (by decide +kernel)), sub_pos.mp ?_⟩
  simpa only [Rat.cast_one] using ((contains_pt 1).sub early_survival_enclosed).pos (by decide +kernel)

theorem base_opening_gt_capacity : c < baseOpening :=
  (base_opening_enclosed.sub c_enclosed).pos (by decide +kernel) |> sub_pos.mp

private theorem largeRecordBase_at_one :
    largeRecordBase 1 = baseOpening-c + basicRebateIntegral earlyFactor 1 earlySurvival +
      basicRebateIntegral 1 earlySurvival r := by
  unfold largeRecordBase
  rw [if_neg (not_le.mpr earlySurvival_range.2)]
  ring

private theorem largeRecordBase_at_break :
    largeRecordBase earlySurvival = baseOpening-c + basicRebateIntegral 1 earlySurvival r := by
  simp [largeRecordBase]

private theorem largeRecordBase_at_r : largeRecordBase r = baseOpening-c := by
  simp [largeRecordBase, earlySurvival_range.1.le, basicRebateIntegral]

private theorem endpoint_one :
    0 < largeRecordBase 1 ∧ baseCover < 8 * largeRecordBase 1 + 1 - 1 := by
  have hA := (base_opening_enclosed.sub c_enclosed).add
    (basic_integral_enclosed factor_enclosed (contains_pt 1) early_survival_enclosed)
  have hB := hA.add (basic_integral_enclosed (contains_pt 1) early_survival_enclosed r_enclosed)
  rw [largeRecordBase_at_one]
  refine ⟨by simpa only [Rat.cast_one] using hB.pos (by decide +kernel), ?_⟩
  have h := ((contains_pt 8).mul hB).sub base_cover_enclosed
  have hp := h.pos (by decide +kernel)
  push_cast at hp
  linarith only [hp]

private theorem endpoint_break :
    0 < largeRecordBase earlySurvival ∧ baseCover < 8 * largeRecordBase earlySurvival + 1 - earlySurvival := by
  have hB := (base_opening_enclosed.sub c_enclosed).add
    (basic_integral_enclosed (contains_pt 1) early_survival_enclosed r_enclosed)
  rw [largeRecordBase_at_break]
  refine ⟨by simpa only [Rat.cast_one] using hB.pos (by decide +kernel), ?_⟩
  have h := ((((contains_pt 8).mul hB).add (contains_pt 1)).sub early_survival_enclosed).sub base_cover_enclosed
  have hp := h.pos (by decide +kernel)
  push_cast at hp
  linarith only [hp]

private theorem endpoint_r :
    0 < largeRecordBase r ∧ baseCover < 8 * largeRecordBase r + 1 - r := by
  rw [largeRecordBase_at_r]
  refine ⟨sub_pos.mpr base_opening_gt_capacity, ?_⟩
  have h := ((((contains_pt 8).mul (base_opening_enclosed.sub c_enclosed)).add (contains_pt 1)).sub
    r_enclosed).sub base_cover_enclosed
  have hp := h.pos (by decide +kernel)
  push_cast at hp
  linarith only [hp]

private theorem basic_integral_concave (a q x y t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    (1-t)*basicRebateIntegral a x q + t*basicRebateIntegral a y q ≤
      basicRebateIntegral a ((1-t)*x+t*y) q := by
  have h : 0 ≤ a^2*r^4/2*t*(1-t)*(x-y)^2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ht.1) (sub_nonneg.mpr ht.2))
      (sq_nonneg _)
  unfold basicRebateIntegral
  nlinarith only [h]

private theorem largeRecordBase_mix {x y t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hsame : (x ≤ earlySurvival ∧ y ≤ earlySurvival) ∨
      (earlySurvival ≤ x ∧ earlySurvival ≤ y)) :
    (1-t)*largeRecordBase x + t*largeRecordBase y ≤ largeRecordBase ((1-t)*x+t*y) := by
  rcases hsame with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hm : (1-t)*x+t*y ≤ earlySurvival := by
      nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left hy ht.1]
    simp only [largeRecordBase, if_pos hx, if_pos hy, if_pos hm]
    nlinarith only [basic_integral_concave 1 r x y t ht]
  · have he (u : ℝ) (hu : earlySurvival ≤ u) :
        largeRecordBase u = baseOpening-c+(basicRebateIntegral earlyFactor u earlySurvival +
          basicRebateIntegral 1 earlySurvival r) := by
      obtain hu' | rfl := hu.lt_or_eq
      · simp [largeRecordBase, if_neg (not_le.mpr hu')]
      · simp [largeRecordBase, basicRebateIntegral]
    have hm : earlySurvival ≤ (1-t)*x+t*y := by
      nlinarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hy ht.1]
    rw [he x hx,he y hy,he _ hm]
    nlinarith only [basic_integral_concave earlyFactor earlySurvival x y t ht]

theorem largeRecordBudget {u t : ℝ} (hu : r ≤ u ∧ u ≤ 1) (ht : 8 ≤ t) :
    baseCover < t*largeRecordBase u + 1-u := by
  have interpolate (x y : ℝ) (hxy : x < y) (hxu : x ≤ u) (huy : u ≤ y)
      (hsame : (x ≤ earlySurvival ∧ y ≤ earlySurvival) ∨ (earlySurvival ≤ x ∧ earlySurvival ≤ y))
      (hx : 0 < largeRecordBase x ∧ baseCover < 8*largeRecordBase x+1-x)
      (hy : 0 < largeRecordBase y ∧ baseCover < 8*largeRecordBase y+1-y) :
      0 ≤ largeRecordBase u ∧ baseCover < 8*largeRecordBase u+1-u := by
    let z := (u-x)/(y-x)
    have hz : 0 ≤ z ∧ z ≤ 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hxy.le),
        (div_le_one (sub_pos.mpr hxy)).mpr (by linarith only [huy])⟩
    have hrepr : (1-z)*x+z*y = u := by
      dsimp [z]
      field_simp [sub_ne_zero.mpr hxy.ne']
      ring
    have hMix := largeRecordBase_mix hz hsame
    rw [hrepr] at hMix
    have hsx := mul_nonneg (sub_nonneg.mpr hz.2) hx.1.le
    have hsy := mul_nonneg hz.1 hy.1.le
    have hslack : 0 < min (8*largeRecordBase x+1-x-baseCover)
        (8*largeRecordBase y+1-y-baseCover) := lt_min (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    have hLeft := mul_le_mul_of_nonneg_left (min_le_left
      (8*largeRecordBase x+1-x-baseCover) (8*largeRecordBase y+1-y-baseCover)) (sub_nonneg.mpr hz.2)
    have hRight := mul_le_mul_of_nonneg_left (min_le_right
      (8*largeRecordBase x+1-x-baseCover) (8*largeRecordBase y+1-y-baseCover)) hz.1
    constructor
    · linarith only [hMix,hsx,hsy]
    · nlinarith only [hMix,hrepr,hslack,hLeft,hRight]
  have h : 0 ≤ largeRecordBase u ∧ baseCover < 8*largeRecordBase u+1-u := by
    rcases le_total u earlySurvival with h | h
    · exact interpolate r earlySurvival earlySurvival_range.1 hu.1 h
        (Or.inl ⟨earlySurvival_range.1.le,le_rfl⟩) endpoint_r endpoint_break
    · exact interpolate earlySurvival 1 earlySurvival_range.2 h hu.2
        (Or.inr ⟨le_rfl,earlySurvival_range.2.le⟩) endpoint_break endpoint_one
  nlinarith only [h.2, mul_le_mul_of_nonneg_right ht h.1]

end

end SubadditiveProphet.Refined
