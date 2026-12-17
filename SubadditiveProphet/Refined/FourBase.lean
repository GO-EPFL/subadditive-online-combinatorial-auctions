import SubadditiveProphet.Refined.FourThirdRate
import SubadditiveProphet.Budgets.FourBudgetRows
import Mathlib.Analysis.Convex.Deriv

namespace SubadditiveProphet.Refined
open Finset Construction Budgets.FourRecords Budgets.Interval Box

noncomputable section

def recordBase (x : ℝ) : ℝ :=
  largeRecordBase (Real.exp (-x)) + unanimousSlope * r^3 * x * (Real.exp (-x) - r)

private def smoothBase (C a x : ℝ) : ℝ :=
  C + a*r^3*(2*Real.exp (-x)-a*r*(Real.exp (-x))^2/2) +
    unanimousSlope*r^3*(x*(Real.exp (-x)-r))

def smoothSlope (a x : ℝ) : ℝ :=
  -(a*r^3*Real.exp (-x)*(2-a*r*Real.exp (-x))) +
    unanimousSlope*r^3*(Real.exp (-x)-r-x*Real.exp (-x))

def recordSlope (x : ℝ) : ℝ :=
  smoothSlope (if x ≤ window then earlyFactor else 1) x

private def earlyConstant : ℝ :=
  baseOpening-c + basicRebateIntegral 1 earlySurvival r -
    earlyFactor*r^3*(2*earlySurvival-earlyFactor*r*earlySurvival^2/2)

private def lateConstant : ℝ :=
  baseOpening-c - r^3*(2*r-r*r^2/2)

private theorem recordBase_early {x : ℝ} (hx : x ≤ window) :
    recordBase x = smoothBase earlyConstant earlyFactor x := by
  by_cases he : x = window
  · subst x
    unfold recordBase largeRecordBase smoothBase earlyConstant earlySurvival
    rw [if_pos le_rfl]
    unfold basicRebateIntegral
    ring
  · have hm : ¬ Real.exp (-x) ≤ earlySurvival := by
      unfold earlySurvival
      exact not_le.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_le_of_ne hx he)))
    unfold recordBase largeRecordBase smoothBase earlyConstant
    rw [if_neg hm]
    unfold basicRebateIntegral
    ring

private theorem recordBase_late {x : ℝ} (hx : window ≤ x) :
    recordBase x = smoothBase lateConstant 1 x := by
  have hem : Real.exp (-x) ≤ earlySurvival := Real.exp_le_exp.mpr (neg_le_neg hx)
  unfold recordBase largeRecordBase smoothBase lateConstant
  rw [if_pos hem]
  unfold basicRebateIntegral
  ring

private theorem exp_neg_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)

private theorem smoothBase_deriv (C a x : ℝ) : HasDerivAt (smoothBase C a) (smoothSlope a x) x := by
  have h := ((hasDerivAt_const x C).add
    ((((exp_neg_deriv x).const_mul 2).sub (((exp_neg_deriv x).pow 2).const_mul (a*r/2))).const_mul
      (a*r^3))).add (((hasDerivAt_id x).mul ((exp_neg_deriv x).sub_const r)).const_mul (unanimousSlope*r^3))
  convert h using 1 <;> try rfl
  · funext x
    unfold smoothBase
    simp only [id_eq, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  · unfold smoothSlope
    norm_num [id_eq]
    ring

private theorem smoothSlope_deriv (a x : ℝ) : HasDerivAt (smoothSlope a)
    (r^3*Real.exp (-x)*(2*a*(1-a*r*Real.exp (-x))-unanimousSlope*(2-x))) x := by
  have hu := exp_neg_deriv x
  have h := ((((hu.const_mul (2*a*r^3)).sub ((hu.pow 2).const_mul (a^2*r^4))).neg).add
    ((((hu.sub_const r).sub ((hasDerivAt_id x).mul hu))).const_mul (unanimousSlope*r^3)))
  convert h using 1 <;> try rfl
  · funext x
    unfold smoothSlope
    simp only [id_eq, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.neg_apply]
    ring
  · norm_num [id_eq]
    ring

private theorem smoothSlope_mono (a z : ℝ) (ha : 0 ≤ a) (hz₀ : 0 ≤ z)
    (hcurv : 2*unanimousSlope ≤ 2*a*(1-a*r*Real.exp (-z))) :
    MonotoneOn (smoothSlope a) (Set.Ici z) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (smoothSlope_deriv a x).continuousAt.continuousWithinAt)
    (fun x _ => (smoothSlope_deriv a x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hzx : z ≤ x := Set.mem_Ici.mp (interior_subset hx)
  have hu := Real.exp_le_exp.mpr (neg_le_neg hzx)
  have hprod := mul_le_mul_of_nonneg_left hu (mul_nonneg ha (Real.exp_pos (-1)).le)
  change a*r*Real.exp (-x) ≤ a*r*Real.exp (-z) at hprod
  have hcompare := mul_le_mul_of_nonneg_left (sub_le_sub_left hprod 1) (by positivity : 0 ≤ 2*a)
  rw [(smoothSlope_deriv a x).deriv]
  apply mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos (-1)).le 3) (Real.exp_pos (-x)).le)
  have hγ : 0 ≤ unanimousSlope := by norm_num [unanimousSlope]
  have hx₀ : 0 ≤ x := hz₀.trans hzx
  have h := mul_nonneg hγ hx₀
  nlinarith only [hcompare,hcurv,h]

private theorem earlySurvival_le_three_quarters : earlySurvival ≤ 3/4 := by
  have h := contains_expPoint (-(5/16)) 20 (by decide) (by norm_num)
  have h' : ((expPoint (-(5/16)) 20).hi:ℝ) ≤ 3/4 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr
      (show (expPoint (-(5/16)) 20).hi ≤ (3/4:ℚ) by decide +kernel)
    simpa using hq
  simpa [earlySurvival, window] using h.2.trans h'

private theorem smoothSlope_mono_early : MonotoneOn (smoothSlope earlyFactor) (Set.Ici 0) := by
  apply smoothSlope_mono _ _ (by norm_num [earlyFactor,window]) (by norm_num)
  norm_num [unanimousSlope,earlyFactor,window]
  nlinarith only [r_coarse.2]

private theorem smoothSlope_mono_late : MonotoneOn (smoothSlope 1) (Set.Ici window) := by
  apply smoothSlope_mono _ _ (by norm_num) (by norm_num [window])
  have hr : r ≤ (368/1000:ℝ) := by linarith only [r_coarse.2]
  have h : r*Real.exp (-window) ≤ (368/1000:ℝ)*(3/4) :=
    mul_le_mul hr earlySurvival_le_three_quarters (Real.exp_pos _).le (by norm_num)
  norm_num [unanimousSlope]
  nlinarith only [h]

private theorem slope_order_at_window : smoothSlope earlyFactor window ≤ smoothSlope 1 window := by
  have h : 0 ≤ earlyFactor-1 := by norm_num [earlyFactor,window]
  have hr : r ≤ (368/1000:ℝ) := by linarith only [r_coarse.2]
  have hh : r*Real.exp (-window) ≤ (368/1000:ℝ) := by
    exact (mul_le_of_le_one_right (Real.exp_pos (-1)).le earlySurvival_range.2.le).trans hr
  have hg := mul_le_mul_of_nonneg_left hh (by norm_num [earlyFactor,window] : 0 ≤ earlyFactor+1)
  have hz : 0 ≤ 2-(earlyFactor+1)*r*Real.exp (-window) := by
    norm_num [earlyFactor,window] at hg ⊢
    nlinarith only [hg]
  have hp := mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos (-1)).le 3)
    (Real.exp_pos (-window)).le) (mul_nonneg h hz)
  change 0 ≤ r^3*Real.exp (-window)*((earlyFactor-1)*(2-(earlyFactor+1)*r*Real.exp (-window))) at hp
  unfold smoothSlope
  nlinarith only [hp]

private theorem tangent_of_monotoneSlope (C a v : ℝ)
    (hm : MonotoneOn (smoothSlope a) (Set.Ici v)) {t x : ℝ} (ht : v ≤ t) (hx : v ≤ x) :
    smoothBase C a t + smoothSlope a t*(x-t) ≤ smoothBase C a x := by
  have hderiv (y : ℝ) : DifferentiableAt ℝ (smoothBase C a) y := (smoothBase_deriv C a y).differentiableAt
  have hD : MonotoneOn (deriv (smoothBase C a)) (interior (Set.Ici v)) := by
    intro y hy z hz hyz
    rw [(smoothBase_deriv C a y).deriv,(smoothBase_deriv C a z).deriv]
    exact hm (interior_subset hy) (interior_subset hz) hyz
  have hc := hD.convexOn_of_deriv (convex_Ici v)
    (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
    (fun y _ => (hderiv y).differentiableWithinAt)
  rcases lt_trichotomy t x with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt ht hx h (smoothBase_deriv C a t)
    rw [slope_def_field] at hs
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hs]
  · simp
  · have hs := hc.slope_le_of_hasDerivAt hx ht h (smoothBase_deriv C a t)
    rw [slope_def_field] at hs
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

theorem recordBase_tangent {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    recordBase t + recordSlope t*(x-t) ≤ recordBase x := by
  by_cases he : t ≤ window
  · rw [recordSlope, if_pos he, recordBase_early he]
    by_cases hxe : x ≤ window
    · rw [recordBase_early hxe]
      exact tangent_of_monotoneSlope _ _ _ smoothSlope_mono_early ht hx
    · have hwx := le_of_not_ge hxe
      rw [recordBase_late hwx]
      have hearly := tangent_of_monotoneSlope earlyConstant earlyFactor 0 smoothSlope_mono_early
        ht (show 0 ≤ window by norm_num [window])
      have hlate := tangent_of_monotoneSlope lateConstant 1 window smoothSlope_mono_late le_rfl hwx
      have hs := (smoothSlope_mono_early ht (show 0 ≤ window by norm_num [window]) he).trans slope_order_at_window
      have hb := (recordBase_early (x := window) le_rfl).symm.trans (recordBase_late (x := window) le_rfl)
      have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hwx)
      nlinarith only [hearly,hlate,hb,hmul]
  · have hwt := le_of_not_ge he
    rw [recordSlope, if_neg he, recordBase_late hwt]
    by_cases hxe : x ≤ window
    · rw [recordBase_early hxe]
      have hlate := tangent_of_monotoneSlope lateConstant 1 window smoothSlope_mono_late hwt le_rfl
      have hearly := tangent_of_monotoneSlope earlyConstant earlyFactor 0 smoothSlope_mono_early
        (show 0 ≤ window by norm_num [window]) hx
      have hs := slope_order_at_window.trans (smoothSlope_mono_late (Set.mem_Ici.mpr le_rfl) hwt hwt)
      have hb := (recordBase_early (x := window) le_rfl).symm.trans (recordBase_late (x := window) le_rfl)
      have hmul := mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr hxe)
      nlinarith only [hearly,hlate,hb,hmul]
    · have hwx := le_of_not_ge hxe
      rw [recordBase_late hwx]
      exact tangent_of_monotoneSlope _ _ _ smoothSlope_mono_late hwt hwx

def refinedBaseFour (P : Profile) : ℝ :=
  4*recordBase P.unanimous + P.allHit-baseCover

def refinedBaseVertex (B : Fin 11 → Box) (t : Fin 11 → ℝ) (a : ℝ) (p : Fin 15) : ℝ :=
  4*(recordBase a+recordSlope a*(fourUnanimous p-a)) + (1-4*r-baseCover) +
    ∑ j, weightedExpVertex B t j p

theorem refinedBaseVertex_lower (P : Profile) (B : Fin 11 → Box) (t : Fin 11 → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hB : ∀ j, (B j).Contains (P.duplicateRate j)) :
    P.mean (refinedBaseVertex B t a) ≤ refinedBaseFour P := by
  have hx : 0 ≤ P.unanimous := by
    unfold Profile.unanimous
    rw [← P.mean_const 0]
    exact P.mean_mono fun _ => Nat.cast_nonneg _
  have hbase := recordBase_tangent ha hx
  have hsum := sum_le_sum (s := (univ : Finset (Fin 11))) (fun j _ => P.weightedExpVertex_lower B t hB j)
  unfold refinedBaseVertex refinedBaseFour Profile.allHit
  rw [P.mean_add,P.mean_add,P.mean_const,P.mean_sum,P.mean_mul,P.mean_add,P.mean_const,P.mean_mul,
    P.mean_sub,P.mean_const]
  change recordBase a + recordSlope a * (P.unanimous-a) ≤ _ at hbase
  have hb := mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ) ≤ 4)
  unfold Profile.unanimous at hb ⊢
  linarith only [hb,hsum]

end
end SubadditiveProphet.Refined
