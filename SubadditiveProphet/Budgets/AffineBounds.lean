import SubadditiveProphet.Constants
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace SubadditiveProphet.Budgets

theorem exp_tangent (a b : ℝ) : Real.exp a*(1+b-a) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a+(b-a)=b by ring] at h
  linarith only [h]

theorem exp_chord {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hab : a < b) :
    Real.exp x ≤ Real.exp a+(Real.exp b-Real.exp a)*(x-a)/(b-a) := by
  let t := (x-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hab.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hb a)
  have he : (1-t)*a+t*b = x := by
    dsimp [t]
    field_simp [(sub_pos.mpr hab).ne']
    ring
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul,he] at h
  calc
    _ ≤ (1-t)*Real.exp a+t*Real.exp b := h
    _ = _ := by unfold t; ring

noncomputable def rebatePrefix (x : ℝ) : ℝ :=
  2*r^3*(1-Real.exp (-x))-(r^4/2)*(1-Real.exp (-x)*Real.exp (-x))

noncomputable def rebateDensity (x : ℝ) : ℝ := r^3*Real.exp (-x)*(2-r*Real.exp (-x))

private theorem hasDerivAt_rebatePrefix (x : ℝ) : HasDerivAt rebatePrefix (rebateDensity x) x := by
  have he : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-(Real.exp (-x))) x := by
    simpa only [Pi.neg_apply,id_eq,mul_neg,mul_one] using (hasDerivAt_id x).neg.exp
  have h := ((he.const_sub 1).const_mul (2*r^3)).sub
    (((he.mul he).const_sub 1).const_mul (r^4/2))
  change HasDerivAt rebatePrefix _ x at h
  convert h using 1
  unfold rebateDensity
  ring

private theorem rebateDensity_antitone : AntitoneOn rebateDensity (Set.Ici (0:ℝ)) := by
  intro x hx y hy hxy
  have hx' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hy' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have h := Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hprod := mul_le_mul_of_nonneg_left (add_le_add hx' hy') (show 0 ≤ r from (Real.exp_pos _).le)
  have htwo : 0 ≤ 2-r*(Real.exp (-x)+Real.exp (-y)) := by linarith [r_coarse.2]
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  unfold rebateDensity
  nlinarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr h)) htwo]

theorem rebatePrefix_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rebatePrefix y ≤ rebatePrefix x+rebateDensity x*(y-x) := by
  have hder (z : ℝ) : deriv rebatePrefix z = rebateDensity z := (hasDerivAt_rebatePrefix z).deriv
  have ha : AntitoneOn (deriv rebatePrefix) (Set.Ici (0:ℝ)) := by
    intro a ha b hb hab
    rw [hder,hder]
    exact rebateDensity_antitone ha hb hab
  have hf : Differentiable ℝ rebatePrefix := fun z => (hasDerivAt_rebatePrefix z).differentiableAt
  have hconc := (ha.mono interior_subset).concaveOn_of_deriv (convex_Ici 0) hf.continuous.continuousOn (fun z _ =>
    (hasDerivAt_rebatePrefix z).differentiableAt.differentiableWithinAt)
  rcases lt_trichotomy x y with h | rfl | h
  · have hs := hconc.slope_le_of_hasDerivAt (show x ∈ Set.Ici 0 from hx)
      (show y ∈ Set.Ici 0 from hy) h (hasDerivAt_rebatePrefix x)
    rw [slope_def_field] at hs
    have h' := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    linarith only [h']
  · simp
  · have hs := hconc.le_slope_of_hasDerivAt (show y ∈ Set.Ici 0 from hy)
      (show x ∈ Set.Ici 0 from hx) h (hasDerivAt_rebatePrefix x)
    rw [slope_def_field] at hs
    have h' := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    linarith only [h']

/-- Two affine minorants for a fixed rival pair's premium. -/
theorem fixed_pair_minorants {I w wlo whi u : ℝ} (hI : I ≤ c) (hI₀ : 0 ≤ I)
    (hu : u ≤ I) (h0 : 0 ≤ wlo) (h1 : wlo ≤ w) (h2 : w ≤ whi) :
    u*wlo ≤ I*w ∧ u*whi+c*(w-whi) ≤ I*w := by
  have hhi : 0 ≤ whi := h0.trans (h1.trans h2)
  refine ⟨(mul_le_mul_of_nonneg_right hu h0).trans (mul_le_mul_of_nonneg_left h1 hI₀),?_⟩
  have hh := mul_nonneg (sub_nonneg.mpr hI) (sub_nonneg.mpr h2)
  have h' := mul_le_mul_of_nonneg_right hu hhi
  nlinarith only [hh,h']

end SubadditiveProphet.Budgets
