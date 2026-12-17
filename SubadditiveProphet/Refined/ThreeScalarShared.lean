import SubadditiveProphet.Refined.ThreeScalarArithmetic
import SubadditiveProphet.Refined.ThreeScalarBins

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (a : ℤ) : ℝ := (value a:ℚ)

private theorem R_lower (a b : ℤ) : R (mul a b) ≤ R a*R b := by
  simpa only [Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr (value_mul_le a b)

private theorem R_scale (n a : ℤ) : R (n*a)=(n:ℝ)*R a := by
  unfold R value
  push_cast
  ring

private theorem R_sub (a b : ℤ) : R (a-b)=R a-R b := by unfold R value; push_cast; ring

private theorem R_min (a b : ℤ) : R (min a b)=min (R a) (R b) := by
  have h : Monotone R := by
    intro u v huv
    exact Rat.cast_le.mpr (div_le_div_of_nonneg_right (by exact_mod_cast huv) (by norm_num [unit]))
  exact h.map_min

private theorem R_positive_part (a : ℤ) : R (max 0 a)=max 0 (R a) := by
  have h : Monotone R := by
    intro u v huv
    exact Rat.cast_le.mpr (div_le_div_of_nonneg_right (by exact_mod_cast huv) (by norm_num [unit]))
  rw [h.map_max]
  norm_num [R,value]

private theorem multiply_min_lower {u U b B e E f F : ℝ} (hu : 0 ≤ u) (hu' : u ≤ U)
    (hb : 0 ≤ b) (hb' : b ≤ B) (he : e ≤ E) (he' : 0 ≤ E) (hf : f ≤ F) (hf' : 0 ≤ F) :
    u*min f (b*e) ≤ U*min F (B*E) := by
  have heB := (mul_le_mul_of_nonneg_left he hb).trans (mul_le_mul_of_nonneg_right hb' he')
  have h := min_le_min hf heB
  exact (mul_le_mul_of_nonneg_left h hu).trans
    (mul_le_mul_of_nonneg_right hu' (le_min hf' (mul_nonneg (hb.trans hb') he')))

/-- The checker’s constant and affine coefficient for the all-three
unanimous action is below its analytic clipped-mass counterpart. -/
theorem unanimous_all_credit_sound {bin : Bin} {V a b x y xs : ℝ} {c : Conditions}
    (hBin : BinEnclosure bin V a b) (hC : SharedEnclosure c x y) (hxs : 0 ≤ xs) :
    R (3*mul bin.h (min c.first (mul bin.Rb c.second)))*(1+xs)-R c.fHi ≤
      (3*(b*(2-b))*min (SubadditiveProphet.r^3*Real.exp (x+y/3))
        (V*SubadditiveProphet.r^2*Real.exp (-x-2*y/3)))*(1+xs)-
          SubadditiveProphet.r^3*Real.exp (2*x+y) := by
  have hmin : R (min c.first (mul bin.Rb c.second)) ≤ min (R c.first) (R bin.Rb * R c.second) := by
    rw [R_min]
    exact min_le_min le_rfl (R_lower _ _)
  have h := (R_lower bin.h (min c.first (mul bin.Rb c.second))).trans
    ((mul_le_mul_of_nonneg_left hmin hBin.hNonneg).trans
      (multiply_min_lower hBin.hNonneg hBin.hLo hBin.RbNonneg hBin.RbLo hC.fullSecond
        (Real.exp_pos _).le hC.fullFirst (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le)))
  have hh := mul_le_mul_of_nonneg_right h (by linarith only [hxs] : 0 ≤ 1+xs)
  rw [R_scale]
  norm_num only [Int.cast_ofNat]
  nlinarith only [hh,hC.jointFee]

/-- The checker’s clipped singleton coefficient is valid for the
unanimous pair action. The separate pair slope is accounted for outside
this estimate. -/
theorem unanimous_pair_third_sound {bin : Bin} {V a b x y : ℝ} {c : Conditions}
    (hBin : BinEnclosure bin V a b) (hC : SharedEnclosure c x y) :
    R (mul bin.h (min c.first (mul bin.Rb c.thirdFactor))) ≤
      (b*(2-b))*min (SubadditiveProphet.r^3*Real.exp (x+y/3))
        (V*SubadditiveProphet.r^2*Real.exp (-x)) := by
  have hmin : R (min c.first (mul bin.Rb c.thirdFactor)) ≤ min (R c.first) (R bin.Rb * R c.thirdFactor) := by
    rw [R_min]
    exact min_le_min le_rfl (R_lower _ _)
  exact (R_lower _ _).trans ((mul_le_mul_of_nonneg_left hmin hBin.hNonneg).trans
    (multiply_min_lower hBin.hNonneg hBin.hLo hBin.RbNonneg hBin.RbLo hC.pairThird
      (Real.exp_pos _).le hC.fullFirst (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le)))

/-- A nonnegative mixed-pair correction can be rounded down before
multiplying by its eligible-date length. -/
theorem mixed_pair_credit_sound {bin : Bin} {V a b x y L : ℝ} {c : Conditions}
    (hBin : BinEnclosure bin V a b) (hC : SharedEnclosure c x y)
    (hL : 0 ≤ R c.eligible ∧ R c.eligible ≤ L) :
    R (mul c.eligible (max 0 (2*mul bin.h c.merit-c.fHi))) ≤
      L*max 0 (2*(b*(2-b))*SubadditiveProphet.r^3*Real.exp x-
        SubadditiveProphet.r^3*Real.exp (2*x+y)) := by
  refine (R_lower _ _).trans ?_
  rw [R_positive_part,R_sub,R_scale]
  norm_num only [Int.cast_ofNat]
  have h := (R_lower bin.h c.merit).trans ((mul_le_mul_of_nonneg_left hC.singleMerit hBin.hNonneg).trans
    (mul_le_mul_of_nonneg_right hBin.hLo (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le)))
  apply mul_le_mul hL.2 _ (le_max_left _ _) (hL.1.trans hL.2)
  exact max_le_max le_rfl (by nlinarith only [h,hC.jointFee])


private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring

private theorem R_mono : Monotone R := by
  intro u v huv
  exact Rat.cast_le.mpr (div_le_div_of_nonneg_right (by exact_mod_cast huv) (by norm_num [unit]))

/-- The early shared-pair slope is priced using the largest overlap in
the rectangle, so it remains valid at the actual overlap. -/
theorem early_pair_slope_sound (B : Bounds) (bin : Bin) {X x y : ℝ}
    (h : B.has x y) (hX : 0 ≤ X) (hX' : R bin.X0lo ≤ X) :
    R (mul bin.X0lo (divLo window (max window B.x1))) ≤ X*((5/16)/max (5/16) x) := by
  have hWin : R window = (5/16:ℝ) := by norm_num [R,value,unit,window]
  have hDen : 0 < max window B.x1 := lt_of_lt_of_le (by norm_num [unit,window]) (le_max_left _ _)
  have hDenR : (0:ℝ) < max (5/16) x :=
    (by norm_num : (0:ℝ)<5/16).trans_le (le_max_left _ _)
  have hd := (Rat.cast_le (K:=ℝ)).mpr (value_divLo_le window (max window B.x1) hDen)
  rw [Rat.cast_div] at hd
  change R (divLo window (max window B.x1)) ≤ R window/R (max window B.x1) at hd
  rw [R_mono.map_max,hWin] at hd
  have hd' := hd.trans (div_le_div_of_nonneg_left (by norm_num) hDenR (max_le_max_left _ h.2.1))
  have hNum : 0 ≤ R (divLo window (max window B.x1)) := by
    have hn : 0 ≤ divLo window (max window B.x1) := Int.ediv_nonneg
      (Int.mul_nonneg (by norm_num [unit,window]) (by norm_num [unit])) hDen.le
    have hh := R_mono hn
    simpa [R,value] using hh
  exact (R_lower _ _).trans (mul_le_mul hX' hd' hNum hX)

/-- The pair action uses the fee offset to give its two common records
a constant rebate in addition to the separately capped prefix credit. -/
theorem unanimous_pair_credit_sound {bin : Bin} {V a b x y xs slope : ℝ} {c : Conditions}
    {sq : ℤ} (hBin : BinEnclosure bin V a b) (hC : SharedEnclosure c x y)
    (hxs : 0 ≤ xs) (hSlope : R sq ≤ slope) :
    let third := mul bin.h (min c.first (mul bin.Rb c.thirdFactor))
    let sync := third+2*sq
    let fee := c.twoFee-2*bin.X0lo+2*sq
    R sync*(1+xs)-R fee ≤
      2*(SubadditiveProphet.r^2*b*(2-b))+2*slope*xs+
        (b*(2-b))*min (SubadditiveProphet.r^3*Real.exp (x+y/3))
          (V*SubadditiveProphet.r^2*Real.exp (-x))*(1+xs)-
        SubadditiveProphet.r^2*Real.exp (x+y/3) := by
  dsimp only
  rw [R_add,R_add,R_sub,R_scale,R_scale]
  norm_num only [Int.cast_ofNat]
  have hThird := mul_le_mul_of_nonneg_right (unanimous_pair_third_sound hBin hC)
    (by linarith only [hxs] : 0 ≤ 1+xs)
  have hSq := mul_le_mul_of_nonneg_right hSlope hxs
  nlinarith only [hThird,hSq,hBin.X0Lo,hC.pairFee]

end SubadditiveProphet.Refined.ThreeScalarReplay
