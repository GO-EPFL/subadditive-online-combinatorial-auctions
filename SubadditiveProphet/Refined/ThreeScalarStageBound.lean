import SubadditiveProphet.Refined.ThreeScalarShared
import SubadditiveProphet.Refined.ThreeScalarSuffix

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (a : ℤ) : ℝ := (value a:ℚ)

private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring
private theorem R_sub (a b : ℤ) : R (a-b)=R a-R b := by unfold R value; push_cast; ring
private theorem R_scale (n a : ℤ) : R (n*a)=(n:ℝ)*R a := by unfold R value; push_cast; ring
private theorem R_unit : R unit=1 := by norm_num [R,value,unit]
private theorem R_zero : R 0=0 := by norm_num [R,value,unit]

private theorem R_mono : Monotone R := by
  intro u v h
  exact Rat.cast_le.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit]))

private theorem R_lower (a b : ℤ) : R (mul a b) ≤ R a*R b := by
  simpa only [Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr (value_mul_le a b)

/-- The signed common-date loss entered into the scalar grid encloses the
continuous per-date loss with the selected date credit. -/
theorem stage_common_loss_sound (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (acc : Acc) (bin : Bin) (i : ℕ) {Y S W : ℝ}
    (hY : Y ≤ R bin.Y) (hS : R c.S ≤ S) (hW : R acc.W ≤ W)
    (hD : 0 ≤ R (if c.higher then bin.sharp else bin.loss)) :
    let d := R (if c.higher then bin.sharp else bin.loss)
    let u := unanimousTerms B c policy bin (decide (16*i<5*g.n)) (capped bin.slope bin.room c.roomLength)
    3*Y-S*d-W-(R u.coefficient-R u.fee) ≤
      R ((stage B g c policy acc (bin,i)).common.headD 0) := by
  let d := if c.higher then bin.sharp else bin.loss
  let u := unanimousTerms B c policy bin (decide (16*i<5*g.n)) (capped bin.slope bin.room c.roomLength)
  change 3*Y-S*R d-W-(R u.coefficient-R u.fee) ≤
    R (3*bin.Y-mul c.S d-acc.W+u.fee-u.coefficient)
  rw [R_sub,R_add,R_sub,R_sub,R_scale]
  norm_num only [Int.cast_ofNat]
  have hd := (R_lower c.S d).trans (mul_le_mul_of_nonneg_right hS hD)
  linarith only [hY,hW,hd]

/-- The rounded mixed-pair loss incorporates the overlap reduction and
the variance saving with the safe one-sided rounding directions. -/
theorem stage_mixed_loss_sound (B : Bounds) (g : Grid) (acc : Acc)
    (policy : Policy) (bin : Bin) (i : ℕ) {Δ P ζ x y : ℝ} (h : B.has x y)
    (hX0 : 0 ≤ B.x0) (hY0 : 0 ≤ B.y0) (hX1 : B.x1 ≤ unit) (hY1 : B.y1 ≤ unit) (hTotal : x+y≤1)
    (hΔ : Δ ≤ R bin.delta) (hP : R acc.P ≤ P) (hζ : R (conditions B g).varianceCoeff ≤ ζ)
    (hD : 0 ≤ R (if (conditions B g).higher then bin.sharp else bin.loss)) :
    let c := conditions B g
    let d := R (if c.higher then bin.sharp else bin.loss)
    let credit := if 16*i<5*g.n then R (mul c.eligible (max 0 (mixedMerit c bin))) else 0
    2*Δ-P-2*d*(Real.exp x-1)-ζ*Real.exp x*y*d-credit ≤
      R ((stage B g c policy acc (bin,i)).pairs.headD 0) := by
  let c := conditions B g
  let d := if c.higher then bin.sharp else bin.loss
  let credit := if 16*i<5*g.n then mul c.eligible (max 0 (mixedMerit c bin)) else 0
  have hcredit : R credit =
      if 16*i<5*g.n then R (mul c.eligible (max 0 (mixedMerit c bin))) else 0 := by
    unfold credit
    split_ifs <;> first | rfl | exact R_zero
  have hC := shared_conditions_sound B g h hX0 hY0 hX1 hY1 hTotal
  have hExp : R (unit+c.e0) ≤ Real.exp x := by
    rw [R_add,R_unit]
    linarith only [hC.basicGain]
  have hpVar : 0 ≤ R c.varianceCoeff := by
    have h' : (0:ℤ) ≤ c.varianceCoeff := by unfold c conditions; exact le_max_left ..
    exact R_zero ▸ R_mono h'
  have hYlo : 0 ≤ R B.y0 := R_zero ▸ R_mono hY0
  have hRoundedY := (R_lower (unit+c.e0) B.y0).trans
    (mul_le_mul hExp h.2.2.1 hYlo (Real.exp_pos _).le)
  have hy : 0 ≤ y := hYlo.trans h.2.2.1
  have hMiddle := (R_lower d (mul (unit+c.e0) B.y0)).trans
    (mul_le_mul_of_nonneg_left hRoundedY hD)
  have hVariance :=
    (R_lower (mul d (mul (unit+c.e0) B.y0)) c.varianceCoeff).trans
      (mul_le_mul hMiddle hζ hpVar (mul_nonneg hD (mul_nonneg (Real.exp_pos _).le hy)))
  have he0 := (R_lower d c.e0).trans (mul_le_mul_of_nonneg_left hC.basicGain hD)
  have hStage : (stage B g c policy acc (bin,i)).pairs.headD 0 =
      2*bin.delta-acc.P-2*mul d c.e0-mul (mul d (mul (unit+c.e0) B.y0)) c.varianceCoeff-credit := by
    simp [stage,d,credit]
  change 2*Δ-P-2*R d*(Real.exp x-1)-ζ*Real.exp x*y*R d-
    (if 16*i<5*g.n then R (mul c.eligible (max 0 (mixedMerit c bin))) else 0) ≤
    R ((stage B g c policy acc (bin,i)).pairs.headD 0)
  rw [← hcredit,hStage,R_sub,R_sub,R_sub,R_sub,R_scale,R_scale]
  norm_num only [Int.cast_ofNat]
  nlinarith only [hΔ,hP,he0,hVariance]

end SubadditiveProphet.Refined.ThreeScalarReplay
