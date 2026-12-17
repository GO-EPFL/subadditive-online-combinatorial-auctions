import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeScalarBound
import SubadditiveProphet.Refined.ThreeDyadicExpSound
import SubadditiveProphet.Constants

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (x : ℤ) : ℝ := (value x:ℚ)

private theorem unitPos : 0 < unit := by norm_num [unit]

private theorem R_mono : Monotone R := by
  intro a b h
  have h' : (a:ℚ) ≤ (b:ℚ) := by exact_mod_cast h
  exact Rat.cast_le.mpr (div_le_div_of_nonneg_right h' (by exact_mod_cast unitPos.le))

private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring
private theorem R_zero : R 0=0 := by norm_num [R,value]

private theorem R_mul_upper (a b : ℤ) : R a*R b ≤ R (up a b) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (mul_le_value_up a b)
  simpa only [Rat.cast_mul] using h

private theorem R_div_lower (a b : ℤ) (hb : 0 < b) : R (divLo a b) ≤ R a/R b := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (value_divLo_le a b hb)
  simpa only [Rat.cast_div] using h

/-- A ceiling does not exceed an integer target exactly when its product does not. -/
theorem up_le_iff {x y t : ℤ} : up x y ≤ t ↔ x*y ≤ t*unit := by
  unfold up mul
  rw [neg_le,Int.le_ediv_iff_mul_le unitPos,neg_mul,neg_mul,neg_le_neg_iff]

/-- The checker may select its slope or the available room divided by length.
Both capacity constraints hold, including the case of zero length. -/
theorem capped_sound {s room len : ℤ} (hs : 0 ≤ s) (hr : 0 ≤ room) (hl : 0 ≤ len) :
    0 ≤ R (capped s room len) ∧ R (capped s room len) ≤ R s ∧
      R (capped s room len)*R len ≤ R room := by
  have hRr : 0 ≤ R room := R_zero ▸ R_mono hr
  unfold capped
  split_ifs with h
  · refine ⟨R_zero ▸ R_mono hs, le_rfl, ?_⟩
    rcases h with rfl | h
    · rwa [R_zero,mul_zero]
    · exact (R_mul_upper _ _).trans (R_mono h)
  · have hlen : 0 < len := lt_of_le_of_ne hl (by
      intro he
      exact h (Or.inl he.symm))
    have hlt : room*unit < s*len := lt_of_not_ge (fun h' => h (Or.inr (up_le_iff.mpr h')))
    have hInt : divLo room len ≤ s :=
      (Int.ediv_lt_iff_lt_mul hlen).2 hlt |>.le
    have hInt' : 0 ≤ divLo room len := Int.ediv_nonneg (Int.mul_nonneg hr unitPos.le) hl
    have hRlen : 0 < R len := Rat.cast_pos.mpr (div_pos
      (by exact_mod_cast hlen) (by exact_mod_cast unitPos))
    exact ⟨R_zero ▸ R_mono hInt',R_mono hInt,
      (le_div_iff₀ hRlen).mp (R_div_lower _ _ hlen)⟩

/-- The final signed endpoint product is an upper enclosure throughout a rectangle. -/
theorem cost_sound {coef lo hi : ℤ} {x : ℝ} (hl : R lo ≤ x) (hh : x ≤ R hi) :
    R coef*x ≤ R (cost coef lo hi) := by
  unfold cost
  split_ifs with h
  · exact (mul_le_mul_of_nonneg_left hh (R_zero ▸ R_mono h.le)).trans (R_mul_upper _ _)
  · exact (mul_le_mul_of_nonpos_left hl (R_zero ▸ R_mono (le_of_not_gt h))).trans
      (R_mul_upper _ _)

private theorem R_tdiv_add_one (a b : ℤ) (hb : 0 < b) :
    R a/(b:ℝ) ≤ R (a.tdiv b+1) := by
  have h := (Int.lt_tdiv_add_one_mul_self a hb).le
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hu : 0 < (unit:ℝ) := by exact_mod_cast unitPos
  simp only [R,value,Rat.cast_div,Rat.cast_intCast,Int.cast_add,Int.cast_one]
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ hu.le
  exact (div_le_iff₀ hb').2 (by exact_mod_cast h)

private theorem R_ediv_add_one (a b : ℤ) (hb : 0 < b) :
    R a/(b:ℝ) ≤ R (a/b+1) := by
  have h := (Int.lt_ediv_add_one_mul_self a hb).le
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hu : 0 < (unit:ℝ) := by exact_mod_cast unitPos
  simp only [R,value,Rat.cast_div,Rat.cast_intCast,Int.cast_add,Int.cast_one]
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ hu.le
  exact (div_le_iff₀ hb').2 (by exact_mod_cast h)

/-- The signed common rebate uses truncating division, with one unit
added to round its half up. The inter-date pair correction is rounded up
both before and after division by six. -/
theorem overlap_terms_sound (B : Bounds) (a : Acc) {x y : ℝ} (h : B.has x y) :
    R a.wmax*x ≤ 2*R ((cost a.wmax B.x0 B.x1).tdiv 2+1) ∧
    R a.pmax*R B.y1 ≤ R (up a.pmax B.y1) ∧
    R a.pmax*R B.y1/6 ≤ R (up a.pmax B.y1/6+1) := by
  have h₁ := cost_sound (coef := a.wmax) h.1 h.2.1
  have h₂ := R_tdiv_add_one (cost a.wmax B.x0 B.x1) 2 (by norm_num)
  norm_num only [Int.cast_ofNat] at h₂
  have h₃ := R_mul_upper a.pmax B.y1
  have h₄ := R_ediv_add_one (up a.pmax B.y1) 6 (by norm_num)
  norm_num only [Int.cast_ofNat] at h₄
  refine ⟨by linarith only [h₁,h₂],h₃,?_⟩
  linarith only [h₃,h₄]

/-- Two coefficient checks transfer to a real linear combination. -/
theorem signed_rectangle_bound {B : Bounds} {cx cy target : ℤ}
    {x y : ℝ} (h : B.has x y)
    (hNumeric : cost cx B.x0 B.x1 + cost cy B.y0 B.y1 ≤ target) :
    x*R cx+y*R cy ≤ R target := by
  have h' := R_mono hNumeric
  rw [R_add] at h'
  calc
    x*R cx+y*R cy = R cx*x+R cy*y := by ring
    _ ≤ _ := (add_le_add (cost_sound h.1 h.2.1) (cost_sound h.2.2.1 h.2.2.2)).trans h'


private theorem R_lt {a b : ℤ} (h : a < b) : R a < R b := Rat.cast_lt.mpr
  (div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast unitPos))

private theorem R_pos {a : ℤ} (h : 0 < a) : 0 < R a := by simpa only [R_zero] using R_lt h

private theorem R_unit : R unit = 1 := by norm_num [R,value,unit]

private theorem R_scale (n a : ℤ) : R (n*a)=(n:ℝ)*R a := by
  unfold R value
  push_cast
  ring

private theorem R_sub (a b : ℤ) : R (a-b)=R a-R b := by unfold R value; push_cast; ring

private theorem R_mul_lower (a b : ℤ) : R (mul a b) ≤ R a*R b := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (value_mul_le a b)
  simpa only [Rat.cast_mul] using h

private theorem r_upper : SubadditiveProphet.r ≤ R rhi := by
  have h : value (-unit) = -1 := by norm_num [value,unit]
  simpa only [rhi,h,Rat.cast_neg,Rat.cast_one,SubadditiveProphet.r] using
    (exponential_sound (-unit) (by rw [h]; norm_num)).2

/-- The all-hit inclusion-exclusion exponential in the scalar loss is
bounded by the rectangle's upper chord. -/
theorem conditions_K_sound (B : Bounds) (g : Grid) {x y : ℝ}
    (h : B.has x y) (hX0 : 0 ≤ B.x0) (hY0 : 0 ≤ B.y0) (hTotal : x+y ≤ 1) :
    SubadditiveProphet.r^3*(Real.exp (2*x+y)-1) ≤ R (conditions B g).K*(2*x+y) := by
  let z := min (2*unit) (2*B.x1+B.y1)
  have hX : 0 ≤ x := (R_zero ▸ R_mono hX0).trans h.1
  have hY : 0 ≤ y := (R_zero ▸ R_mono hY0).trans h.2.2.1
  have hz' : R z = min 2 (2*R B.x1+R B.y1) := by
    unfold z
    rw [Monotone.map_min R_mono,R_add,R_scale,R_scale,R_unit]
    norm_num
  have hz : 2*x+y ≤ R z := by
    rw [hz']
    exact le_min (by linarith only [hTotal,hY]) (by linarith only [h.2.1,h.2.2.2])
  have hz₀ : 0 ≤ 2*x+y := by linarith only [hX,hY]
  have hR₀ : 0 ≤ SubadditiveProphet.r := (Real.exp_pos _).le
  have hRhi₀ : 0 ≤ R rhi := hR₀.trans r_upper
  have hR2 : SubadditiveProphet.r^2 ≤ R r2hi := by
    rw [pow_two]
    exact (mul_le_mul r_upper r_upper hR₀ hRhi₀).trans (R_mul_upper _ _)
  have hR3 : SubadditiveProphet.r^3 ≤ R r3hi := by
    rw [pow_succ]
    exact (mul_le_mul hR2 r_upper hR₀ ((sq_nonneg _).trans hR2)).trans (R_mul_upper _ _)
  change _ ≤ R (up r3hi (phi z true))*(2*x+y)
  by_cases h0 : z=0
  · rw [h0,R_zero] at hz
    have ht := le_antisymm hz hz₀
    simp only [ht,Real.exp_zero,sub_self,mul_zero,le_refl]
  have hzpos : 0 < z := by
    by_contra hn
    have hl : z < 0 := lt_of_le_of_ne (le_of_not_gt hn) h0
    have hl' := R_lt hl
    rw [R_zero] at hl'
    exact (not_lt_of_ge (hz₀.trans hz)) hl'
  have hz3 : value z ≤ 3 := by
    have h' : R z ≤ (3:ℝ) := by rw [hz']; exact (min_le_left _ _).trans (by norm_num)
    exact_mod_cast h'
  have hChord := ThreeRecords.exp_sub_one_le_chord (R_pos hzpos) hz₀ hz
  have hPhi := (phi_sound z hzpos hz3).2
  have hPhi₀ : 0 ≤ (Real.exp (R z)-1)/R z := div_nonneg
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hz₀.trans hz))) (hz₀.trans hz)
  have hCombined := (mul_le_mul hR3 hPhi hPhi₀ ((pow_nonneg hR₀ _).trans hR3)).trans
    (R_mul_upper r3hi (phi z true))
  exact (mul_le_mul_of_nonneg_left hChord (pow_nonneg hR₀ _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCombined hz₀)

private theorem R_ediv_lower (z d : ℤ) (hd : 0<d) : R (z/d) ≤ R z/(d:ℝ) := by
  have he := Int.ediv_mul_le z hd.ne'
  have he' : ((z/d:ℤ):ℝ)*d ≤ z := by exact_mod_cast he
  have hu : 0 < (unit:ℝ) := by exact_mod_cast unitPos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [R,value,Rat.cast_div,Rat.cast_intCast]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hd').2 he') hu.le

/-- The lower chord is based on the rounded left endpoint, with one-sided
rounding of the mean miss coefficient supplied by the date-grid proof. -/
theorem conditions_M_sound (B : Bounds) (g : Grid) {x y d : ℝ}
    (h : B.has x y) (hX0 : 0 ≤ B.x0) (hY0 : 0 ≤ B.y0) (hTotal : x+y ≤ 1)
    (hCoeff : 0 ≤ r2-(if (conditions B g).higher then g.meanSharp else g.meanLoss))
    (hD : R (r2-(if (conditions B g).higher then g.meanSharp else g.meanLoss)) ≤ d) :
    R (conditions B g).M*(3*x+y) ≤ d*(3*(Real.exp (x+y/3)-1)) := by
  let z := B.x0+B.y0/3
  let m := r2-(if (conditions B g).higher then g.meanSharp else g.meanLoss)
  have hm : 0 ≤ R m := R_zero ▸ R_mono hCoeff
  have hd : 0 ≤ d := hm.trans hD
  have hX : 0 ≤ x := (R_zero ▸ R_mono hX0).trans h.1
  have hY : 0 ≤ y := (R_zero ▸ R_mono hY0).trans h.2.2.1
  have hz : R z ≤ x+y/3 := by
    unfold z
    rw [R_add]
    have hDiv := R_ediv_lower B.y0 3 (by norm_num)
    norm_num only [Int.cast_ofNat] at hDiv
    linarith only [hDiv,h.1,h.2.2.1]
  have hxy : 0 ≤ x+y/3 := by linarith only [hX,hY]
  have hNonneg : 0 ≤ z := add_nonneg hX0 (Int.ediv_nonneg hY0 (by norm_num))
  have hExp₀ : 0 ≤ Real.exp (x+y/3)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hxy)
  change R (mul m (phi z false)) * (3*x+y) ≤ _
  have hSlope : R (phi z false)*(x+y/3) ≤ Real.exp (x+y/3)-1 := by
    rcases hNonneg.eq_or_lt with h0 | h0
    · rw [← h0,phi,if_pos rfl,R_unit,one_mul]
      have hh := Real.add_one_le_exp (x+y/3)
      linarith only [hh]
    have h3 : value z ≤ 3 := by
      have h' : R z ≤ (3:ℝ) := hz.trans (by linarith only [hY,hTotal])
      exact_mod_cast h'
    exact (mul_le_mul_of_nonneg_right (phi_sound z h0 h3).1 hxy).trans
      (ThreeRecords.exp_sub_one_ge_chord (R_pos h0) hz)
  have hMul := mul_le_mul_of_nonneg_right (R_mul_lower m (phi z false)) hxy
  have hS := mul_le_mul_of_nonneg_left hSlope hm
  have hFin := mul_le_mul_of_nonneg_right hD hExp₀
  calc
    _ = 3*(R (mul m (phi z false))*(x+y/3)) := by ring
    _ ≤ 3*(d*(Real.exp (x+y/3)-1)) := by
      refine mul_le_mul_of_nonneg_left (hMul.trans ?_) (by norm_num)
      simpa only [← mul_assoc] using hS.trans hFin
    _ = _ := by ring


/-- The rounded overlap derivative is feasible, and the stored length
upper-bounds the combined common and pair-only increments. -/
theorem conditions_room_sound (B : Bounds) (g : Grid) {x y : ℝ}
    (h : B.has x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hTotal : x+y ≤ 1) :
    let v := R (conditions B g).v
    0 ≤ v ∧ v ≤ 1-Real.exp (x+y-1) ∧
      (1+v)*x+v*y ≤ R (conditions B g).roomLength := by
  let z := min unit (B.x1+B.y1)-unit
  let v := unit-exponential z true
  have hz0 : z ≤ 0 := sub_nonpos.mpr (min_le_left _ _)
  have hz' : R z = min 1 (R B.x1+R B.y1)-1 := by
    unfold z
    rw [R_sub,Monotone.map_min R_mono,R_add,R_unit]
  have hz : x+y-1 ≤ R z := by
    rw [hz']
    exact sub_le_sub_right (le_min hTotal (add_le_add h.2.1 h.2.2.2)) _
  have hz3 : |value z| ≤ 3 := by
    have hz₀ : R z ≤ 0 := by simpa only [R_zero] using R_mono hz0
    have h₀ : (-3:ℝ) ≤ R z := by linarith only [hz,hx,hy]
    have hh : |R z| ≤ 3 := abs_le.mpr ⟨h₀,hz₀.trans (by norm_num)⟩
    exact_mod_cast hh
  have hvUpper := (Real.exp_le_exp.mpr hz).trans (exponential_sound z hz3).2
  have hv0 : 0 ≤ v := sub_nonneg.mpr ((exponential_upper_monotone_nonpos hz0
    (by norm_num)).trans_eq (by decide +kernel : exponential 0 true = unit))
  have hv0R : 0 ≤ R v := R_zero ▸ R_mono hv0
  change 0 ≤ R v ∧ R v ≤ _ ∧ _ ≤ R (up (unit+v) B.x1+up v B.y1)
  refine ⟨hv0R,?_,?_⟩
  · unfold v
    rw [R_sub,R_unit]
    exact sub_le_sub_left hvUpper _
  · rw [R_add]
    have hv1 : 0 ≤ 1+R v := by linarith only [hv0R]
    have hl := mul_le_mul_of_nonneg_left h.2.1 hv1
    have hr := (mul_le_mul_of_nonneg_left h.2.2.2 hv0R).trans (R_mul_upper _ _)
    have hmul := R_mul_upper (unit+v) B.x1
    rw [R_add,R_unit] at hmul
    exact add_le_add (hl.trans hmul) hr

/-- The stage's rounded common and pair coefficients come from the same
rounded product of the derivative credit and the basic slope. -/
theorem stage_rates_sound {v q : ℤ} (hv : 0 ≤ v) (hq : 0 ≤ q) :
    let w := R (3*mul (unit+v) q)
    let p := R (2*mul v q)
    w - p = 3*R q+R (mul v q) ∧
      0 ≤ p ∧ p ≤ 2*R v*R q ∧ w ≤ 3*(1+R v)*R q := by
  have hSame : mul (unit+v) q = q+mul v q := by
    unfold mul
    rw [add_mul,mul_comm unit q,Int.mul_add_ediv_right _ _ unitPos.ne']
  have hlow := R_mul_lower v q
  have hp : 0 ≤ mul v q := Int.ediv_nonneg (Int.mul_nonneg hv hq) unitPos.le
  have hp' : 0 ≤ R (mul v q) := R_zero ▸ R_mono hp
  dsimp only
  rw [hSame,R_scale,R_scale,R_add]
  norm_num only [Int.cast_ofNat]
  refine ⟨by ring,?_,?_,?_⟩
  · linarith only [hp']
  · nlinarith only [hlow]
  · nlinarith only [hlow]


/-- A rectangle-valid length of available singleton dates for the jointly
credited pair. Its discounted mass fits on the initial segment. -/
theorem conditions_eligible_sound (B : Bounds) (g : Grid) {x y : ℝ}
    (h : B.has x y) (hx : 0 ≤ x) (hTotal : x+y ≤ 1) (hX1 : B.x1 ≤ unit) :
    let L := R (conditions B g).eligible
    0 ≤ L ∧ L ≤ 1-x-y ∧ SubadditiveProphet.r*Real.exp x*L ≤ max 0 (5/16-x) := by
  let avail := max 0 (unit-B.x1-B.y1)
  let q := max 0 (window-B.x1)
  let den := up rhi (exponential B.x1 true)
  let ell := min avail (divLo q den)
  have hArg : |value B.x1| ≤ 3 := by
    have hp : 0 ≤ R B.x1 := hx.trans h.2.1
    have h1 : R B.x1 ≤ 1 := by simpa only [R_unit] using R_mono hX1
    have hh : |R B.x1| ≤ 3 := by rw [abs_of_nonneg hp]; linarith only [h1]
    exact_mod_cast hh
  have hRexp : SubadditiveProphet.r*Real.exp x ≤ R den := by
    have hUp := (Real.exp_le_exp.mpr h.2.1).trans (exponential_sound B.x1 hArg).2
    have hrhi := (Real.exp_pos (-1)).le.trans r_upper
    exact (mul_le_mul r_upper hUp (Real.exp_pos _).le hrhi).trans (R_mul_upper _ _)
  have hDenR : 0 < R den := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le hRexp
  have hDen : 0 < den := by
    by_contra h'
    have hh := R_mono (le_of_not_gt h')
    rw [R_zero] at hh
    exact (not_le_of_gt hDenR) hh
  have hEll0 : 0 ≤ ell := le_min (le_max_left _ _)
    (Int.ediv_nonneg (Int.mul_nonneg (le_max_left _ _) unitPos.le) hDen.le)
  have hEll0R : 0 ≤ R ell := R_zero ▸ R_mono hEll0
  change 0 ≤ R ell ∧ R ell ≤ _ ∧ _ ≤ _
  refine ⟨hEll0R,?_,?_⟩
  · have hAvail := R_mono (min_le_left avail (divLo q den))
    refine hAvail.trans ?_
    unfold avail
    rw [R_mono.map_max,R_zero,R_sub,R_sub,R_unit]
    exact max_le (by linarith only [hTotal]) (by linarith only [h.2.1,h.2.2.2])
  · have hEll := (R_mono (min_le_right avail (divLo q den))).trans (R_div_lower q den hDen)
    have hFrac := (le_div_iff₀ hDenR).mp hEll
    have hWindow : R window = (5/16:ℝ) := by norm_num [R,value,window,unit]
    have hQ : R q ≤ max 0 (5/16-x) := by
      unfold q
      rw [R_mono.map_max,R_zero,R_sub,hWindow]
      exact max_le_max_left _ (sub_le_sub_left h.2.1 _)
    rw [mul_comm (SubadditiveProphet.r*Real.exp x)]
    exact ((mul_le_mul_of_nonneg_left hRexp hEll0R).trans hFrac).trans hQ


/-- A rectangle can be dropped if its lower corner is above the
physically possible overlap triangle. -/
theorem excluded_rectangle (B : Bounds) {x y : ℝ} (h : B.has x y)
    (hOut : unit < B.x0+B.y0) : 1 < x+y := by
  have hl := R_lt hOut
  rw [R_unit,R_add] at hl
  exact hl.trans_le (add_le_add h.1 h.2.2.1)

/-- The near rectangles are entirely inside the range where the
three-date selector rebate applies. -/
theorem near_rectangle (B : Bounds) (g : Grid) {x y : ℝ} (h : B.has x y)
    (hNear : (conditions B g).near = true) : 2*x+y ≤ 85/1000 ∧ x+y ≤ 50/1000 := by
  change decide (2*B.x1+B.y1 ≤ 85*unit/1000 ∧ B.x1+B.y1 ≤ 50*unit/1000) = true at hNear
  obtain ⟨ha,hb⟩ := of_decide_eq_true hNear
  have ha' := R_mono ha
  have hb' := R_mono hb
  rw [R_add,R_scale] at ha'
  rw [R_add] at hb'
  have hRound (n : ℤ) : R (n*unit/1000) ≤ (n:ℝ)/1000 := by
    refine (R_ediv_lower _ 1000 (by norm_num)).trans_eq ?_
    rw [R_scale,R_unit,mul_one]
    norm_num
  have ha'' := ha'.trans (hRound 85)
  have hb'' := hb'.trans (hRound 50)
  norm_num only [Int.cast_ofNat] at ha'' hb''
  exact ⟨by linarith only [ha'',h.2.1,h.2.2.2],by linarith only [hb'',h.2.1,h.2.2.2]⟩


private theorem exp_interval (a : ℤ) (hl : (-3:ℝ) ≤ R a) (hh : R a ≤ 3) :
    R (exponential a false) ≤ Real.exp (R a) ∧ Real.exp (R a) ≤ R (exponential a true) := by
  have h : |R a| ≤ (3:ℝ) := abs_le.mpr ⟨hl,hh⟩
  exact exponential_sound a (by exact_mod_cast h)

private theorem R_neg (a : ℤ) : R (-a) = -R a := by unfold R value; push_cast; ring

private theorem R_ceil_three (a : ℤ) : R a/3 ≤ R ((a+2)/3) := by
  have h := Int.lt_ediv_add_one_mul_self (a+2) (by norm_num : (0:ℤ)<3)
  have hInt : a ≤ ((a+2)/3)*3 := by omega
  have hReal : (a:ℝ) ≤ (((a+2)/3:ℤ):ℝ)*3 := by exact_mod_cast hInt
  simp only [R,value,Rat.cast_div,Rat.cast_intCast]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<3)).2 hReal)
    (by exact_mod_cast unitPos.le)

private theorem r_lower : R ThreeDyadic.r ≤ SubadditiveProphet.r := by
  have h : value (-unit) = -1 := by norm_num [value,unit]
  simpa only [ThreeDyadic.r,h,Rat.cast_neg,Rat.cast_one,SubadditiveProphet.r] using
    (exponential_sound (-unit) (by rw [h]; norm_num)).1

/-- All exponential factors used by the pair and unanimous actions are
enclosed throughout the entire rectangle. -/
structure SharedEnclosure (c : Conditions) (x y : ℝ) : Prop where
  jointFee : SubadditiveProphet.r^3*Real.exp (2*x+y) ≤ R c.fHi
  fullFirst : R c.first ≤ SubadditiveProphet.r^3*Real.exp (x+y/3)
  fullSecond : R c.second ≤ Real.exp (-x-2*y/3)
  pairThird : R c.thirdFactor ≤ Real.exp (-x)
  pairFee : SubadditiveProphet.r^2*Real.exp (x+y/3) ≤ R c.twoFee
  singleMerit : R c.merit ≤ SubadditiveProphet.r^3*Real.exp x
  basicGain : R c.e0 ≤ Real.exp x-1
  uniformGain : R c.S ≤ 3*(Real.exp (x+y/3)-1)

theorem shared_conditions_sound (B : Bounds) (g : Grid) {x y : ℝ} (h : B.has x y)
    (hX0 : 0 ≤ B.x0) (hY0 : 0 ≤ B.y0) (hX1 : B.x1 ≤ unit) (hY1 : B.y1 ≤ unit)
    (hTotal : x+y ≤ 1) : SharedEnclosure (conditions B g) x y := by
  let z := min (2*unit) (2*B.x1+B.y1)
  let t := B.x0+B.y0/3
  let t₂ := -B.x1-(2*B.y1+2)/3
  let tFee := -2*unit+B.x1+(B.y1+2)/3
  have hXL : 0 ≤ R B.x0 := R_zero ▸ R_mono hX0
  have hYL : 0 ≤ R B.y0 := R_zero ▸ R_mono hY0
  have hXU : R B.x1 ≤ 1 := by simpa only [R_unit] using R_mono hX1
  have hYU : R B.y1 ≤ 1 := by simpa only [R_unit] using R_mono hY1
  have hx := hXL.trans h.1
  have hy := hYL.trans h.2.2.1
  have hr : 0 ≤ SubadditiveProphet.r := (Real.exp_pos _).le
  have hlo : 0 ≤ R ThreeDyadic.r := Rat.cast_nonneg.mpr (by decide +kernel : (0:ℚ) ≤ value ThreeDyadic.r)
  have hhi := hr.trans r_upper
  have hr2Hi : SubadditiveProphet.r^2 ≤ R r2hi := by
    rw [pow_two]
    exact (mul_le_mul r_upper r_upper hr hhi).trans (R_mul_upper _ _)
  have hr3Hi : SubadditiveProphet.r^3 ≤ R r3hi := by
    rw [pow_succ]
    exact (mul_le_mul hr2Hi r_upper hr ((sq_nonneg _).trans hr2Hi)).trans (R_mul_upper _ _)
  have hr2Lo : R r2 ≤ SubadditiveProphet.r^2 := by
    rw [pow_two]
    exact (R_mul_lower _ _).trans (mul_le_mul r_lower r_lower hlo hr)
  have hr3Lo : R (mul r2 ThreeDyadic.r) ≤ SubadditiveProphet.r^3 := by
    rw [pow_succ]
    exact (R_mul_lower _ _).trans (mul_le_mul hr2Lo r_lower hlo (sq_nonneg _))
  have hz' : R z = min 2 (2*R B.x1+R B.y1) := by
    unfold z
    rw [R_mono.map_min,R_add,R_scale,R_scale,R_unit]
    norm_num
  have hz₀ : 0 ≤ 2*x+y := by linarith only [hx,hy]
  have hz : 2*x+y ≤ R z := by
    rw [hz']
    exact le_min (by linarith only [hTotal,hy]) (by linarith only [h.2.1,h.2.2.2])
  have hExpZ := exp_interval z (by linarith only [hz,hz₀])
    (by rw [hz']; exact (min_le_left _ _).trans (by norm_num))
  have hJoint : SubadditiveProphet.r^3*Real.exp (2*x+y) ≤ R (up r3hi (exponential z true)) :=
    (mul_le_mul hr3Hi ((Real.exp_le_exp.mpr hz).trans hExpZ.2) (Real.exp_pos _).le
      ((pow_nonneg hr _).trans hr3Hi)).trans (R_mul_upper _ _)
  have ht₀ : 0 ≤ R t := R_zero ▸ R_mono (add_nonneg hX0 (Int.ediv_nonneg hY0 (by norm_num)))
  have ht : R t ≤ x+y/3 := by
    unfold t
    rw [R_add]
    have hi := R_ediv_lower B.y0 3 (by norm_num)
    norm_num only [Int.cast_ofNat] at hi
    linarith only [hi,h.1,h.2.2.1]
  have hExpT := exp_interval t (by linarith only [ht₀]) (by linarith only [ht,hTotal,hy])
  have hLarge := R_ceil_three (2*B.y1)
  have h₂ (z : ℤ) : R ((z+2)/3) ≤ R z/3+R 2/3 := by
    have h' := R_ediv_lower (z+2) 3 (by norm_num)
    norm_num only [Int.cast_ofNat] at h'
    rw [R_add,add_div] at h'
    exact h'
  have h2Tiny : R 2/3 ≤ (1/3:ℝ) := by norm_num [R,value,unit]
  have ht₂ : R t₂ ≤ -x-2*y/3 := by
    unfold t₂
    rw [R_sub,R_neg]
    rw [R_scale] at hLarge
    norm_num only [Int.cast_ofNat] at hLarge
    linarith only [hLarge,h.2.1,h.2.2.2]
  have ht₂' : (-3:ℝ) ≤ R t₂ := by
    unfold t₂
    rw [R_sub,R_neg]
    have H := (h₂ (2*B.y1)).trans (add_le_add le_rfl h2Tiny)
    rw [R_scale] at H
    norm_num only [Int.cast_ofNat] at H
    linarith only [H,hXU,hYU]
  have hExpT₂ := (exp_interval t₂ ht₂' (by linarith only [ht₂,hx,hy])).1.trans (Real.exp_le_exp.mpr ht₂)
  have hExpX := exp_interval B.x0 (by linarith only [hXL]) (by linarith only [h.1,h.2.1,hXU])
  have hExpX' := hExpX.1.trans (Real.exp_le_exp.mpr h.1)
  have hThird := (exp_interval (-B.x1) (by rw [R_neg]; linarith only [hXU])
    (by rw [R_neg]; linarith only [h.2.1,hx])).1.trans (Real.exp_le_exp.mpr (by
      rw [R_neg]; linarith only [h.2.1] : R (-B.x1) ≤ -x))
  have htFee : -2+x+y/3 ≤ R tFee := by
    unfold tFee
    rw [R_add,R_add,R_scale,R_unit]
    norm_num only [Int.cast_neg,Int.cast_ofNat,mul_one]
    have hCeil := R_ceil_three B.y1
    linarith only [hCeil,h.2.1,h.2.2.2]
  have htFee' : R tFee ≤ 3 := by
    unfold tFee
    rw [R_add,R_add,R_scale,R_unit]
    norm_num only [Int.cast_neg,Int.cast_ofNat,mul_one]
    have H := (h₂ B.y1).trans (add_le_add le_rfl h2Tiny)
    linarith only [H,hXU,hYU]
  have hFee := (Real.exp_le_exp.mpr htFee).trans (exp_interval tFee
    (by linarith only [htFee,hx,hy]) htFee').2
  have hFee' : SubadditiveProphet.r^2*Real.exp (x+y/3) ≤ R (exponential tFee true) := by
    unfold SubadditiveProphet.r
    rw [← Real.exp_nat_mul,← Real.exp_add]
    norm_num only [Nat.cast_ofNat,neg_mul,one_mul]
    rwa [show -2+(x+y/3)=-2+x+y/3 by ring]
  constructor
  · exact hJoint
  · change R (exponential (-3*unit+B.x0+B.y0/3) false) ≤ _
    rw [show -3*unit+B.x0+B.y0/3=-3*unit+t by unfold t; ring]
    have hArg : R (-3*unit+t) = -3+R t := by
      rw [R_add,R_scale,R_unit]
      norm_num
    have he := (exp_interval (-3*unit+t) (by rw [hArg]; linarith only [ht₀])
      (by rw [hArg]; linarith only [ht,hTotal,hy])).1
    rw [hArg] at he
    rw [SubadditiveProphet.r,← Real.exp_nat_mul,← Real.exp_add]
    norm_num only [Nat.cast_ofNat,neg_mul,one_mul]
    exact he.trans (Real.exp_le_exp.mpr (add_le_add le_rfl ht))
  · exact hExpT₂
  · exact hThird
  · exact hFee'
  · change R (mul (mul r2 ThreeDyadic.r) (exponential B.x0 false)) ≤ _
    refine (R_mul_lower _ _).trans ?_
    by_cases h0 : 0 ≤ R (exponential B.x0 false)
    · exact mul_le_mul hr3Lo hExpX' h0 (pow_nonneg hr _)
    · have hm : 0 ≤ R (mul r2 ThreeDyadic.r) := R_zero ▸ R_mono (by decide +kernel)
      exact (mul_nonpos_of_nonneg_of_nonpos hm (le_of_not_ge h0)).trans
        (mul_nonneg (pow_nonneg hr _) (Real.exp_pos _).le)
  · change R (exponential B.x0 false-unit) ≤ _
    rw [R_sub,R_unit]
    exact sub_le_sub_right hExpX' _
  · change R (3*(exponential t false-unit)) ≤ _
    rw [R_scale,R_sub,R_unit]
    norm_num only [Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hExpT.1.trans (Real.exp_le_exp.mpr ht)) _) (by norm_num)


/-- Taking the positive part after rounding down gives a valid variance
saving. A lower residual rate and an upper maximum date cost are the
safe directions for the quotient. -/
theorem conditions_variance_sound (B : Bounds) (g : Grid) {dMax remainder : ℝ}
    (hD : 0 ≤ dMax) (hMax : dMax ≤ R g.maxLoss)
    (hResidual : 0 < (conditions B g).Rvar) (hRe : R (conditions B g).Rvar ≤ remainder) :
    R (conditions B g).varianceCoeff ≤ max 0 ((2-dMax/remainder)/3) := by
  let c := conditions B g
  let u := divHi g.maxLoss c.Rvar
  have hh := R_pos hResidual
  have hh' := hh.trans_le hRe
  have hRatio : dMax/remainder ≤ R g.maxLoss/R c.Rvar :=
    div_le_div₀ (hD.trans hMax) hMax hh hRe
  have hRound : R g.maxLoss/R c.Rvar ≤ R u := by
    simpa only [Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr
      (div_le_value_divHi g.maxLoss c.Rvar hResidual)
  change R (max 0 ((2*unit-u)/3)) ≤ _
  rw [R_mono.map_max,R_zero]
  apply max_le_max_left
  have hLower := R_ediv_lower (2*unit-u) 3 (by norm_num)
  rw [R_sub,R_scale,R_unit] at hLower
  norm_num only [Int.cast_ofNat,mul_one] at hLower
  exact hLower.trans (div_le_div_of_nonneg_right (sub_le_sub_left (hRatio.trans hRound) _) (by norm_num))

end SubadditiveProphet.Refined.ThreeScalarReplay
