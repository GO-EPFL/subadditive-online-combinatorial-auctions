import SubadditiveProphet.Budgets.Interval
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The many-record scalar budgets, including the high-overlap five-record case. -/
namespace SubadditiveProphet.Budgets
open Interval Box
noncomputable section

def jMax : ℝ := r^3*c/8

theorem jMax_eq :
    max (r^3*c/2/4) ((r^3*c/2)*earlyExp*(1-earlyExp)+boost) = jMax := by
  have hr : 0 ≤ r := (show 0 < r from Real.exp_pos _).le
  have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
  have he := earlyExp_coarse
  have hprod : earlyExp*(1-earlyExp) ≤ 5/36 := by
    nlinarith only [mul_nonneg (show 0 ≤ earlyExp-5/6 by linarith [he.1])
      (show 0 ≤ earlyExp-1/6 by linarith [he.1])]
  rw [max_eq_left]
  · unfold jMax
    ring
  · unfold boost
    nlinarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg (pow_nonneg hr 3) hc),
      mul_nonneg (pow_nonneg hr 3) hc]

def baseBudget (u : ℝ) : ℝ :=
  U-c+2*r^3*(u-r)-r^4*(u^2-r^2)/2+H+jMax*Real.log u

def harrisHitBound (t u : ℝ) : ℝ :=
  1-u+(u-r)/(u+(t-1)*r)*(G-1+u)

def chordQuadratic : ℝ := r^4/2

def chordLinear : ℝ := (17/8)*r^3

def chordConstant : ℝ := U-c-2*r^4+r^6/2+H-r^3/8

def baseChord (u : ℝ) : ℝ := chordConstant+chordLinear*u-chordQuadratic*u^2

private theorem r_pos : 0 < r := Real.exp_pos _

private theorem r_lt_one : r < 1 := by linarith [r_coarse.2]

private theorem c_pos : 0 < c := sub_pos.mpr r_lt_one

private theorem log_chord {u : ℝ} (h₁ : r ≤ u) (h₂ : u ≤ 1) :
    (u-1)/c ≤ Real.log u := by
  set a := (1-u)/c
  set d := (u-r)/c
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂) c_pos.le
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr h₁) c_pos.le
  have had : a+d=1 := by
    dsimp [a,d]
    rw [← add_div,show 1-u+(u-r)=c by unfold c; ring,div_self c_pos.ne']
  have hu : a*r+d*1=u := by
    dsimp [a,d]
    field_simp [c_pos.ne']
    unfold c
    ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 r_pos (show (0:ℝ)<1 by norm_num) ha hd had
  have hlog : Real.log r = -1 := by unfold r; exact Real.log_exp _
  simp only [smul_eq_mul,hu,hlog,Real.log_one,mul_zero,add_zero] at h
  calc
    _ = a * (-1) := by dsimp [a]; ring
    _ ≤ _ := h

theorem baseChord_le_baseBudget {u : ℝ} (h₁ : r ≤ u) (h₂ : u ≤ 1) :
    baseChord u ≤ baseBudget u := by
  have hj : 0 ≤ jMax := div_nonneg (mul_nonneg (pow_nonneg r_pos.le _) c_pos.le) (by norm_num)
  have h := mul_le_mul_of_nonneg_left (log_chord h₁ h₂) hj
  unfold baseChord chordConstant chordLinear chordQuadratic baseBudget
  have he : jMax*((u-1)/c) = r^3*(u-1)/8 := by
    unfold jMax
    field_simp [c_pos.ne']
  rw [he] at h
  linarith only [h, show
    U-c-2*r^4+r^6/2+H-r^3/8+17/8*r^3*u-r^4/2*u^2 =
      U-c+2*r^3*(u-r)-r^4*(u^2-r^2)/2+H+r^3*(u-1)/8 by ring]

private theorem baseChord_mono {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 1) :
    baseChord u ≤ baseChord v := by
  have ha : 0 ≤ chordQuadratic := by unfold chordQuadratic; positivity
  have hn : 2 * chordQuadratic ≤ chordLinear := by
    unfold chordQuadratic chordLinear
    nlinarith only [mul_nonneg (pow_nonneg r_pos.le 3) (show 0 ≤ 17/8-r by linarith [r_lt_one])]
  have hl := mul_le_mul_of_nonneg_left (show u+v ≤ 2 by linarith) ha
  have hm : 0 ≤ chordLinear-chordQuadratic*(u+v) := by linarith
  unfold baseChord
  nlinarith only [mul_nonneg (sub_nonneg.mpr huv) hm]

def rI : Box := ⟨367879441/10^9,367879442/10^9⟩

private def eI : Box := ⟨833601340/10^9,833601341/10^9⟩

theorem r_in : rI.Contains r := by
  have h := contains_expPoint (-1) 16 (by decide) (by norm_num)
  simpa only [r,Rat.cast_neg,Rat.cast_one] using
    (h.weaken (J := rI) (by decide +kernel) (by decide +kernel))

private theorem e_in : eI.Contains earlyExp := by
  have h := contains_expPoint (-(91/500)) 16 (by decide) (by norm_num)
  simpa only [earlyExp,T,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat] using
    (h.weaken (J := eI) (by decide +kernel) (by decide +kernel))

def cI : Box := (pt 1).sub rI
private def boostI : Box :=
  ((((pt (7/25)).mul (rI.pow 3)).mul cI).mul eI).mul ((pt 1).sub eI)
def hI : Box := ((((rI.pow 3).mul (cI.pow 3)).mul (pt (1/4)))).add (boostI.mul (pt (91/500)))
private def zI : Box :=
  (((pt 2).mul (rI.pow 3)).mul cI).sub (((rI.pow 4).mul ((pt 1).sub (rI.pow 2))).mul (pt (1/2)))
private def bI : Box := rI.mul (cI.pow 2)
private def dbarI : Box := (rI.pow 3).mul (cI.pow 2)
def uI : Box :=
  ((((cI.add bI).sub zI).sub ((pt 3).mul dbarI)).sub ((pt 4).mul hI)).sub (pt (22/10^7))
def gI : Box :=
  ((((pt 2).mul bI).add (cI.pow 2)).sub ((pt 6).mul dbarI)).sub
    (((pt 6).mul hI).add (pt (44/10^7)))

theorem c_in : cI.Contains c := by
  simpa only [cI,c,Rat.cast_one] using (contains_pt 1).sub r_in

private theorem boost_in : boostI.Contains boost := by
  simpa only [boostI,boost,Rat.cast_ofNat,Rat.cast_one,Rat.cast_div] using
    (((((contains_pt (7/25)).mul (r_in.pow 3)).mul c_in).mul e_in)).mul ((contains_pt 1).sub e_in)

theorem h_in : hI.Contains H := by
  simpa [hI,H,T,div_eq_mul_inv] using
    (((r_in.pow 3).mul (c_in.pow 3)).mul (contains_pt (1/4))).add (boost_in.mul (contains_pt (91/500)))

private theorem z_in : zI.Contains Z := by
  simpa [zI,Z,div_eq_mul_inv] using
    (((contains_pt 2).mul (r_in.pow 3)).mul c_in).sub
      (((r_in.pow 4).mul ((contains_pt 1).sub (r_in.pow 2))).mul (contains_pt (1/2)))

private theorem b_in : bI.Contains b := r_in.mul (c_in.pow 2)
private theorem dbar_in : dbarI.Contains dbar := (r_in.pow 3).mul (c_in.pow 2)

theorem u_in : uI.Contains U := by
  have hb : ((22/10^7:ℚ):ℝ) = beta := by norm_num [beta]
  have ht : (pt (22/10^7)).Contains beta := hb ▸ contains_pt _
  simpa only [uI,U,Rat.cast_ofNat] using
    ((((c_in.add b_in).sub z_in).sub ((contains_pt 3).mul dbar_in)).sub
      ((contains_pt 4).mul h_in)).sub ht

theorem g_in : gI.Contains G := by
  have h :=
    ((((contains_pt 2).mul b_in).add (c_in.pow 2)).sub ((contains_pt 6).mul dbar_in)).sub
      (((contains_pt 6).mul h_in).add (contains_pt (44/10^7)))
  have hg : G = 2*b+c^2-6*dbar-(6*H+((44/10^7:ℚ):ℝ)) := by
    norm_num [G,beta]
    ring
  rw [hg]
  simpa only [gI,Rat.cast_ofNat] using h

def jMaxI : Box := ((rI.pow 3).mul cI).mul (pt (1/8))

theorem jMax_in : jMaxI.Contains jMax := by
  simpa [jMaxI,jMax,div_eq_mul_inv] using
    ((r_in.pow 3).mul c_in).mul (contains_pt (1/8))

private def chordLinearI : Box := (pt (17/8)).mul (rI.pow 3)
private def chordQuadraticI : Box := (rI.pow 4).mul (pt (1/2))
private def chordConstantI : Box :=
  (((((uI.sub cI).sub ((pt 2).mul (rI.pow 4))).add ((rI.pow 6).mul (pt (1/2)))).add hI)).sub
    ((rI.pow 3).mul (pt (1/8)))

private theorem chordLinear_in : chordLinearI.Contains chordLinear := by
  simpa only [chordLinearI,chordLinear,Rat.cast_ofNat,Rat.cast_div] using
    (contains_pt (17/8)).mul (r_in.pow 3)

private theorem chordQuadratic_in : chordQuadraticI.Contains chordQuadratic := by
  simpa [chordQuadraticI,chordQuadratic,div_eq_mul_inv] using
    (r_in.pow 4).mul (contains_pt (1/2))

private theorem chordConstant_in : chordConstantI.Contains chordConstant := by
  simpa [chordConstantI,chordConstant,div_eq_mul_inv] using
    (((((u_in.sub c_in).sub ((contains_pt 2).mul (r_in.pow 4))).add
      ((r_in.pow 6).mul (contains_pt (1/2)))).add h_in)).sub ((r_in.pow 3).mul (contains_pt (1/8)))

private def baseChordI (x : Box) : Box :=
  (chordConstantI.add (chordLinearI.mul x)).sub (chordQuadraticI.mul (x.pow 2))

private theorem baseChord_in {I : Box} {x : ℝ} (h : I.Contains x) :
    (baseChordI I).Contains (baseChord x) :=
  (chordConstant_in.add (chordLinear_in.mul h)).sub (chordQuadratic_in.mul (h.pow 2))

private def polynomial (t u : ℝ) : ℝ := baseChord u*(u+(t-1)*r)-r*(u+G-1)

private def polynomialI (t u : Box) : Box :=
  ((baseChordI u).mul (u.add ((t.sub (pt 1)).mul rI))).sub (rI.mul ((u.add gI).sub (pt 1)))

private theorem polynomial_in {T U : Box} {t u : ℝ} (ht : T.Contains t) (hu : U.Contains u) :
    (polynomialI T U).Contains (polynomial t u) := by
  simpa only [polynomialI,polynomial,Rat.cast_one] using
    ((baseChord_in hu).mul (hu.add ((ht.sub (contains_pt 1)).mul r_in))).sub
      (r_in.mul ((hu.add g_in).sub (contains_pt 1)))

private def coeff₂ : ℝ := chordLinear-6*r*chordQuadratic
private def coeff₁ : ℝ := chordConstant+6*r*chordLinear-r

private def coeff₂I : Box := chordLinearI.sub (((pt 6).mul rI).mul chordQuadraticI)
private def coeff₁I : Box := (chordConstantI.add (((pt 6).mul rI).mul chordLinearI)).sub rI

private theorem coeff₂_in : coeff₂I.Contains coeff₂ := by
  simpa only [coeff₂I,coeff₂,Rat.cast_ofNat] using
    chordLinear_in.sub (((contains_pt 6).mul r_in).mul chordQuadratic_in)

private theorem coeff₁_in : coeff₁I.Contains coeff₁ := by
  simpa only [coeff₁I,coeff₁,Rat.cast_ofNat] using
    (chordConstant_in.add (((contains_pt 6).mul r_in).mul chordLinear_in)).sub r_in

private theorem coefficient_quadratic : 3*chordQuadratic ≤ coeff₂ := by
  have h := coeff₂_in.sub ((contains_pt 3).mul chordQuadratic_in)
  have hp := h.pos (by decide +kernel)
  norm_num at hp
  linarith

private theorem endpoint_negative : coeff₁+2*coeff₂-3*chordQuadratic ≤ 0 := by
  have h := (coeff₁_in.add ((contains_pt 2).mul coeff₂_in)).sub ((contains_pt 3).mul chordQuadratic_in)
  have hn := h.neg_of_hi (by decide +kernel)
  norm_num at hn
  linarith

private theorem polynomial_antitone {t u v : ℝ} (ht : t ≤ 7) (huv : u ≤ v) (hv : v ≤ 1) :
    polynomial t v ≤ polynomial t u := by
  have hu : u ≤ 1 := huv.trans hv
  have hg : 0 ≤ 2-u-v := by linarith
  have hsq : 3-u^2-u*v-v^2 ≤ 3*(2-u-v) := by
    nlinarith only [sq_nonneg (1-u),sq_nonneg (1-v),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have ha : 0 ≤ chordQuadratic := by unfold chordQuadratic; positivity
  have hpoly : coeff₁+coeff₂*(u+v)-chordQuadratic*(u^2+u*v+v^2) ≤ 0 := by
    nlinarith only [endpoint_negative,mul_le_mul_of_nonneg_left hsq ha,
      mul_nonneg (sub_nonneg.mpr coefficient_quadratic) hg]
  have h7 : polynomial 7 v-polynomial 7 u ≤ 0 := by
    rw [show polynomial 7 v-polynomial 7 u =
      (v-u)*(coeff₁+coeff₂*(u+v)-chordQuadratic*(u^2+u*v+v^2)) by
        unfold polynomial baseChord coeff₁ coeff₂
        ring]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr huv) hpoly
  have hc : 0 ≤ (7-t)*r*(baseChord v-baseChord u) := by
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) r_pos.le)
      (sub_nonneg.mpr (baseChord_mono huv hv))
  rw [← sub_nonpos]
  rw [show polynomial t v-polynomial t u =
    polynomial 7 v-polynomial 7 u-(7-t)*r*(baseChord v-baseChord u) by unfold polynomial; ring]
  linarith

private theorem polynomial_positive_five : 0 < polynomial 5 (41/50) := by
  simpa only [Rat.cast_ofNat,Rat.cast_div] using
    (polynomial_in (contains_pt 5) (contains_pt (41/50))).pos (by decide +kernel)

private theorem polynomial_positive_six : 0 < polynomial 6 1 := by
  simpa only [Rat.cast_ofNat,Rat.cast_one] using
    (polynomial_in (contains_pt 6) (contains_pt 1)).pos (by decide +kernel)

private theorem polynomial_positive_seven : 0 < polynomial 7 1 := by
  simpa only [Rat.cast_ofNat,Rat.cast_one] using
    (polynomial_in (contains_pt 7) (contains_pt 1)).pos (by decide +kernel)

private theorem exp_neg_fifth_lt : Real.exp (-(1/5)) < (41/50 : ℝ) := by
  have h := contains_expPoint (-(1/5)) 10 (by decide) (by norm_num)
  have hnum : ((expPoint (-(1/5)) 10).hi : ℝ) < ((41/50 : ℚ) : ℝ) :=
    Rat.cast_lt.2 (by decide +kernel)
  simpa only [Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,Rat.cast_div] using h.2.trans_lt hnum

private theorem exp_neg_mem {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    r ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 := by
  exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_one_iff.2 (by linarith)⟩

private theorem harris_budget_of_polynomial {t u : ℝ} (ht : 1 ≤ t) (hu : r ≤ u)
    (hu₁ : u ≤ 1) (h : 0 < polynomial t u) : G < t*baseBudget u+harrisHitBound t u := by
  have hp : 0 < u+(t-1)*r := add_pos_of_pos_of_nonneg (r_pos.trans_le hu)
    (mul_nonneg (sub_nonneg.mpr ht) r_pos.le)
  have hn : r*(u+G-1)/(u+(t-1)*r) < baseChord u := by
    apply (div_lt_iff₀ hp).2
    exact sub_pos.mp h
  have hbase := hn.trans_le (baseChord_le_baseBudget hu hu₁)
  have hm := mul_lt_mul_of_pos_left hbase (show 0 < t by linarith)
  have he : harrisHitBound t u = G-t*(r*(u+G-1)/(u+(t-1)*r)) := by
    unfold harrisHitBound
    let q := u+(t-1)*r
    change 1-u+(u-r)/q*(G-1+u) = G-t*(r*(u+G-1)/q)
    have hq : q ≠ 0 := hp.ne'
    calc
      _ = ((1-u)*q+(u-r)*(G-1+u))/q := by
        rw [add_div,mul_div_cancel_right₀ _ hq,div_mul_eq_mul_div]
      _ = (G*q-t*(r*(u+G-1)))/q := by congr 1; dsimp [q]; ring
      _ = _ := by rw [sub_div,mul_div_cancel_right₀ _ hq,mul_div_assoc]
  rw [he]
  linarith

theorem harris_budget_five_large {x : ℝ} (hx₁ : 1/5 ≤ x) (hx₂ : x ≤ 1) :
    G < 5*baseBudget (Real.exp (-x))+harrisHitBound 5 (Real.exp (-x)) := by
  obtain ⟨h₁,h₂⟩ := exp_neg_mem (by linarith) hx₂
  have hx : Real.exp (-x) ≤ (41/50:ℝ) :=
    (Real.exp_le_exp.2 (by linarith : -x ≤ -(1/5))).trans exp_neg_fifth_lt.le
  exact harris_budget_of_polynomial (by norm_num) h₁ h₂
    (polynomial_positive_five.trans_le (polynomial_antitone (by norm_num) hx (by norm_num)))

theorem harris_budget_six {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    G < 6*baseBudget (Real.exp (-x))+harrisHitBound 6 (Real.exp (-x)) := by
  obtain ⟨h₁,h₂⟩ := exp_neg_mem hx₁ hx₂
  exact harris_budget_of_polynomial (by norm_num) h₁ h₂
    (polynomial_positive_six.trans_le (polynomial_antitone (by norm_num) h₂ le_rfl))

theorem harris_budget_seven {x : ℝ} (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    G < 7*baseBudget (Real.exp (-x))+harrisHitBound 7 (Real.exp (-x)) := by
  obtain ⟨h₁,h₂⟩ := exp_neg_mem hx₁ hx₂
  exact harris_budget_of_polynomial (by norm_num) h₁ h₂
    (polynomial_positive_seven.trans_le (polynomial_antitone (by norm_num) h₂ le_rfl))

private theorem baseChord_r_pos : 0 < baseChord r :=
  (baseChord_in r_in).pos (by decide +kernel)

theorem baseBudget_pos {u : ℝ} (hu : r ≤ u) (hu' : u ≤ 1) : 0 < baseBudget u :=
  (baseChord_r_pos.trans_le (baseChord_mono hu hu')).trans_le (baseChord_le_baseBudget hu hu')

private theorem eight_endpoint {u : ℝ} {I : Box} (h : I.Contains u)
    (hlo : 0 < ((((pt 8).mul (baseChordI I)).add ((pt 1).sub I)).sub gI).lo) :
    G < 8*baseChord u+1-u := by
  have hp := ((((contains_pt 8).mul (baseChord_in h)).add ((contains_pt 1).sub h)).sub g_in).pos hlo
  push_cast at hp
  linarith

theorem unanimous_budget_ge_eight {t x : ℝ} (ht : 8 ≤ t) (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1) :
    G < t*baseBudget (Real.exp (-x))+1-Real.exp (-x) := by
  let u := Real.exp (-x)
  obtain ⟨h₁,h₂⟩ := exp_neg_mem hx₁ hx₂
  have he₁ := eight_endpoint r_in (by decide +kernel)
  have he₂ := eight_endpoint (contains_pt 1) (by decide +kernel)
  push_cast at he₂
  let a := (1-u)/c
  let d := (u-r)/c
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₂) c_pos.le
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr h₁) c_pos.le
  have had : a+d=1 := by
    dsimp [a,d]
    rw [← add_div,show 1-u+(u-r)=c by unfold c; ring,div_self c_pos.ne']
  have hblend : G < a*(8*baseChord r+1-r)+d*(8*baseChord 1+1-1) := by
    have ha' : 0 < 8*baseChord r+1-r-G := sub_pos.mpr he₁
    have hd' : 0 < 8*baseChord 1+1-1-G := by linarith
    have h : 0 < a*(8*baseChord r+1-r-G)+d*(8*baseChord 1+1-1-G) := by
      by_cases h : a=0
      · have hd₁ : d=1 := by linarith
        simpa [h,hd₁] using hd'
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) ha')
          (mul_nonneg hd hd'.le)
    nlinarith only [h,congrArg (fun s : ℝ => s*G) had]
  have hch : a*(8*baseChord r+1-r)+d*(8*baseChord 1+1-1) ≤ 8*baseChord u+1-u := by
    have haQ : 0 ≤ chordQuadratic := by unfold chordQuadratic; positivity
    have he : 8*baseChord u+1-u-(a*(8*baseChord r+1-r)+d*(8*baseChord 1+1-1)) =
        8*chordQuadratic*(u-r)*(1-u) := by
      unfold baseChord
      dsimp [a,d]
      field_simp [c_pos.ne']
      unfold c
      ring
    rw [← sub_nonneg,he]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) haQ) (sub_nonneg.mpr h₁))
      (sub_nonneg.mpr h₂)
  have hmain := hblend.trans_le hch
  have hV := baseChord_le_baseBudget h₁ h₂
  have htV := mul_nonneg (sub_nonneg.mpr ht) (baseBudget_pos h₁ h₂).le
  nlinarith only [hmain,hV,htV]

end
end SubadditiveProphet.Budgets
