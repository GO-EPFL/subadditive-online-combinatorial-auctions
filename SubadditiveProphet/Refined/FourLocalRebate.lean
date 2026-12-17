import SubadditiveProphet.Refined.FourPremiumFactor
import SubadditiveProphet.Refined.FourThirdRate
import SubadditiveProphet.Refined.TwoRebate
import SubadditiveProphet.Refined.Rebates

namespace SubadditiveProphet.Refined

noncomputable section

def fourDateFactor (early : Bool) : ℝ := if early then earlyFactor else 1

def fourPremiumFactor (early : Bool) : ℝ := if early then earlyPremiumFactor else 1

def fourPairMass (s σ l : ℝ) : ℝ :=
  r*Real.exp (-s)*(2-r*Real.exp σ+unanimousSlope*l)

private theorem cappedRebate_eq_middle {b m : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : b ≤ m) (hcap : m ≤ b*(2-b)) :
    cappedRebate b m = b^2*(1-b)+b*m := by
  have h₁ := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sub_nonneg.mpr hm)
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hcap)
  unfold cappedRebate
  rw [min_eq_left (show b^2*(1-b)+b*m ≤ b^2*(3-2*b) by nlinarith only [h₂])]
  exact min_eq_right (by nlinarith only [h₁])

private theorem cappedRebate_interpolation {b a m A t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : m = (1-t)*a+t*A) :
    (1-t)*cappedRebate b a+t*cappedRebate b A ≤ cappedRebate b m := by
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  unfold cappedRebate
  refine le_min ?_ (le_min ?_ ?_)
  · have h₁ := mul_le_mul_of_nonneg_left (cappedRebate_le_tangent b a) h₀
    have h₂ := mul_le_mul_of_nonneg_left (cappedRebate_le_tangent b A) ht
    change (1-t)*cappedRebate b a+t*cappedRebate b A ≤ _
    rw [hm]
    nlinarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_left (cappedRebate_le_middle b a) h₀
    have h₂ := mul_le_mul_of_nonneg_left (cappedRebate_le_middle b A) ht
    change (1-t)*cappedRebate b a+t*cappedRebate b A ≤ _
    rw [hm]
    nlinarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_left (cappedRebate_le_plateau b a) h₀
    have h₂ := mul_le_mul_of_nonneg_left (cappedRebate_le_plateau b A) ht
    change (1-t)*cappedRebate b a+t*cappedRebate b A ≤ _
    nlinarith only [h₁,h₂]

/-- Pair premium over the first rebate, retaining the stronger early-date
coefficient and the prefix premium. -/
theorem fourPair_nominal_rebate_lower {s σ l : ℝ} (early : Bool)
    (hs : 0 ≤ s) (hσ : σ ≤ 1) (hl : 0 ≤ l) (hls : l ≤ s) (hlσ : l ≤ σ) :
    let a := r*Real.exp (-s)
    let b := fourDateFactor early*a
    let R := r*Real.exp s
    R*(b*(2-b)*a)+unanimousSlope*r^3*Real.exp (-s)*l+
      r^3*fourPremiumFactor early*Real.exp (-s)*(1-r*Real.exp σ) ≤
      R*cappedRebate b (fourPairMass s σ l) := by
  dsimp only
  let a := r*Real.exp (-s)
  let v := fourDateFactor early
  let b := v*a
  let R := r*Real.exp s
  let w := 1-r*Real.exp σ
  let m := a*(1+w)
  let A := a*(1+c)
  let K := v*(1+(v-1)*(1-v*r)/c)
  have hr : 0 < r := Real.exp_pos _
  have hc : 0 < c := by unfold c; linarith only [r_coarse.2]
  have ha : 0 ≤ a := mul_nonneg hr.le (Real.exp_pos _).le
  have ha' : a ≤ r := mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hR : 0 ≤ R := mul_nonneg hr.le (Real.exp_pos _).le
  have hv : 1 ≤ v ∧ v ≤ 21/16 := by
    cases early <;> norm_num [v,fourDateFactor,earlyFactor,window]
  have hv₀ : 0 ≤ v := zero_le_one.trans hv.1
  have hab : a ≤ b := le_mul_of_one_le_left ha hv.1
  have hb : 0 ≤ b := ha.trans hab
  have hb' : b ≤ 1/2 := by
    have h₁ := (mul_le_mul_of_nonneg_left ha' hv₀).trans
      (mul_le_mul_of_nonneg_right hv.2 hr.le)
    change b ≤ (21/16)*r at h₁
    linarith only [h₁,r_coarse.2]
  have hb1 : b ≤ 1 := by linarith only [hb']
  have hσ₀ : 0 ≤ σ := hl.trans hlσ
  have hE : r ≤ r*Real.exp σ ∧ r*Real.exp σ ≤ 1 := by
    constructor
    · exact le_mul_of_one_le_right hr.le (Real.one_le_exp (by exact hσ₀))
    · change Real.exp (-1)*Real.exp σ ≤ 1
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith only [hσ])
  have hw : 0 ≤ w ∧ w ≤ c := ⟨sub_nonneg.mpr hE.2,sub_le_sub_left hE.1 _⟩
  have hAb : b ≤ A := by
    have hv' : v ≤ 1+c := by unfold c; linarith only [hv.2,r_coarse.2]
    exact mul_le_mul_of_nonneg_right hv' ha |>.trans_eq (by dsimp [A]; ring)
  have hAH : A ≤ b*(2-b) := by
    have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2-b-a by linarith only [hb',hab])
    have h' := mul_le_mul_of_nonneg_left
      (show 1+c ≤ 2-a by unfold c; linarith only [ha']) ha
    change A ≤ _
    dsimp [A] at h' ⊢
    nlinarith only [h,h']
  have hM : m ≤ A := mul_le_mul_of_nonneg_left (add_le_add_right hw.2 1) ha
  have hC := cappedRebate_interpolation (b := b) (a := a) (m := m) (A := A) (t := w/c)
    (div_nonneg hw.1 hc.le) ((div_le_one hc).mpr hw.2)
    (by dsimp [m,A]; field_simp; ring)
  rw [TwoBaseline.cappedRebate_at_small hb hb1 hab,
    cappedRebate_eq_middle hb hb1 hAb hAH] at hC
  have hCh : b*(2-b)*a+b*(1+(v-1)*(1-b)/c)*a*w ≤ cappedRebate b m := by
    have hEq : (1-w/c)*(b*(2-b)*a)+(w/c)*(b^2*(1-b)+b*A) =
        b*(2-b)*a+b*(1+(v-1)*(1-b)/c)*a*w := by
      dsimp [A,b]
      field_simp
      ring
    rw [hEq] at hC
    exact hC
  have hlin : a*(unanimousSlope*l) ≤ b*(2-b)-m := by
    have hroom : 0 ≤ thirdRoom v s σ l := by
      cases early
      · exact thirdRoom_late_nonneg hl hls hlσ
      · exact (by norm_num : (0:ℝ) ≤ 33/100).trans (thirdRoom_early hl hls hlσ)
    have hmul := mul_nonneg ha hroom
    unfold thirdRoom at hmul
    dsimp [b,m,w,a] at *
    linarith only [hmul,show
      (r*Real.exp (-s))*(2*v-v^2*r*Real.exp (-s)-2+r*Real.exp σ-unanimousSlope*l) =
      v*(r*Real.exp (-s))*(2-v*(r*Real.exp (-s))) -
        r*Real.exp (-s)*(1+(1-r*Real.exp σ))-r*Real.exp (-s)*(unanimousSlope*l) by ring]
  have hN : 0 ≤ a*(unanimousSlope*l) :=
    mul_nonneg ha (mul_nonneg (by norm_num [unanimousSlope]) hl)
  have hgain := cappedRebate_gain hb hb1 (hM.trans hAH) hN
  rw [min_eq_left hlin] at hgain
  have hmm : m+a*(unanimousSlope*l) = fourPairMass s σ l := by
    unfold fourPairMass
    dsimp [m,a,w]
    ring
  rw [hmm] at hgain
  have hscal : R*a^2 = r^3*Real.exp (-s) := by
    have he : Real.exp s*Real.exp (-s) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    dsimp [R,a]
    linear_combination (r^3*Real.exp (-s))*he
  have hkg : K ≤ v*(1+(v-1)*(1-b)/c) := by
    have h₁ : b ≤ v*r := mul_le_mul_of_nonneg_left ha' hv₀
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ 1) (sub_nonneg.mpr hv.1)) hc.le) 1) hv₀
  have hK : K = fourPremiumFactor early := by
    cases early <;> simp [K,v,fourDateFactor,fourPremiumFactor,earlyPremiumFactor,earlyFactor]
  have hpair := mul_le_mul_of_nonneg_right hkg (mul_nonneg (mul_nonneg hR (sq_nonneg a)) hw.1)
  have hpre := mul_le_mul_of_nonneg_right hv.1
    (mul_nonneg (mul_nonneg hR (sq_nonneg a)) (mul_nonneg (by norm_num [unanimousSlope] : 0 ≤ unanimousSlope) hl))
  have htot := mul_le_mul_of_nonneg_left hCh hR
  have htot' := mul_le_mul_of_nonneg_left hgain hR
  rw [← hK]
  change R*(b*(2-b)*a)+unanimousSlope*r^3*Real.exp (-s)*l+
    r^3*K*Real.exp (-s)*w ≤ R*cappedRebate b (fourPairMass s σ l)
  rw [show unanimousSlope*r^3*Real.exp (-s)*l = (r^3*Real.exp (-s))*(unanimousSlope*l) by ring,
      show r^3*K*Real.exp (-s)*w = (r^3*Real.exp (-s))*K*w by ring, ← hscal]
  dsimp [b] at htot htot' hpair hpre ⊢
  nlinarith only [htot,htot',hpair,hpre]

/-- On a singleton slot the third rival pays the certified bin rate in
addition to the rebate available from the chosen pair. -/
theorem fourThird_nominal_rebate_lower {z s σ l : ℝ} (early : Bool) (i : Fin 16)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (hls : l ≤ s) (hlσ : l ≤ σ) (hlz : l ≤ z)
    (hdate : if early then s ≤ window else window ≤ s)
    (hbin : i.val < 5 ↔ early = true)
    (ha : (i.val:ℝ)/16 ≤ s) (hb : s ≤ (i.val+1:ℝ)/16) :
    let a := r*Real.exp (-s)
    let b := fourDateFactor early*a
    let R := r*Real.exp s
    R*cappedRebate b (fourPairMass s σ l)+r^3*thirdRate z i ≤
      R*cappedRebate b (fourPairMass s σ l + a*thirdMass z) := by
  dsimp only
  let a := r*Real.exp (-s)
  let v := fourDateFactor early
  let b := v*a
  let R := r*Real.exp s
  let m := fourPairMass s σ l
  let n := a*thirdMass z
  let room := thirdRoom v s σ l
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hA : 0 ≤ a := mul_nonneg hr (Real.exp_pos _).le
  have hA' : a ≤ r := mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hR : 0 ≤ R := mul_nonneg hr (Real.exp_pos _).le
  have hv : 1 ≤ v ∧ v ≤ 21/16 := by
    cases early <;> norm_num [v,fourDateFactor,earlyFactor,window]
  have hv₀ : 0 ≤ v := zero_le_one.trans hv.1
  have hB : 0 ≤ b := mul_nonneg hv₀ hA
  have hB' : b ≤ 1 := by
    have h := (mul_le_mul_of_nonneg_left hA' hv₀).trans (mul_le_mul_of_nonneg_right hv.2 hr)
    change b ≤ (21/16)*r at h
    linarith only [h,r_coarse.2]
  have hroom : b*(2-b)-m = a*room := by
    dsimp [b,m,fourPairMass,room,thirdRoom,a]
    ring
  have hbin' : thirdRate z i ≤ Real.exp (-s)*min (thirdMass z) room := by
    cases early
    · have hi : ¬ i.val < 5 := by simpa using hbin
      exact thirdRate_late_lower hi (by simpa using hdate) ha hb hl hls hlσ hlz
    · exact thirdRate_early_lower (hbin.mpr rfl) (by simpa using hdate) hl hls hlσ
  have hmin : 0 ≤ min (thirdMass z) room := by
    have h := (thirdRate_nonneg z i).trans hbin'
    by_contra! h'
    exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (Real.exp_pos _) h')
  have hroom' : 0 ≤ room := hmin.trans (min_le_right _ _)
  have hMass : m ≤ b*(2-b) := by linarith only [hroom,mul_nonneg hA hroom']
  have hN : 0 ≤ n := mul_nonneg hA (sq_nonneg _)
  have hg := cappedRebate_gain hB hB' hMass hN
  rw [hroom,show min n (a*room) = a*min (thirdMass z) room from
    (mul_min_of_nonneg _ _ hA).symm] at hg
  have hpow : R*b*a = v*r^3*Real.exp (-s) := by
    have he : Real.exp s*Real.exp (-s) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    dsimp [R,b,a]
    linear_combination (v*r^3*Real.exp (-s))*he
  have hbnd := mul_le_mul_of_nonneg_left hbin' (pow_nonneg hr 3)
  have hco := mul_le_mul_of_nonneg_right hv.1
    (mul_nonneg (mul_nonneg (pow_nonneg hr 3) (Real.exp_pos (-s)).le) hmin)
  have hpay := mul_le_mul_of_nonneg_left hg hR
  change R*cappedRebate b m+r^3*thirdRate z i ≤ R*cappedRebate b (m+n)
  linarith only [hpay,hco,hbnd,
    show R*(cappedRebate b m+b*(a*min (thirdMass z) room)) =
      R*cappedRebate b m+v*r^3*Real.exp (-s)*min (thirdMass z) room by
      rw [← hpow]; ring]

end
end SubadditiveProphet.Refined
