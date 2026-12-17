import SubadditiveProphet.Refined.FiveExp
import SubadditiveProphet.Refined.Harris

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval Box

noncomputable section

def earlyWeight : ℝ := earlyFactor*(1+window*(1-earlyFactor*r)/c)

def extraPremium (x z s m : ℝ) : ℝ :=
  let u := Real.exp (-x)
  let uz := Real.exp (-x-z)
  let eligible := u-r + 4*max 0 (uz-r) +
    (earlyWeight-1)*(max 0 (u-earlySurvival)+4*max 0 (uz-earlySurvival))
  let better := 2*max 0 (max (s-3*m+2*x) (s-x-z)) + 3*max 0 (1-2*m+x)
  eligible*r^3*(1-r*Real.exp s) + r^5*better*(Real.exp s-Real.exp m)

def pairJoint (q x h : ℝ) : ℝ := (1-q)^2+q^2*(Real.exp (h-x)-1)

def residualHitLower (x z s m : ℝ) : ℝ :=
  let u := Real.exp (-x)
  let q := r/u
  let v := 1-q
  let paired := v*pairJoint q x s*pairJoint q x m
  let shared := 1-Real.exp (-z)-5*q*(1-Real.exp (-z/5))
  max (nearHitLower 5 x) (1-u+u*max paired shared)

def budget (x z s m : ℝ) : ℝ := 5*unanimousBase x+extraPremium x z s m+residualHitLower x z s m

structure DomainBox where
  x : Box
  z : Box
  sigma : Box
  outside : Box

def DomainBox.Contains (B : DomainBox) (x z s m : ℝ) : Prop :=
  B.x.Contains x ∧ B.z.Contains z ∧ B.sigma.Contains s ∧ B.outside.Contains m

private def scale (a : ℚ) (X : Box) : Box := (pt a).mul X
private theorem scale_sound {a : ℚ} {X : Box} {x : ℝ} (h : X.Contains x) :
    (scale a X).Contains ((a:ℝ)*x) := (contains_pt a).mul h

private theorem one_sound : (pt 1).Contains (1:ℝ) := by simpa using contains_pt 1
private theorem zero_sound : (pt 0).Contains (0:ℝ) := by simpa using contains_pt 0

private def weightBox : Box :=
  (pt (21/16)).mul ((pt 1).add
    (((pt (5/16)).mul ((pt 1).sub ((pt (21/16)).mul rBox))).div cBox))

private theorem weight_sound : weightBox.Contains earlyWeight := by
  have hc : 0 < cBox.lo := by decide +kernel
  have h := (contains_pt (21/16)).mul
    (one_sound.add (((contains_pt (5/16)).mul
      (one_sound.sub ((contains_pt (21/16)).mul r_enclosed))).div c_enclosed hc))
  have hv : earlyFactor = (21/16:ℝ) := by norm_num [earlyFactor,window]
  simpa [weightBox,earlyWeight,hv,window] using h

private def premiumBox (B : DomainBox) : Box :=
  let u := B.x.neg.fiveExp
  let uz := (B.x.neg.sub B.z).fiveExp
  let eligible := (((u.sub rBox).add (scale 4 ((pt 0).maximum (uz.sub rBox)))).add
    ((weightBox.sub (pt 1)).mul (((pt 0).maximum (u.sub eBox)).add (scale 4 ((pt 0).maximum (uz.sub eBox))))))
  let better := (scale 2 ((pt 0).maximum (((B.sigma.sub (scale 3 B.outside)).add (scale 2 B.x)).maximum
    ((B.sigma.sub B.x).sub B.z)))).add (scale 3 ((pt 0).maximum (((pt 1).sub (scale 2 B.outside)).add B.x)))
  ((eligible.mul (rBox.pow 3)).mul ((pt 1).sub (rBox.mul B.sigma.fiveExp))).add
    (((rBox.pow 5).mul better).mul (B.sigma.fiveExp.sub B.outside.fiveExp))

private theorem premium_sound {B : DomainBox} {x z s m : ℝ} (h : B.Contains x z s m) :
    (premiumBox B).Contains (extraPremium x z s m) := by
  obtain ⟨hx,hz,hs,hm⟩ := h
  have hu := hx.neg.fiveExp
  have huz := (hx.neg.sub hz).fiveExp
  have hEligible := (((hu.sub r_enclosed).add (scale_sound (a := 4) (zero_sound.maximum (huz.sub r_enclosed)))).add
    ((weight_sound.sub one_sound).mul ((zero_sound.maximum (hu.sub early_survival_enclosed)).add
      (scale_sound (a := 4) (zero_sound.maximum (huz.sub early_survival_enclosed))))))
  have hBetter := (scale_sound (a := 2) (zero_sound.maximum
    (((hs.sub (scale_sound (a := 3) hm)).add (scale_sound (a := 2) hx)).maximum
      ((hs.sub hx).sub hz)))).add (scale_sound (a := 3) (zero_sound.maximum
        ((one_sound.sub (scale_sound (a := 2) hm)).add hx)))
  have hSum := ((hEligible.mul (r_enclosed.pow 3)).mul (one_sound.sub (r_enclosed.mul hs.fiveExp))).add
    (((r_enclosed.pow 5).mul hBetter).mul (hs.fiveExp.sub hm.fiveExp))
  simpa [premiumBox,extraPremium,scale] using hSum

private def quotientBox (B : DomainBox) : Box := rBox.div B.x.neg.fiveExp

private def jointBox (Q X H : Box) : Box :=
  (((pt 1).sub Q).pow 2).add ((Q.pow 2).mul ((H.sub X).fiveExp.sub (pt 1)))

private theorem joint_sound {Q X H : Box} {q x h : ℝ}
    (hq : Q.Contains q) (hx : X.Contains x) (hh : H.Contains h) :
    (jointBox Q X H).Contains (pairJoint q x h) :=
  ((one_sound.sub hq).pow 2).add ((hq.pow 2).mul ((hh.sub hx).fiveExp.sub one_sound))

private def baseBox (B : DomainBox) (early : Bool) : Box :=
  let u := B.x.neg.fiveExp
  let tail := if early then (basicIntegralBox (pt (21/16)) u eBox).add (basicIntegralBox (pt 1) eBox rBox)
    else basicIntegralBox (pt 1) u rBox
  ((baseOpeningBox.sub cBox).add tail).add ((((pt (13/20)).mul (rBox.pow 3)).mul (u.sub rBox)).mul B.x)

def harrisDenom (B : DomainBox) : Box := B.x.neg.fiveExp.add (scale 4 rBox)

private def hitBox (B : DomainBox) : Box :=
  let u := B.x.neg.fiveExp
  let q := quotientBox B
  let v := (pt 1).sub q
  let paired := (v.mul (jointBox q B.x B.sigma)).mul (jointBox q B.x B.outside)
  let shared := (((pt 1).sub B.z.neg.fiveExp)).sub
    ((scale 5 q).mul ((pt 1).sub ((scale (-1/5) B.z).fiveExp)))
  let harris := ((pt 1).sub u).add (((u.sub rBox).div (harrisDenom B)).mul
      ((baseCoverBox.sub (pt 1)).add u))
  harris.maximum (((pt 1).sub u).add (u.mul (paired.maximum shared)))

private theorem base_sound {B : DomainBox} {x z s m : ℝ} (h : B.Contains x z s m)
    (early : Bool) (hside : if early then x ≤ window else window ≤ x) :
    (baseBox B early).Contains (unanimousBase x) := by
  have hu := h.1.neg.fiveExp
  have hFactor : (pt (21/16)).Contains earlyFactor := by norm_num [Box.Contains,pt,earlyFactor,window]
  have hTail : (if early then (basicIntegralBox (pt (21/16)) B.x.neg.fiveExp eBox).add
      (basicIntegralBox (pt 1) eBox rBox) else basicIntegralBox (pt 1) B.x.neg.fiveExp rBox).Contains
      (largeRecordBase (Real.exp (-x))-(baseOpening-c)) := by
    unfold largeRecordBase
    cases early
    · have he : Real.exp (-x) ≤ earlySurvival := Real.exp_le_exp.mpr (neg_le_neg hside)
      simpa only [Bool.false_eq_true,if_false,if_pos he,add_sub_cancel_left] using
        basic_integral_enclosed one_sound hu r_enclosed
    · have h' := (basic_integral_enclosed hFactor hu early_survival_enclosed).add
        (basic_integral_enclosed one_sound early_survival_enclosed r_enclosed)
      have hle : earlySurvival ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hside)
      rcases hle.lt_or_eq with hl | he
      · simpa only [if_true,if_neg (not_le.mpr hl),add_sub_cancel_left] using h'
      · rw [← he] at h' ⊢
        have hzero : basicRebateIntegral earlyFactor earlySurvival earlySurvival = 0 := by simp [basicRebateIntegral]
        simpa only [hzero,zero_add,le_refl,if_true,add_sub_cancel_left] using h'
  have hTotal := ((base_opening_enclosed.sub c_enclosed).add hTail).add
    (((scale_sound (a := 13/20) (r_enclosed.pow 3)).mul (hu.sub r_enclosed)).mul h.1)
  convert hTotal using 1
  · rfl
  · unfold unanimousBase
    push_cast
    ring

private theorem hit_sound {B : DomainBox} {x z s m : ℝ} (h : B.Contains x z s m)
    (hq : 0 < B.x.neg.fiveExp.lo) (hh : 0 < (harrisDenom B).lo) :
    (hitBox B).Contains (residualHitLower x z s m) := by
  obtain ⟨hx,hz,hs,hm⟩ := h
  have hu := hx.neg.fiveExp
  have hQ := r_enclosed.div hu hq
  have hV := one_sound.sub hQ
  have hPair := (hV.mul (joint_sound hQ hx hs)).mul (joint_sound hQ hx hm)
  have hShared := (one_sound.sub hz.neg.fiveExp).sub ((scale_sound (a := 5) hQ).mul
    (one_sound.sub (scale_sound (a := -1/5) hz).fiveExp))
  have hDen : (harrisDenom B).Contains (Real.exp (-x)+(4:ℝ)*r) := by
    simpa [harrisDenom] using hu.add (scale_sound (a := 4) r_enclosed)
  have hHarris := (one_sound.sub hu).add (((hu.sub r_enclosed).div hDen hh).mul
    ((base_cover_enclosed.sub one_sound).add hu))
  have hTotal := hHarris.maximum ((one_sound.sub hu).add (hu.mul (hPair.maximum hShared)))
  convert hTotal using 1
  · rfl
  · unfold residualHitLower nearHitLower
    push_cast
    congr 1 <;> try ring

end

def excessBox (B : DomainBox) (early : Bool) : Box :=
  (((scale 5 (baseBox B early)).add (premiumBox B)).add (hitBox B)).sub baseCoverBox

theorem excess_sound {B : DomainBox} {x z s m : ℝ} (h : B.Contains x z s m)
    (early : Bool) (hside : if early then x ≤ window else window ≤ x)
    (hq : 0 < B.x.neg.fiveExp.lo) (hh : 0 < (harrisDenom B).lo) :
    (excessBox B early).Contains (budget x z s m-baseCover) := by
  simpa [excessBox,budget] using
    ((((scale_sound (a := 5) (base_sound h early hside)).add (premium_sound h)).add
      (hit_sound h hq hh)).sub base_cover_enclosed)

end SubadditiveProphet.Refined.Five
