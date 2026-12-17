import SubadditiveProphet.Refined.FiveStampedSubdivision

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval
noncomputable section

private def fk : Grid := Grid.pt (21/16)

private theorem factor_sound : fk.Contains earlyFactor := by
  have h : earlyFactor = (21/16:ℝ) := by norm_num [earlyFactor,window]
  simpa [fk,h] using Grid.contains_pt (21/16)

private def adjustedBase (X u : Grid) : Grid :=
  let C := ((scl 5 ((Uk.sub ck).add (integral one ek rk))).add one).sub
    (((scl 10 fk).mul (rk.pow 3)).mul ek)
  let linear := (((scl 10 fk).mul (rk.pow 3)).sub one).mul u
  let quadratic := (((scl 5 (fk.pow 2)).mul (rk.pow 4)).mul ((u.pow 2).sub (ek.pow 2))).divInt 2
  let front := (((scl (13/4) (rk.pow 3)).mul (u.sub rk)).mul X)
  ((C.add linear).sub quadratic).add front

private theorem adjustedBase_sound {X u : Grid} {x : ℝ} (hx : X.Contains x)
    (hu : u.Contains (Real.exp (-x))) (hEarly : x ≤ window) :
    (adjustedBase X u).Contains (5*unanimousBase x+(1-Real.exp (-x))) := by
  have hlin := (scl_sound (a := 10) factor_sound).mul (r_sound.pow 3)
  have hC := ((scl_sound (a := 5) ((U_sound.sub c_sound).add (integral_sound one_sound e_sound r_sound))).add
    one_sound).sub (hlin.mul e_sound)
  have hL := (hlin.sub one_sound).mul hu
  have hQ := (((scl_sound (a := 5) (factor_sound.pow 2)).mul (r_sound.pow 4)).mul
    ((hu.pow 2).sub (e_sound.pow 2))).divInt 2 (by decide)
  have hP := ((scl_sound (a := 13/4) (r_sound.pow 3)).mul (hu.sub r_sound)).mul hx
  have h := ((hC.add hL).sub hQ).add hP
  have hTail : largeRecordBase (Real.exp (-x)) = baseOpening-c+
      (basicRebateIntegral earlyFactor (Real.exp (-x)) earlySurvival+basicRebateIntegral 1 earlySurvival r) := by
    have hu' : earlySurvival ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hEarly)
    unfold largeRecordBase
    rcases hu'.lt_or_eq with he | he
    · rw [if_neg (not_le.mpr he)]
    · rw [if_pos he.ge,← he]
      simp [basicRebateIntegral]
  convert h using 1
  · rfl
  · unfold unanimousBase
    rw [hTail]
    unfold basicRebateIntegral
    push_cast
    ring

private def eligible (u uz : Grid) : Grid :=
  ((u.sub rk).add (scl 4 (zero.maximum (uz.sub rk)))).add
    ((weight.sub one).mul ((zero.maximum (u.sub ek)).add (scl 4 (zero.maximum (uz.sub ek)))))

private def refinedPremium (x z s : ℝ) : ℝ :=
  let u := Real.exp (-x)
  let uz := Real.exp (-x-z)
  (u-r+4*max 0 (uz-r) + (earlyWeight-1)*(max 0 (u-earlySurvival)+4*max 0 (uz-earlySurvival))) *
    r^3*(1-r*Real.exp s)

private def extra (X Z S M es em : Grid) : Grid :=
  let better := (scl 2 (zero.maximum (((S.sub (scl 3 M)).add (scl 2 X)).maximum ((S.sub X).sub Z)))).add
    (scl 3 (zero.maximum ((one.sub (scl 2 M)).add X)))
  (((rk.pow 5).mul better).mul (zero.maximum (es.sub em)))

private def betterPrem (x z s m : ℝ) : ℝ :=
  r^5*(2*max 0 (max (s-3*m+2*x) (s-x-z)) + 3*max 0 (1-2*m+x))*(Real.exp s-Real.exp m)

private theorem extra_sound {X Z S M es em : Grid} {x z s m : ℝ}
    (hx : X.Contains x) (hz : Z.Contains z) (hs : S.Contains s) (hm : M.Contains m)
    (hes : es.Contains (Real.exp s)) (hem : em.Contains (Real.exp m)) (hms : m ≤ s) :
    (extra X Z S M es em).Contains (betterPrem x z s m) := by
  have hB := (scl_sound (a := 2) (zero_sound.maximum
    (((hs.sub (scl_sound (a := 3) hm)).add (scl_sound (a := 2) hx)).maximum ((hs.sub hx).sub hz)))).add
    (scl_sound (a := 3) (zero_sound.maximum ((one_sound.sub (scl_sound (a := 2) hm)).add hx)))
  have h := ((r_sound.pow 5).mul hB).mul (zero_sound.maximum (hes.sub hem))
  simpa [extra,betterPrem,max_eq_right (sub_nonneg.mpr (Real.exp_le_exp.mpr hms))] using h

private def jointFactor (q t : Grid) : Grid := one.sub (q.mul ((Grid.pt 2).sub (rk.mul t)))

private theorem jointFactor_sound {Q V : Grid} {q t : ℝ}
    (hq : Q.Contains q) (ht : V.Contains t) : (jointFactor Q V).Contains (1-q*(2-r*t)) := by
  have ht₂ : (Grid.pt 2).Contains (2:ℝ) := by simpa using Grid.contains_pt 2
  exact one_sound.sub (hq.mul (ht₂.sub (r_sound.mul ht)))

private def paired (q u elig es em : Grid) : Grid :=
  let main := ((elig.mul (rk.pow 3)).mul (one.sub (rk.mul es)))
  let cM := (u.sub rk).mul (jointFactor q em)
  let A := main.add (cM.mul (jointFactor q es))
  let B := ((elig.mul (rk.pow 3)).add (cM.mul (one.sub (scl 2 q)))).add
    (es.mul (((cM.mul rk).mul q).sub ((rk.pow 4).mul elig)))
  A.maximum B

private def shared (u v elig es : Grid) : Grid :=
  let main := ((elig.mul (rk.pow 3)).mul (one.sub (rk.mul es)))
  let geo := (((one.add v).add (v.pow 2)).add (v.pow 3)).add (v.pow 4)
  main.add ((one.sub v).mul ((u.mul geo).sub (scl 5 rk)))

private def harris (u elig es : Grid) : Grid :=
  let main := ((elig.mul (rk.pow 3)).mul (one.sub (rk.mul es)))
  main.add (((u.sub rk).div (u.add (scl 4 rk))).mul ((Gk.sub one).add u))

private def restLower (X Z S M u : Grid) : Grid :=
  let es := S.fiveExp
  let em := M.fiveExp
  let q := rk.div u
  let elig := eligible u (X.neg.sub Z).fiveExp
  let v := (scl (-1/5) Z).fiveExp
  let gain := (paired q u elig es em).maximum ((shared u v elig es).maximum (harris u elig es))
  (((adjustedBase X u).add (extra X Z S M es em)).add gain).sub Gk

private theorem compact_joint (x h : ℝ) :
    pairJoint (r/Real.exp (-x)) x h = 1-(r/Real.exp (-x))*(2-r*Real.exp h) := by
  unfold pairJoint
  rw [sub_eq_add_neg h x, Real.exp_add]
  have hu : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

private theorem pair_term (x s m : ℝ) :
    let u := Real.exp (-x)
    let q := r/u
    u*((1-q)*pairJoint q x s*pairJoint q x m) =
      (u-r)*(1-q*(2-r*Real.exp m))*(1-q*(2-r*Real.exp s)) := by
  dsimp only
  rw [compact_joint,compact_joint]
  have hu : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

private theorem shared_term (x z : ℝ) :
    let u := Real.exp (-x)
    let v := Real.exp (-z/5)
    u*(1-Real.exp (-z)-5*(r/u)*(1-v)) = (1-v)*(u*(1+v+v^2+v^3+v^4)-5*r) := by
  let v := Real.exp (-z/5)
  have he : v^5 = Real.exp (-z) := by
    unfold v
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  dsimp only
  rw [← he]
  have hu : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  change Real.exp (-x)*(1-v^5-5*(r/Real.exp (-x))*(1-v)) =
    (1-v)*(Real.exp (-x)*(1+v+v^2+v^3+v^4)-5*r)
  field_simp
  ring

private theorem restLower_sound {X Z S M u : Grid} {x z s m : ℝ}
    (hx : X.Contains x) (hz : Z.Contains z) (hs : S.Contains s) (hm : M.Contains m)
    (hu : u.Contains (Real.exp (-x))) (hU : 0 < u.lo) (hD : 0 < (u.add (scl 4 rk)).lo)
    (hEarly : x ≤ window) (hms : m ≤ s) :
    (restLower X Z S M u).Contains (budget x z s m-baseCover) := by
  let u0 := Real.exp (-x)
  let v0 := Real.exp (-z/5)
  let q0 := r/u0
  let es := S.fiveExp
  let em := M.fiveExp
  let q := rk.div u
  let a := eligible u (X.neg.sub Z).fiveExp
  let A := u0-r+4*max 0 (Real.exp (-x-z)-r) +
    (earlyWeight-1)*(max 0 (u0-earlySurvival)+4*max 0 (Real.exp (-x-z)-earlySurvival))
  let P := refinedPremium x z s
  let C := (u0-r)*(1-q0*(2-r*Real.exp m))
  let jp := C*(1-q0*(2-r*Real.exp s))
  let js := (1-v0)*(u0*(1+v0+v0^2+v0^3+v0^4)-5*r)
  let jh := (u0-r)/(u0+4*r)*(baseCover-1+u0)
  have hes : es.Contains (Real.exp s) := hs.fiveExp
  have hem : em.Contains (Real.exp m) := hm.fiveExp
  have hv : ((scl (-1/5) Z).fiveExp).Contains v0 := by
    unfold v0
    convert (scl_sound (a := -1/5) hz).fiveExp using 2
    push_cast
    ring
  have huz := (hx.neg.sub hz).fiveExp
  have hq : q.Contains q0 := r_sound.div hu hU
  have hA : a.Contains A := by
    have h := ((hu.sub r_sound).add (scl_sound (a := 4) (zero_sound.maximum (huz.sub r_sound)))).add
      ((weight_sound.sub one_sound).mul ((zero_sound.maximum (hu.sub e_sound)).add
        (scl_sound (a := 4) (zero_sound.maximum (huz.sub e_sound)))))
    simpa [a,A,eligible,u0] using h
  have hMain : (((a.mul (rk.pow 3)).mul (one.sub (rk.mul es)))).Contains P :=
    ((hA.mul (r_sound.pow 3)).mul (one_sound.sub (r_sound.mul hes)))
  have hC : ((u.sub rk).mul (jointFactor q em)).Contains C :=
    (hu.sub r_sound).mul (jointFactor_sound hq hem)
  have hPa := hMain.add (hC.mul (jointFactor_sound hq hes))
  have hPb := ((hA.mul (r_sound.pow 3)).add (hC.mul (one_sound.sub (scl_sound (a := 2) hq)))).add
    (hes.mul (((hC.mul r_sound).mul hq).sub ((r_sound.pow 4).mul hA)))
  have hp : (paired q u a es em).Contains (P+jp) := by
    have heq : A*r^3+C*(1-((2:ℚ):ℝ)*q0)+Real.exp s*(C*r*q0-r^4*A) = P+jp := by
      unfold P jp refinedPremium A u0
      push_cast
      ring
    rw [heq] at hPb
    have h := hPa.maximum hPb
    simpa only [paired,jp,max_self] using h
  have hGeo := (((one_sound.add hv).add (hv.pow 2)).add (hv.pow 3)).add (hv.pow 4)
  have hsh : (shared u ((scl (-1/5) Z).fiveExp) a es).Contains (P+js) :=
    hMain.add ((one_sound.sub hv).mul ((hu.mul hGeo).sub (scl_sound (a := 5) r_sound)))
  have hh : (harris u a es).Contains (P+jh) :=
    hMain.add (((hu.sub r_sound).div (hu.add (scl_sound (a := 4) r_sound)) hD).mul ((G_sound.sub one_sound).add hu))
  have hB := adjustedBase_sound hx hu hEarly
  have hE := extra_sound hx hz hs hm hes hem hms
  have h := (((hB.add hE).add (hp.maximum (hsh.maximum hh))).sub G_sound)
  have hR : residualHitLower x z s m = 1-u0+max jp (max js jh) := by
    unfold residualHitLower nearHitLower
    dsimp only
    rw [show ((5:ℕ):ℝ)-1 = 4 by norm_num]
    change max (1-u0+jh) (1-u0+u0*max ((1-q0)*pairJoint q0 x s*pairJoint q0 x m)
      (1-Real.exp (-z)-5*q0*(1-v0))) = _
    rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
    rw [show u0*((1-q0)*pairJoint q0 x s*pairJoint q0 x m) = jp from pair_term x s m]
    rw [show u0*(1-Real.exp (-z)-5*q0*(1-v0)) = js from shared_term x z]
    rw [← add_max]
    congr 1
    rw [max_comm jh,max_assoc]
  convert h using 1
  · rfl
  · unfold budget
    rw [hR,show extraPremium x z s m = P+betterPrem x z s m from rfl]
    simp only [← add_max]
    unfold u0
    ring

private def algebraCheckCore (B : GridAxes) : Bool :=
  let X := B.x
  let u := X.neg.fiveExp
  if gridExclusion X B.z B.s B.m then true else
    decide (X.hi ≤ 312500000 ∧ 0 < u.lo ∧ 0 < (u.add (scl 4 rk)).lo ∧ 0 < (restLower X B.z B.s B.m u).lo)

def algebraAccept (B : GridAxes) : Bool := algebraCheckCore B || gridAccept B

theorem algebraAccept_sound {B : GridAxes} {x z s m : ℝ} (h : algebraAccept B = true)
    (hx : B.x.Contains x) (hz : B.z.Contains z) (hs : B.s.Contains s) (hm : B.m.Contains m)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · unfold algebraCheckCore at h
    dsimp only at h
    rw [if_neg (gridExclusion_false hx hz hs hm hσ hₘ hms hxz)] at h
    obtain ⟨hX,hU,hD,hL⟩ := of_decide_eq_true h
    have hEarly : x ≤ window := hx.2.trans (by
      change (Grid.value B.x.hi:ℝ) ≤ window
      unfold Grid.value Grid.unit window
      push_cast
      have h : (B.x.hi:ℝ) ≤ 312500000 := by exact_mod_cast hX
      linarith only [h])
    exact sub_pos.mp ((restLower_sound hx hz hs hm hx.neg.fiveExp hU hD hEarly hms).pos hL)
  · exact gridAccept_sound h hx hz hs hm hσ hₘ hms hxz

end
end SubadditiveProphet.Refined.Five
