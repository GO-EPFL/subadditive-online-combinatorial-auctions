import SubadditiveProphet.Refined.FiveSubdivision

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval

structure GridAxes where
  x : Grid
  z : Grid
  s : Grid
  m : Grid

def one : Grid := Grid.pt 1
def zero : Grid := Grid.pt 0
def rk : Grid := Grid.fromBox rBox
def ck : Grid := Grid.fromBox cBox
def ek : Grid := Grid.fromBox eBox
def Gk : Grid := Grid.fromBox baseCoverBox
def Uk : Grid := Grid.fromBox baseOpeningBox
def scl (a : ℚ) (x : Grid) : Grid := (Grid.pt a).mul x

theorem r_sound : rk.Contains r := Grid.Contains.fromBox r_enclosed
theorem c_sound : ck.Contains c := Grid.Contains.fromBox c_enclosed
theorem e_sound : ek.Contains earlySurvival := Grid.Contains.fromBox early_survival_enclosed
theorem G_sound : Gk.Contains baseCover := Grid.Contains.fromBox base_cover_enclosed
theorem U_sound : Uk.Contains baseOpening := Grid.Contains.fromBox base_opening_enclosed
theorem one_sound : one.Contains (1:ℝ) := by simpa [one] using Grid.contains_pt 1
theorem zero_sound : zero.Contains (0:ℝ) := by simpa [zero] using Grid.contains_pt 0
theorem scl_sound {a : ℚ} {I : Grid} {x : ℝ} (h : I.Contains x) :
    (scl a I).Contains ((a:ℝ)*x) := (Grid.contains_pt a).mul h

def weight : Grid :=
  scl (21/16) (one.add ((scl (5/16) (one.sub (scl (21/16) rk))).div ck))

theorem weight_sound : weight.Contains earlyWeight := by
  have hc : 0 < ck.lo := by decide +kernel
  have h := scl_sound (a := 21/16) (one_sound.add
    ((scl_sound (a := 5/16) (one_sound.sub (scl_sound (a := 21/16) r_sound))).div c_sound hc))
  have ha : earlyFactor = (21/16:ℝ) := by norm_num [earlyFactor,window]
  simpa [weight,earlyWeight,ha,window] using h

def integral (a p q : Grid) : Grid :=
  (a.mul (rk.pow 3)).mul ((scl 2 (p.sub q)).sub (((a.mul rk).mul ((p.pow 2).sub (q.pow 2))).divInt 2))

theorem integral_sound {a p q : ℝ} {A P Q : Grid}
    (ha : A.Contains a) (hp : P.Contains p) (hq : Q.Contains q) :
    (integral A P Q).Contains (basicRebateIntegral a p q) := by
  have h := (ha.mul (r_sound.pow 3)).mul ((scl_sound (a := 2) (hp.sub hq)).sub
    (((ha.mul r_sound).mul ((hp.pow 2).sub (hq.pow 2))).divInt 2 (by decide)))
  simpa [integral,basicRebateIntegral] using h

private def base (X u : Grid) : Grid :=
  (((Uk.sub ck).add ((integral (Grid.pt (21/16)) u ek).add (integral one ek rk))).add
    (((scl (13/20) (rk.pow 3)).mul (u.sub rk)).mul X))

private theorem base_sound {X u : Grid} {x : ℝ} (hx : X.Contains x) (hu : u.Contains (Real.exp (-x)))
    (hEarly : x ≤ window) : (base X u).Contains (unanimousBase x) := by
  have hA : (Grid.pt (21/16)).Contains earlyFactor := by
    have he : earlyFactor = (21/16:ℝ) := by norm_num [earlyFactor,window]
    simpa [he] using Grid.contains_pt (21/16)
  have hTail := (integral_sound hA hu e_sound).add (integral_sound one_sound e_sound r_sound)
  have h := ((U_sound.sub c_sound).add hTail).add
    (((scl_sound (a := 13/20) (r_sound.pow 3)).mul (hu.sub r_sound)).mul hx)
  push_cast at h
  have heU : earlySurvival ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hEarly)
  unfold unanimousBase largeRecordBase
  rcases heU.lt_or_eq with he | he
  · rw [if_neg (not_le.mpr he)]
    exact h
  · rw [if_pos he.ge,← he]
    rw [← he] at h
    have he0 : basicRebateIntegral earlyFactor earlySurvival earlySurvival = 0 := by simp [basicRebateIntegral]
    simpa only [base,he0,zero_add] using h

private def premium (X Z S M u uz es em : Grid) : Grid :=
  let eligible := ((u.sub rk).add (scl 4 (zero.maximum (uz.sub rk)))).add
    ((weight.sub one).mul ((zero.maximum (u.sub ek)).add (scl 4 (zero.maximum (uz.sub ek)))))
  let better := (scl 2 (zero.maximum (((S.sub (scl 3 M)).add (scl 2 X)).maximum ((S.sub X).sub Z)))).add
    (scl 3 (zero.maximum ((one.sub (scl 2 M)).add X)))
  ((eligible.mul (rk.pow 3)).mul (one.sub (rk.mul es))).add (((rk.pow 5).mul better).mul (es.sub em))

private theorem premium_sound {X Z S M u uz es em : Grid} {x z s m : ℝ}
    (hx : X.Contains x) (hz : Z.Contains z) (hs : S.Contains s) (hm : M.Contains m)
    (hu : u.Contains (Real.exp (-x))) (huz : uz.Contains (Real.exp (-x-z)))
    (hes : es.Contains (Real.exp s)) (hem : em.Contains (Real.exp m)) :
    (premium X Z S M u uz es em).Contains (extraPremium x z s m) := by
  have hE := ((hu.sub r_sound).add (scl_sound (a := 4) (zero_sound.maximum (huz.sub r_sound)))).add
    ((weight_sound.sub one_sound).mul ((zero_sound.maximum (hu.sub e_sound)).add
      (scl_sound (a := 4) (zero_sound.maximum (huz.sub e_sound)))))
  have hB := (scl_sound (a := 2) (zero_sound.maximum
    (((hs.sub (scl_sound (a := 3) hm)).add (scl_sound (a := 2) hx)).maximum ((hs.sub hx).sub hz)))).add
    (scl_sound (a := 3) (zero_sound.maximum ((one_sound.sub (scl_sound (a := 2) hm)).add hx)))
  have h := ((hE.mul (r_sound.pow 3)).mul (one_sound.sub (r_sound.mul hes))).add
    (((r_sound.pow 5).mul hB).mul (hes.sub hem))
  simpa [premium,extraPremium] using h

private def hit (u esx emx ez ez5 : Grid) : Grid :=
  let q := rk.div u
  let v := one.sub q
  let joint (h : Grid) := (v.pow 2).add ((q.pow 2).mul (h.sub one))
  let paired := (v.mul (joint esx)).mul (joint emx)
  let shared := (one.sub ez).sub ((scl 5 q).mul (one.sub ez5))
  let harris := (one.sub u).add (((u.sub rk).div (u.add (scl 4 rk))).mul ((Gk.sub one).add u))
  harris.maximum ((one.sub u).add (u.mul (paired.maximum shared)))

private theorem hit_sound {u esx emx ez ez5 : Grid} {x z s m : ℝ}
    (hu : u.Contains (Real.exp (-x))) (hesx : esx.Contains (Real.exp (s-x)))
    (hemx : emx.Contains (Real.exp (m-x))) (hez : ez.Contains (Real.exp (-z)))
    (hez5 : ez5.Contains (Real.exp (-z/5))) (hU : 0 < u.lo) (hD : 0 < (u.add (scl 4 rk)).lo) :
    (hit u esx emx ez ez5).Contains (residualHitLower x z s m) := by
  have hQ := r_sound.div hu hU
  have hV := one_sound.sub hQ
  have hS := (hV.pow 2).add ((hQ.pow 2).mul (hesx.sub one_sound))
  have hM := (hV.pow 2).add ((hQ.pow 2).mul (hemx.sub one_sound))
  have hPair := (hV.mul hS).mul hM
  have hShared := (one_sound.sub hez).sub ((scl_sound (a := 5) hQ).mul (one_sound.sub hez5))
  have hHarris := (one_sound.sub hu).add
    (((hu.sub r_sound).div (hu.add (scl_sound (a := 4) r_sound)) hD).mul ((G_sound.sub one_sound).add hu))
  have h := hHarris.maximum ((one_sound.sub hu).add (hu.mul (hPair.maximum hShared)))
  convert h using 1
  · rfl
  · unfold residualHitLower nearHitLower pairJoint
    push_cast
    congr 1
    try ring

def gridExclusion (X Z S M : Grid) : Prop :=
  0 < ((X.add (scl (3/5) Z)).sub S).lo ∨ 0 < ((X.add (scl (1/3) Z)).sub M).lo ∨
    0 < (M.sub S).lo ∨ 0 < ((X.add Z).sub one).lo

instance (X Z S M : Grid) : Decidable (gridExclusion X Z S M) := by unfold gridExclusion; infer_instance

theorem gridExclusion_false {X Z S M : Grid} {x z s m : ℝ}
    (hx : X.Contains x) (hz : Z.Contains z) (hs : S.Contains s) (hm : M.Contains m)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    ¬ gridExclusion X Z S M := by
  have Hs := (hx.add (scl_sound (a := 3/5) hz)).sub hs
  have Hm := (hx.add (scl_sound (a := 1/3) hz)).sub hm
  have Hms := hm.sub hs
  have Hz := (hx.add hz).sub one_sound
  rintro (hp | hp | hp | hp)
  · have h := Hs.pos hp; push_cast at h; linarith only [h,hσ]
  · have h := Hm.pos hp; push_cast at h; linarith only [h,hₘ]
  · exact (not_lt_of_ge hms) (sub_pos.mp (Hms.pos hp))
  · exact (not_lt_of_ge hxz) (sub_pos.mp (Hz.pos hp))

private def lowerExcess (X Z S M u : Grid) : Grid :=
  ((scl 5 (base X u)).add
    (premium X Z S M u (X.neg.sub Z).fiveExp S.fiveExp M.fiveExp)).add
    (hit u (S.sub X).fiveExp (M.sub X).fiveExp Z.neg.fiveExp (scl (-1/5) Z).fiveExp) |>.sub Gk

/-- Fixed-denominator checker for all arithmetic in a leaf. -/
private def gridAcceptCore (B : GridAxes) : Bool :=
  let X := B.x
  let Z := B.z
  let S := B.s
  let M := B.m
  if gridExclusion X Z S M then true
  else
    let u := X.neg.fiveExp
    decide (X.hi ≤ 312500000 ∧ 0 < u.lo ∧ 0 < (u.add (scl 4 rk)).lo ∧ 0 < (lowerExcess X Z S M u).lo)

private theorem gridAcceptCore_sound {B : GridAxes} {x z s m : ℝ} (h : gridAcceptCore B = true)
    (hx : (B.x).Contains x) (hz : (B.z).Contains z) (hs : (B.s).Contains s) (hm : (B.m).Contains m)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  unfold gridAcceptCore at h
  dsimp only at h
  rw [if_neg (gridExclusion_false hx hz hs hm hσ hₘ hms hxz)] at h
  obtain ⟨hX,hU,hD,hL⟩ := of_decide_eq_true h
  let u := (B.x).neg.fiveExp
  have hu : u.Contains (Real.exp (-x)) := hx.neg.fiveExp
  have hEarly : x ≤ window := hx.2.trans (by
    change (Grid.value (B.x).hi:ℝ) ≤ window
    unfold Grid.value Grid.unit window
    push_cast
    have h : ((B.x).hi:ℝ) ≤ 312500000 := by exact_mod_cast hX
    linarith only [h])
  have hBase := base_sound hx hu hEarly
  have hPrem := premium_sound hx hz hs hm hu (hx.neg.sub hz).fiveExp hs.fiveExp hm.fiveExp
  have hZ5 : ((scl (-1/5) (B.z)).fiveExp).Contains (Real.exp (-z/5)) := by
    convert (scl_sound (a := -1/5) hz).fiveExp using 2
    push_cast
    ring
  have hHit := hit_sound hu (hs.sub hx).fiveExp (hm.sub hx).fiveExp hz.neg.fiveExp hZ5 hU hD
  have hCheck : (lowerExcess (B.x) (B.z) (B.s) (B.m) u).Contains (budget x z s m-baseCover) := by
    exact (((scl_sound (a := 5) hBase).add hPrem).add hHit).sub G_sound
  exact sub_pos.mp (hCheck.pos hL)

private def GridAxes.toAxes (B : GridAxes) : Fin 4 → Box := ![B.x.toBox,B.z.toBox,B.s.toBox,B.m.toBox]

/-- Use the rational checker for the leaves whose margin is too small for
rounded fixed-denominator arithmetic. -/
def gridAccept (B : GridAxes) : Bool := gridAcceptCore B || acceptFiveBox B.toAxes

theorem gridAccept_sound {B : GridAxes} {x z s m : ℝ} (h : gridAccept B = true)
    (hx : B.x.Contains x) (hz : B.z.Contains z) (hs : B.s.Contains s) (hm : B.m.Contains m)
    (hσ : x+3*z/5 ≤ s) (hₘ : x+z/3 ≤ m) (hms : m ≤ s) (hxz : x+z ≤ 1) :
    baseCover < budget x z s m := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact gridAcceptCore_sound h hx hz hs hm hσ hₘ hms hxz
  · exact acceptFiveBox_sound h ⟨hx,hz,hs,hm⟩ hσ hₘ hms hxz

end SubadditiveProphet.Refined.Five
