import SubadditiveProphet.Budgets.ManyRecords
import SubadditiveProphet.Budgets.FiveCache
import SubadditiveProphet.Budgets.CenteredPair

/-! The small-unanimity branch for five records. All interval predicates are
checked by rational arithmetic. Their soundness follows from the Taylor bound
and the interval operations in `Interval`. -/
namespace SubadditiveProphet.Budgets
open Interval Grid
noncomputable section

def fiveEligibleMass (x z : ℝ) : ℝ := max (c-x) (5*(c-x)-4*(1-Real.exp (-z)))

def fivePremium (x z s m : ℝ) : ℝ :=
  fiveEligibleMass x z*r^3*(1-r*Real.exp s)+
    2*r^5*max 0 (s-3*m)*(Real.exp s-Real.exp m)

def fivePairHit (x a : ℝ) : ℝ :=
  let q := r/Real.exp (-x)
  (1-q)^2+q^2*(Real.exp (a-x)-1)

def fiveConditionalHit (x z s m : ℝ) : ℝ :=
  let q := r/Real.exp (-x)
  let v := 1-q
  max (v*fivePairHit x s*fivePairHit x m)
    (1-Real.exp (-z)-5*q*(1-Real.exp (-z/5)))

def fiveHitBudget (x z s m : ℝ) : ℝ :=
  let u := Real.exp (-x)
  max (harrisHitBound 5 u) (1-u+u*fiveConditionalHit x z s m)

def fivePairedBudget (x s m : ℝ) : ℝ :=
  let u := Real.exp (-x)
  let q := r/u
  1-u+u*(1-q)*fivePairHit x s*fivePairHit x m

def fiveSharedBudget (x z : ℝ) : ℝ :=
  1-Real.exp (-x)*Real.exp (-z)-5*r*(1-Real.exp (-z/5))

theorem fiveHitBudget_eq (x z s m : ℝ) :
    fiveHitBudget x z s m =
      max (harrisHitBound 5 (Real.exp (-x))) (max (fivePairedBudget x s m) (fiveSharedBudget x z)) := by
  let u := Real.exp (-x)
  have hu : 0 < u := Real.exp_pos _
  have hq : u*(r/u)=r := by field_simp
  unfold fiveHitBudget fiveConditionalHit fivePairedBudget fiveSharedBudget
  dsimp only
  change max (harrisHitBound 5 u) (1-u+u*max ((1-r/u)*fivePairHit x s*fivePairHit x m)
      (1-Real.exp (-z)-5*(r/u)*(1-Real.exp (-z/5)))) = _
  rw [mul_max_of_nonneg _ _ hu.le,← max_add_add_left]
  congr 2
  · ring
  · change 1-u+u*(1-Real.exp (-z)-5*(r/u)*(1-Real.exp (-z/5))) =
      1-u*Real.exp (-z)-5*r*(1-Real.exp (-z/5))
    linear_combination -5*(1-Real.exp (-z/5))*hq

private structure FiveBox where
  x : Grid
  z : Grid
  s : Grid
  m : Grid

private def FiveBox.Contains (B : FiveBox) (x z s m : ℝ) : Prop :=
  B.x.Contains x ∧ B.z.Contains z ∧ B.s.Contains s ∧ B.m.Contains m

private def fastRI : Grid := FiveGrid.rGrid
private def fastCI : Grid := FiveGrid.cGrid
private def fastUI : Grid := FiveGrid.uGrid
private def fastGI : Grid := FiveGrid.gGrid
private def fastHI : Grid := FiveGrid.hGrid
private def fastJMaxI : Grid := FiveGrid.jGrid

private theorem fast_r_in : fastRI.Contains r := FiveGrid.rGrid_in
private theorem fast_c_in : fastCI.Contains c := FiveGrid.cGrid_in
private theorem fast_u_in : fastUI.Contains U := FiveGrid.uGrid_in
private theorem fast_g_in : fastGI.Contains G := FiveGrid.gGrid_in
private theorem fast_h_in : fastHI.Contains H := FiveGrid.hGrid_in
private theorem fast_jMax_in : fastJMaxI.Contains jMax := FiveGrid.jGrid_in

private def scale (a : ℚ) (I : Grid) : Grid := (pt a).mul I

private theorem scale_in {a : ℚ} {I : Grid} {x : ℝ}
    (h : I.Contains x) : (scale a I).Contains ((a:ℝ)*x) :=
  (contains_pt a).mul h

private def fiveExcluded (B : FiveBox) : Bool :=
  decide (0 < ((B.x.add (scale (3/5) B.z)).sub B.s).lo) ||
  decide (0 < ((B.x.add (scale (1/3) B.z)).sub B.m).lo) ||
  decide (0 < (B.m.sub B.s).lo) ||
  decide (0 < ((B.x.add B.z).sub (pt 1)).lo)

private theorem fiveExcluded_false {B : FiveBox} {x z s m : ℝ} (h : B.Contains x z s m)
    (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m) (hms : m ≤ s) (hz : x+z ≤ 1) :
    fiveExcluded B = false := by
  rcases h with ⟨hx,hz',hs',hm'⟩
  have h₁ := (hx.add (scale_in (a := 3/5) hz')).sub hs'
  have h₂ := (hx.add (scale_in (a := 1/3) hz')).sub hm'
  have h₃ := hm'.sub hs'
  have h₄ := (hx.add hz').sub (contains_pt 1)
  simp only [fiveExcluded,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro h
    have hp := h₁.pos h
    norm_num at hp
    linarith
  · intro h
    have hp := h₂.pos h
    norm_num at hp
    linarith
  · exact fun h => (not_lt_of_ge (sub_nonpos.mpr hms)) (h₃.pos h)
  · intro h
    have hp := h₄.pos h
    norm_num at hp
    linarith

private def survivalI (B : FiveBox) : Grid := (B.x.neg).cachedExp

private def denominatorI (B : FiveBox) : Grid := (survivalI B).add (scale 4 fastRI)

private def headI (B : FiveBox) : Grid :=
  ((scale 5 (((((fastUI.sub fastCI).sub (scale 2 (fastRI.pow 4))).add (scale (1/2) (fastRI.pow 6))).add fastHI).sub
    (fastJMaxI.mul B.x))).add (pt 1)).sub fastGI

private def remainderI (B : FiveBox) : Grid :=
  ((headI B).add (((scale 10 (fastRI.pow 3)).sub (pt 1)).mul (survivalI B))).sub
    ((scale (5/2) (fastRI.pow 4)).mul ((survivalI B).pow 2))

private def premiumI (B : FiveBox) : Grid :=
  let e := (pt 1).sub (B.z.neg.cachedExp)
  let eligible := (fastCI.sub B.x).maximum ((scale 5 (fastCI.sub B.x)).sub (scale 4 e))
  let large := B.s.cachedExp
  let outside := B.m.cachedExp
  ((eligible.mul (fastRI.pow 3)).mul ((pt 1).sub (fastRI.mul large))).add
    (((scale 2 (fastRI.pow 5)).mul ((pt 0).maximum (B.s.sub (scale 3 B.m)))).mul (large.sub outside))

private def jointI (B : FiveBox) (a : Grid) : Grid :=
  let q := fastRI.div (survivalI B)
  let v := (pt 1).sub q
  (v.pow 2).add ((q.pow 2).mul ((a.cachedExp.mul (survivalI B)).sub (pt 1)))

private def harrisI (B : FiveBox) : Grid :=
  (((fastGI.sub (pt 1)).add (survivalI B)).div (denominatorI B)).mul ((survivalI B).sub fastRI)

private def pairedI (B : FiveBox) : Grid :=
  ((((survivalI B).sub fastRI).mul (jointI B B.s))).mul (jointI B B.m)

private def sharedI (B : FiveBox) : Grid :=
  (((headI B).add (((scale 10 (fastRI.pow 3)).sub (B.z.neg.cachedExp)).mul (survivalI B))).sub
    ((scale (5/2) (fastRI.pow 4)).mul ((survivalI B).pow 2))).sub
      ((scale 5 fastRI).mul ((pt 1).sub ((scale (1/5) B.z).neg.cachedExp)))

private def objectiveI (B : FiveBox) : Grid :=
  let survival := survivalI B
  let r3 := fastRI.pow 3
  let r4 := fastRI.pow 4
  let q := fastRI.div survival
  let q2 := q.pow 2
  let v := (pt 1).sub q
  let v2 := v.pow 2
  let base := headI B
  let commonSquare := (scale (5/2) r4).mul (survival.pow 2)
  let es := B.s.cachedExp
  let em := B.m.cachedExp
  let ez := B.z.neg.cachedExp
  let fromZ := (pt 1).sub ez
  let baseEligible := fastCI.sub B.x
  let eligible := baseEligible.maximum ((scale 5 baseEligible).sub (scale 4 fromZ))
  let premium := ((eligible.mul r3).mul ((pt 1).sub (fastRI.mul es))).add
    (((scale 2 (fastRI.pow 5)).mul ((pt 0).maximum (B.s.sub (scale 3 B.m)))).mul (es.sub em))
  let marginal := survival.sub fastRI
  let joint := fun e : Grid => v2.add (q2.mul ((e.mul survival).sub (pt 1)))
  let harris := (((fastGI.sub (pt 1)).add survival).div (survival.add (scale 4 fastRI))).mul marginal
  let paired := (marginal.mul (joint es)).mul (joint em)
  let remaining := (base.add (((scale 10 r3).sub (pt 1)).mul survival)).sub commonSquare
  let shared := ((base.add (((scale 10 r3).sub ez).mul survival)).sub commonSquare).sub
    ((scale 5 fastRI).mul ((pt 1).sub ((scale (1/5) B.z).neg.cachedExp)))
  premium.add ((remaining.add (harris.maximum paired)).maximum shared)

private def expInputs (B : FiveBox) : List Grid :=
  [B.x.neg,B.z.neg,B.s,B.m,(scale (1/5) B.z).neg]

private def goodExpInput (I : Grid) : Bool :=
  decide (|I.lo| ≤ unit) && decide (|I.hi| ≤ unit)

private def fiveCertified (B : FiveBox) : Bool :=
  fiveExcluded B ||
    (decide (0 < (survivalI B).lo) && decide (0 < (denominatorI B).lo) &&
      (expInputs B).all goodExpInput && decide (0 < (objectiveI B).lo))

private theorem fiveCertified_sound {B : FiveBox} {x z s m : ℝ}
    (h : B.Contains x z s m) (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m)
    (hms : m ≤ s) (hz : x+z ≤ 1) (hc : fiveCertified B = true) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  have hEx := fiveExcluded_false h hs hm hms hz
  simp only [fiveCertified,hEx,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hp := hc.1.1.1
  have hd := hc.1.1.2
  have hexp {I : Grid} {y : ℝ} (hy : I.Contains y) (hm : I ∈ expInputs B) :
      I.cachedExp.Contains (Real.exp y) := by
    have hI := List.all_eq_true.mp hc.1.2 _ hm
    simp only [goodExpInput,Bool.and_eq_true,decide_eq_true_eq] at hI
    exact hy.cachedExp hI.1 hI.2
  rcases h with ⟨hx,hz',hs',hm'⟩
  set u := Real.exp (-x)
  set q := r/u
  set v := 1-q
  have eu : (survivalI B).Contains u := hexp hx.neg (by simp [expInputs])
  have eq : (fastRI.div (survivalI B)).Contains q := fast_r_in.div eu hp
  have ev : ((pt 1).sub (fastRI.div (survivalI B))).Contains v := by
    simpa only [v,Rat.cast_one] using (contains_pt 1).sub eq
  have ez : (B.z.neg.cachedExp).Contains (Real.exp (-z)) := hexp hz'.neg (by simp [expInputs])
  have es : (B.s.cachedExp).Contains (Real.exp s) := hexp hs' (by simp [expInputs])
  have em : (B.m.cachedExp).Contains (Real.exp m) := hexp hm' (by simp [expInputs])
  have ez5 : ((scale (1/5) B.z).neg.cachedExp).Contains (Real.exp (-(z/5))) := by
    have h := hexp (scale_in (a := 1/5) hz').neg (by simp [expInputs])
    convert h using 2
    push_cast
    ring
  let head := 5*(U-c-2*r^4+r^6/2+H-jMax*x)+1-G
  let rest := head+(10*r^3-1)*u-(5/2)*r^4*u^2
  have hh : (headI B).Contains head := by
    have h := ((scale_in (a := 5)
      (((((fast_u_in.sub fast_c_in).sub (scale_in (a := 2) (fast_r_in.pow 4))).add
        (scale_in (a := 1/2) (fast_r_in.pow 6))).add fast_h_in).sub (fast_jMax_in.mul hx))).add
        (contains_pt 1)).sub fast_g_in
    convert h using 2
    · rfl
    · push_cast
      ring
  have hrest : (remainderI B).Contains rest := by
    have h := (hh.add (((scale_in (a := 10) (fast_r_in.pow 3)).sub (contains_pt 1)).mul eu)).sub
      ((scale_in (a := 5/2) (fast_r_in.pow 4)).mul (eu.pow 2))
    norm_num at h
    exact h
  have hPremium : (premiumI B).Contains (fivePremium x z s m) := by
    have he := (contains_pt 1).sub ez
    have hc := fast_c_in.sub hx
    have he' := hc.maximum ((scale_in (a := 5) hc).sub
      (scale_in (a := 4) he))
    have h := ((he'.mul (fast_r_in.pow 3)).mul ((contains_pt 1).sub (fast_r_in.mul es))).add
      (((scale_in (a := 2) (fast_r_in.pow 5)).mul ((contains_pt 0).maximum
        (hs'.sub (scale_in (a := 3) hm')))).mul (es.sub em))
    norm_num at h
    exact h
  have hJoint {A : Grid} {a : ℝ} (ha : A.cachedExp.Contains (Real.exp a)) :
      (jointI B A).Contains (fivePairHit x a) := by
    have h := (ev.pow 2).add ((eq.pow 2).mul ((ha.mul eu).sub (contains_pt 1)))
    change (jointI B A).Contains (v^2+q^2*(Real.exp (a-x)-1))
    rw [show Real.exp (a-x)=Real.exp a*u by dsimp [u]; rw [sub_eq_add_neg,Real.exp_add]]
    norm_num at h
    exact h
  have hH : (harrisI B).Contains ((G-1+u)/(u+4*r)*(u-r)) := by
    have h := ((((fast_g_in.sub (contains_pt 1)).add eu).div
      (eu.add (scale_in (a := 4) fast_r_in)) hd)).mul (eu.sub fast_r_in)
    norm_num at h
    exact h
  have hPair : (pairedI B).Contains ((u-r)*fivePairHit x s*fivePairHit x m) :=
    ((eu.sub fast_r_in).mul (hJoint es)).mul (hJoint em)
  have hShared : (sharedI B).Contains
      (head+(10*r^3-Real.exp (-z))*u-(5/2)*r^4*u^2-5*r*(1-Real.exp (-(z/5)))) := by
    have h := (((hh.add (((scale_in (a := 10) (fast_r_in.pow 3)).sub ez).mul eu)).sub
      ((scale_in (a := 5/2) (fast_r_in.pow 4)).mul (eu.pow 2))).sub
        ((scale_in (a := 5) fast_r_in).mul ((contains_pt 1).sub ez5)))
    norm_num at h
    exact h
  have hpos := (hPremium.add ((hrest.add (hH.maximum hPair)).maximum hShared)).pos
    (show 0 < (objectiveI B).lo from hc.2)
  have hu : 0 < u := Real.exp_pos _
  have he : u*v=u-r := by unfold v q; field_simp [hu.ne']
  have he' : u*q=r := by unfold q; field_simp [hu.ne']
  have hbase : rest = 5*baseBudget u+1-u-G := by
    have hl : Real.log u = -x := Real.log_exp _
    unfold rest head baseBudget
    rw [hl]
    ring
  have head_eq : head+(10*r^3-Real.exp (-z))*u-(5/2)*r^4*u^2-5*r*(1-Real.exp (-(z/5))) =
      rest+u*(1-Real.exp (-z)-5*q*(1-Real.exp (-(z/5)))) := by
    unfold rest
    linear_combination 5*(1-Real.exp (-(z/5)))*he'
  have hH_eq : rest+(G-1+u)/(u+4*r)*(u-r)=5*baseBudget u+harrisHitBound 5 u-G := by
    unfold harrisHitBound
    rw [hbase]
    ring_nf
  have hP_eq : rest+(u-r)*fivePairHit x s*fivePairHit x m =
      5*baseBudget u+1-u+u*(v*fivePairHit x s*fivePairHit x m)-G := by rw [hbase,← he]; ring
  have hU (a b : ℝ) (hab : a ≤ b) : u*a ≤ u*b := mul_le_mul_of_nonneg_left hab hu.le
  have hBound : max (rest+max ((G-1+u)/(u+4*r)*(u-r))
      ((u-r)*fivePairHit x s*fivePairHit x m))
      (head+(10*r^3-Real.exp (-z))*u-(5/2)*r^4*u^2-5*r*(1-Real.exp (-(z/5)))) ≤
        5*baseBudget u+fiveHitBudget x z s m-G := by
    unfold fiveHitBudget
    change _ ≤ 5*baseBudget u+max (harrisHitBound 5 u) (1-u+u*fiveConditionalHit x z s m)-G
    apply max_le
    · rw [← max_add_add_left]
      apply max_le
      · rw [hH_eq]
        linarith only [le_max_left (harrisHitBound 5 u) (1-u+u*fiveConditionalHit x z s m)]
      · rw [hP_eq]
        have h := hU _ (fiveConditionalHit x z s m) (le_max_left ..)
        change u*(v*fivePairHit x s*fivePairHit x m) ≤ _ at h
        linarith only [h,le_max_right (harrisHitBound 5 u) (1-u+u*fiveConditionalHit x z s m)]
    · rw [head_eq,hbase]
      have h := hU _ (fiveConditionalHit x z s m) (le_max_right ..)
      change u*(1-Real.exp (-z)-5*q*(1-Real.exp (-z/5))) ≤ _ at h
      rw [neg_div] at h
      linarith only [h,le_max_right (harrisHitBound 5 u) (1-u+u*fiveConditionalHit x z s m)]
  linarith only [hpos,hBound]

private def midpoint (I : Grid) : ℤ := (I.lo+I.hi)/2

private def leftHalf (I : Grid) : Grid := ⟨I.lo,midpoint I⟩

private def rightHalf (I : Grid) : Grid := ⟨midpoint I,I.hi⟩

private theorem halves_sound {I : Grid} {y : ℝ} (h : I.Contains y) :
    (leftHalf I).Contains y ∨ (rightHalf I).Contains y := by
  rcases le_total y ((value (midpoint I) : ℚ) : ℝ) with hy | hy
  · exact Or.inl ⟨h.1,hy⟩
  · exact Or.inr ⟨hy,h.2⟩

private inductive Axis where
  | x | z | s | m

private def widestAxis (B : FiveBox) : Axis :=
  let x := 8*(B.x.hi-B.x.lo)
  let z := 2*(B.z.hi-B.z.lo)
  let s := 2*(B.s.hi-B.s.lo)
  let m := B.m.hi-B.m.lo
  if z ≤ x && s ≤ x && m ≤ x then .x
  else if s ≤ z && m ≤ z then .z
  else if m ≤ s then .s else .m

private def subdivide (B : FiveBox) : Axis → FiveBox × FiveBox
  | .x => ({B with x := leftHalf B.x},{B with x := rightHalf B.x})
  | .z => ({B with z := leftHalf B.z},{B with z := rightHalf B.z})
  | .s => ({B with s := leftHalf B.s},{B with s := rightHalf B.s})
  | .m => ({B with m := leftHalf B.m},{B with m := rightHalf B.m})

private theorem subdivide_sound {B : FiveBox} {x z s m : ℝ}
    (hc : B.Contains x z s m) (a : Axis) :
    (subdivide B a).1.Contains x z s m ∨ (subdivide B a).2.Contains x z s m := by
  rcases hc with ⟨hx,hz,hs,hm⟩
  cases a
  · rcases halves_sound hx with h | h
    · exact Or.inl ⟨h,hz,hs,hm⟩
    · exact Or.inr ⟨h,hz,hs,hm⟩
  · rcases halves_sound hz with h | h
    · exact Or.inl ⟨hx,h,hs,hm⟩
    · exact Or.inr ⟨hx,h,hs,hm⟩
  · rcases halves_sound hs with h | h
    · exact Or.inl ⟨hx,hz,h,hm⟩
    · exact Or.inr ⟨hx,hz,h,hm⟩
  · rcases halves_sound hm with h | h
    · exact Or.inl ⟨hx,hz,hs,h⟩
    · exact Or.inr ⟨hx,hz,hs,h⟩

private def subdividedCertificate : ℕ → FiveBox → Bool
  | 0,B => fiveCertified B
  | n+1,B =>
    if fiveCertified B then true else
      let boxes := subdivide B (widestAxis B)
      subdividedCertificate n boxes.1 && subdividedCertificate n boxes.2

private theorem subdividedCertificate_sound (n : ℕ) (B : FiveBox)
    {x z s m : ℝ} (h : B.Contains x z s m) (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m)
    (hms : m ≤ s) (hz : x+z ≤ 1) (hc : subdividedCertificate n B = true) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  induction n generalizing B with
  | zero => exact fiveCertified_sound h hs hm hms hz hc
  | succ n ih =>
    by_cases hp : fiveCertified B = true
    · exact fiveCertified_sound h hs hm hms hz hp
    · simp only [subdividedCertificate,if_neg hp,Bool.and_eq_true] at hc
      rcases subdivide_sound h (widestAxis B) with h₁ | h₂
      · exact ih _ h₁ hc.1
      · exact ih _ h₂ hc.2

private def outerBox : FiveBox := ⟨⟨0,unit/5⟩,⟨0,unit⟩,⟨0,unit⟩,⟨0,unit⟩⟩

def fiveSmallCertificate : Bool := subdividedCertificate 50 outerBox

theorem fiveSmall_of_certificate (h : fiveSmallCertificate = true) {x z s m : ℝ}
    (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1/5) (hz₁ : 0 ≤ z) (hz₂ : x+z ≤ 1)
    (hs : x+3*z/5 ≤ s) (hs₂ : s ≤ 1) (hm : x+z/3 ≤ m) (hms : m ≤ s) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  have hh : outerBox.Contains x z s m := by
    norm_num [outerBox,FiveBox.Contains,Grid.Contains,Grid.toBox,Box.Contains,value,unit]
    exact ⟨⟨hx₁,hx₂⟩,⟨hz₁,by linarith⟩,⟨by linarith,hs₂⟩,⟨by linarith,hms.trans hs₂⟩⟩
  exact subdividedCertificate_sound 50 outerBox hh hs hm hms hz₂ h

private inductive Candidate where
  | harris | shared

private def candidateMargin (B : FiveBox) : Candidate → Grid
  | .harris => (premiumI B).add ((remainderI B).add (harrisI B))
  | .shared => (premiumI B).add (sharedI B)

private theorem candidate_le_objective (B : FiveBox) (v : Candidate) :
    (candidateMargin B v).lo ≤ (objectiveI B).lo := by
  change (candidateMargin B v).lo ≤
    ((premiumI B).add (((remainderI B).add ((harrisI B).maximum
      (pairedI B))).maximum (sharedI B))).lo
  cases v
  · exact add_le_add le_rfl ((add_le_add le_rfl (le_max_left ..)).trans (le_max_left ..))
  · exact add_le_add le_rfl (le_max_right ..)

private def checkCandidate (B : FiveBox) (v : Candidate) : Bool :=
  decide (0 < (survivalI B).lo) && decide (0 < (denominatorI B).lo) &&
    (expInputs B).all goodExpInput && decide (0 < (candidateMargin B v).lo)

private def pairConstantI (I : Grid) : Grid :=
  ((fastRI.pow 2).mul I.cachedExp).sub (scale 2 fastRI)

private def checkCentered (B : FiveBox) : Bool :=
  let U := survivalI B
  let D := U.mul (centerGrid U)
  decide (0 < U.lo) && decide (0 < (centerGrid U).lo) &&
    decide (0 < D.lo) && decide (0 < (D.pow 2).lo) &&
    (expInputs B).all goodExpInput &&
    decide (0 < ((premiumI B).add (centeredPairI U (pairConstantI B.s) (pairConstantI B.m))).lo)

private theorem checkCentered_sound {B : FiveBox} {x z s m : ℝ} (h : B.Contains x z s m)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1/5) (hc : checkCentered B = true) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  simp only [checkCentered,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hu₀,hc₀⟩,hd₀⟩,hd₂⟩,hexps⟩,hp⟩
  rcases h with ⟨hx,hz,hs,hm⟩
  let u := Real.exp (-x)
  have hexp {I : Grid} {y : ℝ} (hy : I.Contains y) (hI : I∈expInputs B) :
      I.cachedExp.Contains (Real.exp y) := by
    have h := List.all_eq_true.mp hexps I hI
    simp only [goodExpInput,Bool.and_eq_true,decide_eq_true_eq] at h
    exact hy.cachedExp h.1 h.2
  have eu : (survivalI B).Contains u := hexp hx.neg (by simp [expInputs])
  have ez := hexp hz.neg (by simp [expInputs])
  have es := hexp hs (by simp [expInputs])
  have em := hexp hm (by simp [expInputs])
  have hP : (premiumI B).Contains (fivePremium x z s m) := by
    have h₀ := (contains_pt 1).sub ez
    have h₁ := fast_c_in.sub hx
    have h₂ := h₁.maximum ((scale_in (a := 5) h₁).sub (scale_in (a := 4) h₀))
    have h := ((h₂.mul (fast_r_in.pow 3)).mul ((contains_pt 1).sub (fast_r_in.mul es))).add
      (((scale_in (a := 2) (fast_r_in.pow 5)).mul ((contains_pt 0).maximum
        (hs.sub (scale_in (a := 3) hm)))).mul (es.sub em))
    norm_num at h
    exact h
  have hConst {I : Grid} {y : ℝ} (he : I.cachedExp.Contains (Real.exp y)) :
      (pairConstantI I).Contains (r^2*Real.exp y-2*r) := by
    have h := ((fast_r_in.pow 2).mul he).sub (scale_in (a := 2) fast_r_in)
    norm_num at h
    exact h
  have hs' := centeredPairI_in eu hu₀ (hConst es) (hConst em) hc₀ hd₀ hd₂
  have H := (hP.add hs').pos hp
  have hu : 0<u := Real.exp_pos _
  have he (a : ℝ) : 1+(r^2*Real.exp a-2*r)/u=fivePairHit x a := by
    unfold fivePairHit
    rw [show Real.exp (a-x)=Real.exp a*u by unfold u; rw [sub_eq_add_neg,Real.exp_add]]
    field_simp [hu.ne']
    ring
  have huv : u*(1-r/u)=u-r := by field_simp [hu.ne']
  unfold chordPairScore at H
  rw [he,he,← huv] at H
  have hChord : baseChord u≤baseBudget u := baseChord_le_baseBudget
    (Real.exp_le_exp.2 (by linarith only [hx₁])) (Real.exp_le_one_iff.2 (neg_nonpos.mpr hx₀))
  have hHit : 1-u+u*(1-r/u)*fivePairHit x s*fivePairHit x m≤fiveHitBudget x z s m := by
    unfold fiveHitBudget
    apply le_trans _ (le_max_right ..)
    change _ ≤ 1-u+u*fiveConditionalHit x z s m
    have hl : (1-r/u)*fivePairHit x s*fivePairHit x m ≤ fiveConditionalHit x z s m := le_max_left ..
    nlinarith only [mul_le_mul_of_nonneg_left hl hu.le]
  linarith only [H,hChord,hHit]

private def checkLeaf (B : FiveBox) (tag : Char) : Bool :=
  if tag = '0' then fiveExcluded B
  else if tag = '1' then checkCandidate B .harris
  else if tag = '2' then checkCentered B
  else if tag = '4' then checkCandidate B .shared
  else false

private theorem checkLeaf_sound (B : FiveBox) (tag : Char) (hn : tag ≠ '2')
    (h : checkLeaf B tag = true) : fiveCertified B = true := by
  have hd (v : Candidate) (h : checkCandidate B v = true) : fiveCertified B = true := by
    simp only [checkCandidate,Bool.and_eq_true,decide_eq_true_eq] at h
    unfold fiveCertified
    have hs : 0 < (objectiveI B).lo := h.2.trans_le (candidate_le_objective B v)
    simp [h.1.1.1,h.1.1.2,h.1.2,hs]
  simp only [checkLeaf,if_neg hn] at h
  split_ifs at h
  · simp [fiveCertified,h]
  · exact hd .harris h
  · exact hd .shared h

private def replay : ℕ → FiveBox → List Char → Option (List Char)
  | 0,_,_ | _,_,[] => none
  | n+1,B,tag::tail =>
    if tag = 's' then
      let child := subdivide B (widestAxis B)
      match replay n child.1 tail with
      | none => none
      | some rem => replay n child.2 rem
    else if checkLeaf B tag then some tail else none

private theorem replay_sound (n : ℕ) (B : FiveBox) (code rest : List Char)
    {x z s m : ℝ} (h : B.Contains x z s m) (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m)
    (hms : m ≤ s) (hz : x+z ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1/5) (hc : replay n B code = some rest) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  induction n generalizing B code rest with
  | zero => simp [replay] at hc
  | succ n ih =>
    cases code with
    | nil => simp [replay] at hc
    | cons tag tail =>
      by_cases ht : tag = 's'
      · rw [replay,if_pos ht] at hc
        dsimp only at hc
        cases counter : replay n (subdivide B (widestAxis B)).1 tail with
        | none => simp [counter] at hc
        | some next =>
          rw [counter] at hc
          rcases subdivide_sound h (widestAxis B) with h₁ | h₂
          · exact ih _ _ _ h₁ counter
          · exact ih _ _ _ h₂ hc
      · rw [replay,if_neg ht] at hc
        by_cases hcheck : checkLeaf B tag = true
        · by_cases hp : tag = '2'
          · have hC : checkCentered B = true := by simpa [checkLeaf,hp] using hcheck
            exact checkCentered_sound h hx₀ hx₁ hC
          · exact fiveCertified_sound h hs hm hms hz (checkLeaf_sound B tag hp hcheck)
        · simp [hcheck] at hc

private def coverBoxes : ℕ → FiveBox → List FiveBox
  | 0,B => [B]
  | n+1,B =>
    let S := subdivide B (widestAxis B)
    coverBoxes n S.1++coverBoxes n S.2

private theorem coverBoxes_sound (n : ℕ) (B : FiveBox) {x z s m : ℝ} (h : B.Contains x z s m) :
    ∃ child ∈ coverBoxes n B, child.Contains x z s m := by
  induction n generalizing B with
  | zero => exact ⟨B,List.mem_cons_self,h⟩
  | succ n ih =>
    rcases subdivide_sound h (widestAxis B) with h₁ | h₂
    · obtain ⟨C,hC,hm⟩ := ih _ h₁
      exact ⟨C,List.mem_append_left _ hC,hm⟩
    · obtain ⟨C,hC,hm⟩ := ih _ h₂
      exact ⟨C,List.mem_append_right _ hC,hm⟩

private theorem coverBoxes_length (n : ℕ) (B : FiveBox) : (coverBoxes n B).length = 2^n := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih => simp only [coverBoxes,List.length_append,ih,pow_succ]; omega

def checkFiveChunk (i : Fin (2^7)) (source : String) : Bool :=
  let family := coverBoxes 7 outerBox
  let box := family.get ⟨i.1, by rw [coverBoxes_length]; exact i.2⟩
  (replay 50 box source.toList).isSome

theorem fiveSmall_of_chunks (source : Fin (2^7) → String)
    (h : ∀ j, checkFiveChunk j (source j) = true) {x z s m : ℝ}
    (hx₁ : 0 ≤ x) (hx₂ : x ≤ 1/5) (hz₁ : 0 ≤ z) (hz₂ : x+z ≤ 1)
    (hs : x+3*z/5 ≤ s) (hs₂ : s ≤ 1) (hm : x+z/3 ≤ m) (hms : m ≤ s) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  have hh : outerBox.Contains x z s m := by
    norm_num [outerBox,FiveBox.Contains,Grid.Contains,Grid.toBox,Box.Contains,value,unit]
    exact ⟨⟨hx₁,hx₂⟩,⟨hz₁,by linarith⟩,⟨by linarith,hs₂⟩,⟨by linarith,hms.trans hs₂⟩⟩
  obtain ⟨B,hB,hC⟩ := coverBoxes_sound 7 outerBox hh
  obtain ⟨i,rfl⟩ := List.get_of_mem hB
  let j : Fin (2^7) := ⟨i.1,by rw [← coverBoxes_length 7 outerBox]; exact i.2⟩
  have hv := h j
  unfold checkFiveChunk at hv
  dsimp only [j] at hv
  obtain ⟨rest,hrest⟩ := Option.isSome_iff_exists.mp hv
  exact replay_sound 50 _ _ rest hC hs hm hms hz₂ hx₁ hx₂ hrest


/-- A subdivision whose terminal subtrees have separately checked certificates. -/
inductive FivePlan where
  | terminal (code : String)
  | split (left right : FivePlan)
deriving Inhabited

private def initialFiveChunk (i : Fin (2^7)) : FiveBox :=
  let family := coverBoxes 7 outerBox
  family.get ⟨i.1, by rw [coverBoxes_length]; exact i.2⟩

private def branchBox (B : FiveBox) (right : Bool) : FiveBox :=
  let S := subdivide B (widestAxis B)
  if right then S.2 else S.1

private def pathBox (B : FiveBox) (address : List Bool) : FiveBox :=
  address.foldl branchBox B

def checkFivePlanLeaf (i : Fin (2^7)) (address : List Bool) (code : String) : Bool :=
  (replay 50 (pathBox (initialFiveChunk i) address) code.toList).isSome

/-- All terminal regions of a plan carry a verified interval certificate. -/
inductive FivePlan.Accepted (i : Fin (2^7)) : List Bool → FivePlan → Prop where
  | terminal {p : List Bool} {code : String}
      (h : checkFivePlanLeaf i p code = true) : Accepted i p (.terminal code)
  | split {p : List Bool} {left right : FivePlan}
      (hl : Accepted i (p ++ [false]) left) (hr : Accepted i (p ++ [true]) right) :
      Accepted i p (.split left right)

private theorem FivePlan.Accepted.sound {i : Fin (2^7)} {p : List Bool} {plan : FivePlan}
    (hA : FivePlan.Accepted i p plan)
    {x z s m : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/5)
    (hs : x+3*z/5 ≤ s) (hm : x+z/3 ≤ m) (hms : m ≤ s) (hz : x+z ≤ 1)
    (h : (pathBox (initialFiveChunk i) p).Contains x z s m) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  induction hA with
  | terminal hp =>
    unfold checkFivePlanLeaf at hp
    obtain ⟨rest,hr⟩ := Option.isSome_iff_exists.mp hp
    exact replay_sound 50 _ _ rest h hs hm hms hz hx hx' hr
  | @split p left right hl hr ihl ihr =>
    rcases subdivide_sound h (widestAxis (pathBox (initialFiveChunk i) p)) with h₁ | h₂
    · apply ihl
      simpa [pathBox,List.foldl_append,branchBox] using h₁
    · apply ihr
      simpa [pathBox,List.foldl_append,branchBox] using h₂

theorem fiveSmall_of_plans (source : Fin (2^7) → FivePlan)
    (h : ∀ i, FivePlan.Accepted i [] (source i)) {x z s m : ℝ}
    (hx : 0≤x) (hx' : x≤1/5) (hz : 0≤z) (hz' : x+z≤1)
    (hs : x+3*z/5≤s) (hs' : s≤1) (hm : x+z/3≤m) (hms : m≤s) :
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+fiveHitBudget x z s m := by
  have hh : outerBox.Contains x z s m := by
    norm_num [outerBox,FiveBox.Contains,Grid.Contains,Grid.toBox,Box.Contains,value,unit]
    exact ⟨⟨hx,hx'⟩,⟨hz,by linarith⟩,⟨by linarith,hs'⟩,⟨by linarith,hms.trans hs'⟩⟩
  obtain ⟨B,hB,hC⟩ := coverBoxes_sound 7 outerBox hh
  obtain ⟨i,rfl⟩ := List.get_of_mem hB
  let j : Fin (2^7) := ⟨i.1,by rw [← coverBoxes_length 7 outerBox]; exact i.2⟩
  exact (h j).sound hx hx' hs hm hms hz' hC

end
end SubadditiveProphet.Budgets
