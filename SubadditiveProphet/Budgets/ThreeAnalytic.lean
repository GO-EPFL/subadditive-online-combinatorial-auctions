import SubadditiveProphet.Integrals
import SubadditiveProphet.Budgets.ThreeRecords
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The overlap and rearrangement inequalities for the three-record budget. -/
namespace SubadditiveProphet.Budgets.ThreeAnalytic
open Real
open scoped BigOperators
noncomputable section

private theorem r_pos : 0 < r := exp_pos _
private theorem r_le_one : r ≤ 1 := exp_le_one_iff.mpr (by norm_num)
private theorem c_nonneg : 0 ≤ c := sub_nonneg.mpr r_le_one

private theorem r_mul_exp_le_one {x : ℝ} (hx : x ≤ 1) : r*exp x ≤ 1 := by
  rw [r,← exp_add]
  exact exp_le_one_iff.mpr (by linarith)

/-- The two-rival mass function is increasing in each prior pair overlap on
the feasible range. Replacing both by the common prior overlap bounds the
mass from below. -/
theorem replace_prior_overlaps {l l₁ l₂ σ : ℝ} (h₁ : l ≤ l₁) (h₂ : l ≤ l₂)
    (hσ : σ ≤ 1) (hcomb : σ+l₂-l ≤ 1) :
    exp l*(2-r*exp σ) ≤ exp l₁+exp l₂-r*exp (σ+l₁+l₂-l) := by
  have hsign : 0 ≤ 1-r*exp σ := sub_nonneg.mpr (r_mul_exp_le_one hσ)
  have hsign' : 0 ≤ 1-r*exp (σ+l₂-l) := sub_nonneg.mpr (r_mul_exp_le_one hcomb)
  have he₀ : exp l * exp (σ+l₂-l) = exp l₂ * exp σ := by rw [← exp_add,← exp_add]; congr 1; ring
  have he₁ : exp l₁ * exp (σ+l₂-l) = exp (σ+l₁+l₂-l) := by rw [← exp_add]; congr 1; ring
  calc
    _ = exp l+exp l*(1-r*exp σ) := by ring
    _ ≤ exp l+exp l₂*(1-r*exp σ) := add_le_add le_rfl (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₂) hsign)
    _ = exp l*(1-r*exp (σ+l₂-l))+exp l₂ := by linear_combination (-r)*he₀.symm
    _ ≤ exp l₁*(1-r*exp (σ+l₂-l))+exp l₂ := add_le_add
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₁) hsign') le_rfl
    _ = _ := by linear_combination (-r)*he₁

/-- Rebate credits may cap the mass at the upper interpolation vertex.
The loss from that cap is bounded by the difference of overlap exponentials. -/
theorem clipped_mass_gap {a l σ v : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hls : l ≤ σ) (hσ : σ ≤ 1)
    (hv : a*exp l*(2-r*exp σ) ≤ v) :
    (1+c)*a-min ((1+c)*a) v ≤ a*r*(exp σ-exp l) := by
  have hE : 1 ≤ exp l := one_le_exp_iff.mpr hl
  have hS : r*exp σ ≤ 1 := r_mul_exp_le_one hσ
  have hsign : 0 ≤ 2-r-r*exp σ := by linarith only [r_le_one,hS]
  have haux := mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hE) hsign)
  by_cases h : v ≤ (1+c)*a
  · rw [min_eq_right h]
    unfold c
    nlinarith only [haux,hv]
  · rw [min_eq_left (le_of_not_ge h),sub_self]
    exact mul_nonneg (mul_nonneg ha r_pos.le) (sub_nonneg.mpr (exp_le_exp.mpr hls))

/-- With the manuscript's values a=r u and λ=r/u, the omitted part of the
ordinary two-rival premium is at most r⁴ u (exp σ − exp l). -/
theorem prior_premium_shortfall {u l l₁ l₂ σ v premium : ℝ} (hu : 0 < u)
    (hl : 0 ≤ l) (h₁ : l ≤ l₁) (h₂ : l ≤ l₂) (hls : l ≤ σ)
    (hσ : σ ≤ 1) (hcomb : σ+l₂-l ≤ 1)
    (hv : (r*u)*(exp l₁+exp l₂-r*exp (σ+l₁+l₂-l)) ≤ v)
    (hp : (r/u)*(r*u)*(min ((1+c)*(r*u)) v-r*u) ≤ premium) :
    r^3*c*u-premium ≤ r^4*u*(exp σ-exp l) := by
  have ha : 0 ≤ r*u := mul_nonneg r_pos.le hu.le
  have hm : (r*u)*exp l*(2-r*exp σ) ≤ v := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (replace_prior_overlaps h₁ h₂ hσ hcomb) ha).trans hv
  have h := mul_le_mul_of_nonneg_left (clipped_mass_gap ha hl hls hσ hm)
    (mul_nonneg (div_nonneg r_pos.le hu.le) ha)
  have hcoeff : (r/u)*(r*u) = r^2 := by field_simp [hu.ne']
  rw [hcoeff] at h hp
  nlinarith only [h,hp]

/-- The same bound incorporates both parts of the bump when the chord slope
is multiplied by 1+Y. -/
theorem prior_premium_shortfall_with_bump {u l l₁ l₂ σ v premium Y : ℝ} (hu : 0 < u)
    (hl : 0 ≤ l) (h₁ : l ≤ l₁) (h₂ : l ≤ l₂) (hls : l ≤ σ)
    (hσ : σ ≤ 1) (hcomb : σ+l₂-l ≤ 1) (hY : 0 ≤ Y)
    (hv : (r*u)*(exp l₁+exp l₂-r*exp (σ+l₁+l₂-l)) ≤ v)
    (hp : (r/u)*(r*u)*(1+Y)*(min ((1+c)*(r*u)) v-r*u) ≤ premium) :
    r^3*c*u*(1+Y)-premium ≤ (1+Y)*r^4*u*(exp σ-exp l) := by
  have hpos : 0 < 1+Y := by linarith
  have hp' : (r/u)*(r*u)*(min ((1+c)*(r*u)) v-r*u) ≤ premium/(1+Y) := by
    apply (le_div_iff₀ hpos).mpr
    exact (show (r/u)*(r*u)*(min ((1+c)*(r*u)) v-r*u)*(1+Y) =
      (r/u)*(r*u)*(1+Y)*(min ((1+c)*(r*u)) v-r*u) by ring).trans_le hp
  have h := mul_le_mul_of_nonneg_left (prior_premium_shortfall hu hl h₁ h₂ hls hσ hcomb hv hp') hpos.le
  have he : (1+Y)*(r^3*c*u-premium/(1+Y)) = r^3*c*u*(1+Y)-premium := by field_simp [hpos.ne']
  rw [he] at h
  nlinarith only [h]

private theorem exp_tangent (m x : ℝ) : exp m*(1+x-m) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-m)) (exp_pos m).le
  rw [← exp_add, show m+(x-m)=x by ring] at h
  linarith only [h,show exp m*(1+(x-m))=exp m*(1+x-m) by ring]

theorem sum_pair_exp_jensen (x a b d : ℝ) :
    3*exp (x+(a+b+d)/3) ≤ exp (x+a)+exp (x+b)+exp (x+d) := by
  let m := x+(a+b+d)/3
  have ha := exp_tangent m (x+a)
  have hb := exp_tangent m (x+b)
  have hd := exp_tangent m (x+d)
  change 3*exp m ≤ _
  dsimp only [m] at ha hb hd ⊢
  nlinarith only [ha,hb,hd]

theorem sum_pair_exp_at_least_base {x a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    3*exp x ≤ exp (x+a)+exp (x+b)+exp (x+d) := by
  have h1 := exp_le_exp.mpr (show x ≤ x+a by linarith)
  have h2 := exp_le_exp.mpr (show x ≤ x+b by linarith)
  have h3 := exp_le_exp.mpr (show x ≤ x+d by linarith)
  linarith only [h1,h2,h3]

private theorem exp_pair_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp a+exp b-1 ≤ exp (a+b) := by
  rw [exp_add]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr ha)) (sub_nonneg.mpr (one_le_exp_iff.mpr hb))]

theorem sum_pair_exp_upper {x a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    exp (x+a)+exp (x+b)+exp (x+d)-3*exp x ≤ exp x*(exp (a+b+d)-1) := by
  have hab := exp_pair_upper ha hb
  have hd' := exp_pair_upper (add_nonneg ha hb) hd
  have h : exp a+exp b+exp d-3 ≤ exp (a+b+d)-1 := by linarith only [hab,hd']
  rw [exp_add x a,exp_add x b,exp_add x d]
  nlinarith only [mul_le_mul_of_nonneg_left h (exp_pos x).le]

private theorem exp_increment_le {x s : ℝ} (hs : 0 ≤ s) (hxs : x+s ≤ 1) :
    exp (x+s)-exp x ≤ exp 1*s := by
  have h := Real.add_one_le_exp (-s)
  have he : exp (x+s)*exp (-s) = exp x := by rw [←exp_add,show x+s+-s=x by ring]
  have ha := mul_le_mul_of_nonneg_left h (exp_pos (x+s)).le
  rw [he] at ha
  have hb := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxs) hs
  nlinarith only [ha,hb]

theorem sum_pair_exp_upper_linear {x a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : x+a+b+d ≤ 1) : exp (x+a)+exp (x+b)+exp (x+d)-3 ≤ 3*(exp x-1)+exp 1*(a+b+d) := by
  have ha' := exp_increment_le (x := x) ha (by linarith)
  have hb' := exp_increment_le (x := x) hb (by linarith)
  have hd' := exp_increment_le (x := x) hd (by linarith)
  linarith only [ha',hb',hd',show exp 1*(a+b+d)=exp 1*a+exp 1*b+exp 1*d by ring]

/-- Pair-only coincidence weight in units of r³. -/
def pairWeight (u : ℝ) : ℝ := c*(3*u-u^2)

/-- All-coincident weight in units of r³, including the synchronous rebate
deduction when enabled. The date variable is u=exp(-s). -/
def allWeight (sync : Bool) (x y u : ℝ) : ℝ :=
  3*((3-r)*u-r*u^2)-3*r*exp x*u+3*c*u*(1-u)-(3*c*r/2)*exp x*u -
    if sync then 3*exp x*(2*r*u-r^2*u^2)-exp (2*x+y) else 0

def derivativeGap (sync : Bool) (x : ℝ) : ℝ :=
  6+c-6*r-exp x*(if sync then 9*r-6*r^2 else 3*r)-(4+exp x*(3*r))*(c/2)

def slopeCorrection (sync : Bool) (x : ℝ) : ℝ := max 0 (-(derivativeGap sync x))

def correctedAllWeight (sync : Bool) (x y u : ℝ) : ℝ :=
  allWeight sync x y u + slopeCorrection sync x*(u-r)

theorem pair_weight_mono : MonotoneOn pairWeight (Set.Icc r 1) := by
  intro u hu v hv huv
  have hsum : 0 ≤ 3-u-v := by linarith only [hu.2,hv.2]
  have heq : pairWeight v-pairWeight u = (v-u)*c*(3-u-v) := by unfold pairWeight; ring
  apply sub_nonneg.mp
  rw [heq]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr huv) c_nonneg) hsum

private def curvature (sync : Bool) (x : ℝ) : ℝ :=
  3*r+2*c-(if sync then 3*r^2*exp x else 0)

private theorem curvature_nonneg (sync : Bool) {x : ℝ} (hx : x ≤ 1) : 0 ≤ curvature sync x := by
  cases sync with
  | false =>
      simp only [curvature, Bool.false_eq_true, if_false, sub_zero]
      exact add_nonneg (mul_nonneg (by norm_num) r_pos.le) (mul_nonneg (by norm_num) c_nonneg)
  | true =>
      simp only [curvature,if_true]
      nlinarith only [mul_nonneg r_pos.le (sub_nonneg.mpr (r_mul_exp_le_one hx)),c_nonneg]

/-- The correction makes the difference of the all and pair weights
increasing in u. Quadratic secants prove the derivative bound exactly. -/
theorem corrected_gap_mono (sync : Bool) {x y : ℝ} (hx : x ≤ 1) :
    MonotoneOn (fun u => correctedAllWeight sync x y u-pairWeight u) (Set.Icc r 1) := by
  intro u hu v hv huv
  have hsum : 0 ≤ 2-(u+v) := by linarith only [hu.2,hv.2]
  have hfix : 0 ≤ derivativeGap sync x+slopeCorrection sync x := by
    unfold slopeCorrection
    linarith only [le_max_right (0:ℝ) (-(derivativeGap sync x))]
  have hsign := mul_nonneg (sub_nonneg.mpr huv)
    (add_nonneg hfix (mul_nonneg (curvature_nonneg sync hx) hsum))
  have heq : correctedAllWeight sync x y v-pairWeight v -
      (correctedAllWeight sync x y u-pairWeight u) =
      (v-u)*(derivativeGap sync x+slopeCorrection sync x + curvature sync x*(2-(u+v))) := by
    cases sync <;> simp [correctedAllWeight, allWeight, pairWeight, curvature, derivativeGap, c] <;> ring
  apply sub_nonneg.mp
  rw [heq]
  exact hsign

theorem pair_weight_antitone_date : AntitoneOn (fun s => pairWeight (exp (-s))) (Set.Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  have hpre (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : exp (-z) ∈ Set.Icc r 1 := by
    exact ⟨exp_le_exp.mpr (by linarith only [hz.2]), exp_le_one_iff.mpr (by linarith only [hz.1])⟩
  exact pair_weight_mono (hpre t ht) (hpre s hs) (exp_le_exp.mpr (neg_le_neg hst))

theorem corrected_gap_antitone_date (sync : Bool) {x y : ℝ} (hx : x ≤ 1) :
    AntitoneOn (fun s => correctedAllWeight sync x y (exp (-s))-pairWeight (exp (-s))) (Set.Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  have hpre (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : exp (-z) ∈ Set.Icc r 1 := by
    exact ⟨exp_le_exp.mpr (by linarith only [hz.2]), exp_le_one_iff.mpr (by linarith only [hz.1])⟩
  exact corrected_gap_mono sync (y := y) hx (hpre t ht) (hpre s hs) (exp_le_exp.mpr (neg_le_neg hst))

open MeasureTheory

private theorem date_integrable {f : ℝ → ℝ} (hf : Continuous f) {A : Set ℝ}
    (hA : A ⊆ Set.Icc 0 1) : IntegrableOn f A volume :=
  (hf.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).mono_set hA

/-- A decreasing date weight is maximized, among sets of fixed measure, by
placing the set at the earliest dates. -/
theorem left_pack {f : ℝ → ℝ} (hf : Continuous f) (hf' : AntitoneOn f (Set.Icc 0 1))
    {A : Set ℝ} (hA : MeasurableSet A) (hAs : A ⊆ Set.Icc 0 1) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hmass : volume.real A = x) :
    (∫ s in A, f s) ≤ ∫ s in Set.Icc 0 x, f s := by
  classical
  let B := Set.Icc (0:ℝ) x
  have hB : MeasurableSet B := measurableSet_Icc
  have hBs : B ⊆ Set.Icc 0 1 := fun s hs => ⟨hs.1,hs.2.trans hx.2⟩
  let g (s : ℝ) := f s-f x
  have hg : Continuous g := hf.sub continuous_const
  have hpoint (s : ℝ) : A.indicator g s ≤ B.indicator g s := by
    by_cases ha : s ∈ A <;> by_cases hb : s ∈ B
    · simp [Set.indicator_of_mem ha,Set.indicator_of_mem hb]
    · have hxs : x ≤ s := by
        apply le_of_not_gt
        intro h
        exact hb ⟨(hAs ha).1,h.le⟩
      rw [Set.indicator_of_mem ha,Set.indicator_of_notMem hb]
      exact sub_nonpos.mpr (hf' hx (hAs ha) hxs)
    · rw [Set.indicator_of_notMem ha,Set.indicator_of_mem hb]
      exact sub_nonneg.mpr (hf' (hBs hb) hx hb.2)
    · rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem hb]
  have h := integral_mono ((date_integrable hg hAs).integrable_indicator hA)
    ((date_integrable hg hBs).integrable_indicator hB) hpoint
  rw [integral_indicator hA,integral_indicator hB] at h
  change (∫ s in A, f s-f x) ≤ ∫ s in B, f s-f x at h
  rw [integral_sub (date_integrable hf hAs) (date_integrable continuous_const hAs),
    integral_sub (date_integrable hf hBs) (date_integrable continuous_const hBs)] at h
  have hmB : volume.real B = x := by
    dsimp [B]
    simp only [volume_real_Icc_of_le hx.1,sub_zero]
  simp only [setIntegral_const,smul_eq_mul,hmass,hmB] at h
  exact (sub_le_sub_iff_right _).mp h

/-- Packing the all-coincident dates first and the pair-only dates second is
valid whenever the pair weight and the difference of weights decrease in date. -/
theorem left_pack_two_weights {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgap : AntitoneOn (fun s => f s-g s) (Set.Icc 0 1)) (hpair : AntitoneOn g (Set.Icc 0 1))
    {E P : Set ℝ} (hE : MeasurableSet E) (hP : MeasurableSet P)
    (hEs : E ⊆ Set.Icc 0 1) (hPs : P ⊆ Set.Icc 0 1) (hdisj : Disjoint E P)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hxy : x+y ∈ Set.Icc 0 1)
    (hmassE : volume.real E = x) (hmassU : volume.real (E∪P) = x+y) :
    (∫ s in E, f s)+(∫ s in P, g s) ≤
      (∫ s in Set.Icc 0 x, f s-g s)+(∫ s in Set.Icc 0 (x+y), g s) := by
  have he := left_pack (hf.sub hg) hgap hE hEs hx hmassE
  have hu := left_pack hg hpair (hE.union hP) (Set.union_subset hEs hPs) hxy hmassU
  change (∫ s in E, f s-g s) ≤ ∫ s in Set.Icc 0 x, f s-g s at he
  rw [integral_sub (date_integrable hf hEs) (date_integrable hg hEs)] at he
  rw [setIntegral_union hdisj hP (date_integrable hg hEs) (date_integrable hg hPs)] at hu
  linarith only [he,hu]

def smoothK : ℝ := r^3*c/2

def allMomentCost (sync : Bool) (x y amount A B : ℝ) : ℝ :=
  3*((3-r)*A-r*B)-3*r*exp x*A+3*c*(A-B)-(3*c*r/2)*exp x*A -
    if sync then 3*exp x*(2*r*A-r^2*B)-exp (2*x+y)*amount else 0

def pairMomentCost (A B : ℝ) : ℝ := c*(3*A-B)

def syncMomentDeduction (x y amount A B : ℝ) : ℝ :=
  r^3*(3*exp x*(2*r*A-r^2*B)-exp (2*x+y)*amount)

/-- The two moment pairs describe the all-coincident and pair-only date sets.
The term in sExp records the ordinary and smooth premium losses outside E. -/
def rawOldSmooth (x y sExp e₁ e₂ p₁ p₂ : ℝ) : ℝ :=
  3*r^3*((3-r)*e₁-r*e₂)+2*r^3*c*p₁ + 6*smoothK*(e₁-e₂)+2*smoothK*(p₁-p₂) +
    (1+c/2)*r^4*((c-e₁)*sExp-3*(1-r*exp x)) - r^2*(sExp-3)+r^3*(exp (2*x+y)-1)

def overlapConstant (x y : ℝ) : ℝ :=
  -3*(r^2-r^4*c)*(exp (x+y/3)-1)+r^3*(exp (2*x+y)-1) +
    (3*r^5+3*(c/2)*r^4)*(exp x-1)+smoothK*c*r*exp x*(exp y-1)

/-- Jensen's lower bound is applied only to the negative coefficient of the
sum of pair overlap exponentials. The correction with e₁ uses the weaker
bound 3 exp x, and the positive smooth term uses the upper exponential bound. -/
theorem raw_to_weighted (sync : Bool) {x y sExp e₁ e₂ p₁ p₂ : ℝ}
    (he : 0 ≤ e₁) (hbase : 3*exp x ≤ sExp)
    (hjensen : 3*exp (x+y/3) ≤ sExp)
    (hupper : sExp-3*exp x ≤ exp x*(exp y-1)) :
    rawOldSmooth x y sExp e₁ e₂ p₁ p₂ - (if sync then syncMomentDeduction x y x e₁ e₂ else 0) ≤
      r^3*(allMomentCost sync x y x e₁ e₂ + pairMomentCost p₁ p₂)+overlapConstant x y := by
  have hc : c ≤ 1 := sub_le_self _ r_pos.le
  have hr2 : r^2 ≤ 1 := pow_le_one₀ r_pos.le r_le_one
  have hrc : r^2*c ≤ 1 := (mul_le_mul_of_nonneg_right hr2 c_nonneg).trans (by simpa using hc)
  have hjC : 0 ≤ r^2-r^4*c := by nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hrc)]
  have ha := mul_le_mul_of_nonneg_left hjensen hjC
  have hb := mul_le_mul_of_nonneg_left hupper
    (mul_nonneg (mul_nonneg (div_nonneg c_nonneg (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg r_pos.le 4)) c_nonneg)
  have hd := mul_nonneg
    (mul_nonneg (mul_nonneg (by linarith only [c_nonneg] : 0 ≤ 1+c/2) (pow_nonneg r_pos.le 4)) he)
    (sub_nonneg.mpr hbase)
  cases sync <;>
    simp [rawOldSmooth,syncMomentDeduction,allMomentCost,pairMomentCost,overlapConstant,smoothK,c] <;>
    unfold c at ha hb hd <;> nlinarith only [ha,hb,hd]

def oldPacked (x y : ℝ) : ℝ :=
  let u := exp (-x)
  let X := exp x
  let v := exp (-y)
  let Q := r^3*((3-2*r)*(1-u)-r/2*(1-u*u)+r^2*x)
  let W := 3*r^4*((X-1)*(1-u)-r*(X-1-x))
  3*Q + 2*r^3*c*(u-u*v) - 3*(r^2-r^4*c)*(exp (x+y/3)-1)+r^3*(exp (2*x+y)-1)-W

def smoothPacked (x y : ℝ) : ℝ :=
  let u := exp (-x)
  let v := exp (-y)
  smoothK*(3*(1-u)*(1-u)+2*(u-u*v)-(u*u-u*u*v*v)) + exp x*(exp y-1)*(smoothK*c*r)

def syncPacked (x y : ℝ) : ℝ :=
  let u := exp (-x)
  3*r^3*exp x*(2*r*(1-u)-r^2/2*(1-u*u))-r^3*exp (2*x+y)*x

def boostPacked (recover : Bool) (x y : ℝ) : ℝ :=
  (if recover then 6-3*r else 6)*boost*x + 2*boost*y +
    ((7/25)*(1-earlyExp)^2*r^4)*(3*(exp x-1)+exp 1*y)

def packedShortfall (sync recover : Bool) (x y : ℝ) : ℝ :=
  oldPacked x y - (if sync then syncPacked x y else 0) + smoothPacked x y + boostPacked recover x y +
    slopeCorrection sync x*x*(r^3*c)

/-- Evaluation after packing E=[0,x] and P=[x,x+y]. The extra smooth
correction cancels because exp x (1-exp(-x))=exp x-1. -/
theorem packed_moments_eq (sync : Bool) (x y : ℝ) :
    let u := exp (-x)
    let v := exp (-y)
    r^3*(allMomentCost sync x y x (1-u) ((1-u*u)/2) +
      pairMomentCost (u-u*v) ((u*u-u*u*v*v)/2))+ overlapConstant x y =
      oldPacked x y - (if sync then syncPacked x y else 0) + smoothPacked x y := by
  have hinv : exp x*exp (-x) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  cases sync <;> simp [allMomentCost,pairMomentCost,overlapConstant,oldPacked,syncPacked,smoothPacked,smoothK] <;>
    linear_combination (3*c*r^4/2)*hinv

def firstMoment (A : Set ℝ) : ℝ := ∫ s in A, exp (-s)
def secondMoment (A : Set ℝ) : ℝ := ∫ s in A, (exp (-s))^2

private theorem integral_quadratic_date {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) (l q d : ℝ) :
    (∫ s in A, l*exp (-s)+q*(exp (-s))^2+d) =
      l*firstMoment A+q*secondMoment A+d*volume.real A := by
  have h₁ : Continuous (fun s : ℝ => l*exp (-s)) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => q*(exp (-s))^2) := by fun_prop
  have h₃ : Continuous (fun s : ℝ => l*exp (-s)+q*(exp (-s))^2) := by fun_prop
  have h₄ : Continuous (fun _ : ℝ => d) := continuous_const
  rw [integral_add (date_integrable h₃ hA) (date_integrable h₄ hA),
    integral_add (date_integrable h₁ hA) (date_integrable h₂ hA), integral_const_mul, integral_const_mul,
    setIntegral_const]
  simp only [firstMoment,secondMoment,smul_eq_mul]
  ring

theorem integral_pair_weight {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    (∫ s in A, pairWeight (exp (-s))) = pairMomentCost (firstMoment A) (secondMoment A) := by
  have hf (s : ℝ) : pairWeight (exp (-s)) = (3*c)*exp (-s)+(-c)*(exp (-s))^2+0 := by
    unfold pairWeight
    ring
  simp_rw [hf]
  rw [integral_quadratic_date hA]
  unfold pairMomentCost
  ring

theorem integral_all_weight (sync : Bool) (x y : ℝ) {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    (∫ s in A, allWeight sync x y (exp (-s))) =
      allMomentCost sync x y (volume.real A) (firstMoment A) (secondMoment A) := by
  let l := 3*(3-r)-3*r*exp x+3*c-(3*c*r/2)*exp x-(if sync then 6*r*exp x else 0)
  let q := -3*r-3*c+(if sync then 3*r^2*exp x else 0)
  let d := if sync then exp (2*x+y) else 0
  have hf (s : ℝ) : allWeight sync x y (exp (-s)) = l*exp (-s)+q*(exp (-s))^2+d := by
    cases sync <;> simp [allWeight,l,q,d] <;> ring
  simp_rw [hf]
  rw [integral_quadratic_date hA]
  cases sync <;> simp [allMomentCost,l,q,d] <;> ring

private theorem exponential_interval_moment {a b m : ℝ} (hab : a ≤ b) (hm : m ≠ 0) :
    (∫ s in Set.Icc a b, exp (-m*s)) = (exp (-m*a)-exp (-m*b))/m := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hm)]
  simp [integral_exp,div_eq_inv_mul]
  ring

theorem first_moment_interval {a b : ℝ} (hab : a ≤ b) :
    firstMoment (Set.Icc a b) = exp (-a)-exp (-b) := by
  simpa [firstMoment] using exponential_interval_moment (m := 1) hab (by norm_num)

private theorem exp_square_eq (s : ℝ) : (exp (-s))^2 = exp (-2*s) := by
  rw [pow_two,←exp_add]
  congr 1
  ring

theorem second_moment_interval {a b : ℝ} (hab : a ≤ b) :
    secondMoment (Set.Icc a b) = ((exp (-a))^2-(exp (-b))^2)/2 := by
  simp only [secondMoment,exp_square_eq]
  exact exponential_interval_moment (m := 2) hab (by norm_num)

/-- The exact premium-loss integral after deleting the common dates.
The prefix integral hypothesis is realized by `outside_grid_identity`
on finite date cells. -/
theorem outside_overlap_integral {E : Set ℝ} (hE : MeasurableSet E) (hEs : E ⊆ Set.Icc 0 1)
    (l : ℝ → ℝ) {x : ℝ} (hInt : IntegrableOn (fun s => exp (-s)*exp (l s)) (Set.Icc 0 1 \ E))
    (hprefix : (∫ s in Set.Icc 0 1 \ E, exp (-s)*exp (l s)) = 1-r*exp x)
    (sExp : ℝ) :
    (∫ s in Set.Icc 0 1 \ E, exp (-s)*(sExp-3*exp (l s))) =
      (c-firstMoment E)*sExp-3*(1-r*exp x) := by
  let A := Set.Icc (0:ℝ) 1
  have hC : Continuous (fun s : ℝ => exp (-s)) := by fun_prop
  have hWhole : firstMoment A = c := by
    dsimp [A]
    rw [first_moment_interval (by norm_num : (0:ℝ) ≤ 1)]
    simp [c,r]
  have hRem : (∫ s in A \ E, exp (-s)) = c-firstMoment E := by
    rw [setIntegral_sdiff hE (date_integrable hC Set.Subset.rfl) hEs]
    exact congrArg (·-firstMoment E) hWhole
  have hfun (s : ℝ) : exp (-s)*(sExp-3*exp (l s)) = sExp*exp (-s)-3*(exp (-s)*exp (l s)) := by ring
  simp_rw [hfun]
  rw [integral_sub ((date_integrable hC Set.sdiff_subset).const_mul sExp) (hInt.const_mul 3),
    integral_const_mul,integral_const_mul,hRem,hprefix]
  ring

private theorem first_moment_nonneg (A : Set ℝ) : 0 ≤ firstMoment A := by
  unfold firstMoment
  exact integral_nonneg (fun _ => (exp_pos _).le)

private theorem first_moment_le_mass {A : Set ℝ} (hA : MeasurableSet A) (hAs : A ⊆ Set.Icc 0 1) :
    firstMoment A ≤ volume.real A := by
  unfold firstMoment
  have hf : Continuous (fun s : ℝ => exp (-s)) := by fun_prop
  have h := setIntegral_mono_on (date_integrable hf hAs) (date_integrable (continuous_const (y := (1:ℝ))) hAs)
    hA (fun s hs => exp_le_one_iff.mpr (neg_nonpos.mpr (hAs hs).1))
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h

theorem packed_weights_bound (sync : Bool) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ 1)
    {E P : Set ℝ} (hE : MeasurableSet E) (hP : MeasurableSet P) (hEs : E ⊆ Set.Icc 0 1)
    (hPs : P ⊆ Set.Icc 0 1) (hdisj : Disjoint E P)
    (hMassE : volume.real E=x) (hMassP : volume.real P=y) :
    allMomentCost sync x y x (firstMoment E) (secondMoment E) + pairMomentCost (firstMoment P) (secondMoment P) ≤
      let u := exp (-x)
      let v := exp (-y)
      allMomentCost sync x y x (1-u) ((1-u*u)/2) +
        pairMomentCost (u-u*v) ((u*u-u*u*v*v)/2) + slopeCorrection sync x*c*x := by
  let f (s : ℝ) := allWeight sync x y (exp (-s))
  let g (s : ℝ) := pairWeight (exp (-s))
  let fc (s : ℝ) := correctedAllWeight sync x y (exp (-s))
  let term (s : ℝ) := slopeCorrection sync x*(exp (-s)-r)
  have hf : Continuous f := by
    cases sync <;> dsimp [f,allWeight] <;> fun_prop
  have hg : Continuous g := by unfold g pairWeight; fun_prop
  have ht : Continuous term := by unfold term; fun_prop
  have hfc : Continuous fc := hf.add ht
  have hsign : 0 ≤ slopeCorrection sync x := le_max_left _ _
  have hpositive : (∫ s in E, f s) ≤ ∫ s in E, fc s := by
    apply setIntegral_mono_on (date_integrable hf hEs) (date_integrable hfc hEs) hE
    intro s hs
    have hs' := exp_le_exp.mpr (show (-1:ℝ) ≤ -s by linarith only [(hEs hs).2])
    have hc : 0 ≤ term s := mul_nonneg hsign (sub_nonneg.mpr hs')
    exact le_add_of_nonneg_right hc
  have hMassU : volume.real (E∪P) = x+y := by
    have hle : volume (Set.Icc (0:ℝ) 1) ≠ ⊤ := isCompact_Icc.measure_ne_top
    rw [measureReal_union hdisj hP (ne_top_of_le_ne_top hle (measure_mono hEs))
      (ne_top_of_le_ne_top hle (measure_mono hPs)), hMassE, hMassP]
  have hp := left_pack_two_weights hfc hg (corrected_gap_antitone_date sync (by linarith)) pair_weight_antitone_date
    hE hP hEs hPs hdisj ⟨hx,by linarith⟩ ⟨by linarith,hxy⟩ hMassE hMassU
  have h1 : Set.Icc 0 x ⊆ Set.Icc (0:ℝ) 1 := fun s hs => ⟨hs.1,by linarith [hs.2]⟩
  have h2 : Set.Icc 0 (x+y) ⊆ Set.Icc (0:ℝ) 1 := fun s hs => ⟨hs.1,hs.2.trans hxy⟩
  rw [integral_sub (date_integrable hfc h1) (date_integrable hg h1)] at hp
  change (∫ s in E, fc s)+(∫ s in P, g s) ≤
    ((∫ s in Set.Icc 0 x, f s+term s) - (∫ s in Set.Icc 0 x, g s)) + (∫ s in Set.Icc 0 (x+y), g s) at hp
  rw [integral_add (date_integrable hf h1) (date_integrable ht h1)] at hp
  have htCap : (∫ s in Set.Icc 0 x, term s) ≤ slopeCorrection sync x*c*x := by
    have ht' : Continuous (fun _ : ℝ => slopeCorrection sync x*c) := continuous_const
    have h := setIntegral_mono_on (date_integrable ht h1) (date_integrable ht' h1) measurableSet_Icc (fun s hs =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)) r) hsign)
    simpa only [setIntegral_const,smul_eq_mul, volume_real_Icc_of_le hx,sub_zero,mul_comm x] using h
  have he := integral_all_weight sync x y hEs
  rw [hMassE] at he
  have hf₁ := integral_all_weight sync x y h1
  have hg₁ := integral_pair_weight h1
  have hg₂ := integral_pair_weight h2
  have hgP := integral_pair_weight hPs
  rw [← he,← hgP]
  change (∫ s in E,f s)+(∫ s in P,g s) ≤ _
  change (∫ s in Set.Icc 0 x,f s) = _ at hf₁
  change (∫ s in Set.Icc 0 x,g s) = _ at hg₁
  change (∫ s in Set.Icc 0 (x+y),g s) = _ at hg₂
  rw [hf₁,hg₁,hg₂,volume_real_Icc_of_le hx,sub_zero] at hp
  simp only [first_moment_interval hx,first_moment_interval (show (0:ℝ) ≤ x+y by linarith),
    second_moment_interval hx,second_moment_interval (show (0:ℝ) ≤ x+y by linarith),neg_zero,exp_zero,
    neg_add,exp_add, pow_two] at hp ⊢
  unfold pairMomentCost at hp ⊢
  nlinarith only [hp,hpositive,htCap]

/-- The discrete version of the outside-E overlap identity. The exponent is
the number of noncoincident predecessors, which packs out common dates. -/
def precedingCount (S : Finset ℕ) (i : ℕ) : ℕ := (S.filter (fun j => j < i)).card

theorem outside_prefix_survival (w : ℝ) (S : Finset ℕ) :
    (∑ i ∈ S, (1-w)*w^(precedingCount S i)) = 1-w^S.card := by
  classical
  unfold precedingCount
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
      have hn : a ∉ S := fun hm => lt_irrefl _ (ha a hm)
      have hprefix : (insert a S).filter (fun j => j < a) = S := by
        rw [Finset.filter_insert,if_neg (lt_irrefl a)]
        exact Finset.filter_true_of_mem ha
      have hprefix' (i : ℕ) (hi : i ∈ S) : (insert a S).filter (fun j => j < i) = S.filter (fun j => j < i) := by
        rw [Finset.filter_insert,if_neg (not_lt_of_ge (ha i hi).le)]
      rw [Finset.card_insert_of_notMem hn,Finset.sum_insert hn,hprefix]
      have he : (∑ i ∈ S, (1-w)*w^((insert a S).filter (fun j => j < i)).card) = 1-w^S.card := by
        rw [←ih]
        exact Finset.sum_congr rfl (fun i hi => by rw [hprefix' i hi])
      rw [he,pow_succ]
      ring

/-- Analytic reduction from the actual overlap moments and boost bound to
the shortfall expression evaluated by the rational checker. -/
theorem analytic_shortfall_bound (sync recover : Bool)
    {x y a b d boostLoss : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hy : y = a+b+d) (hxy : x+y ≤ 1)
    {E P : Set ℝ} (hE : MeasurableSet E) (hP : MeasurableSet P)
    (hEs : E ⊆ Set.Icc 0 1) (hPs : P ⊆ Set.Icc 0 1) (hdisj : Disjoint E P)
    (hMassE : volume.real E=x) (hMassP : volume.real P=y)
    (hboost : boostLoss ≤ boostPacked recover x y) :
    rawOldSmooth x y (exp (x+a)+exp (x+b)+exp (x+d))
      (firstMoment E) (secondMoment E) (firstMoment P) (secondMoment P) -
      (if sync then syncMomentDeduction x y x (firstMoment E) (secondMoment E) else 0) + boostLoss ≤
      packedShortfall sync recover x y := by
  have hb₀ := sum_pair_exp_at_least_base (x := x) ha hb hd
  have hj := sum_pair_exp_jensen x a b d
  have hupper := sum_pair_exp_upper (x := x) ha hb hd
  rw [←hy] at hj hupper
  have h := raw_to_weighted sync (e₂ := secondMoment E) (p₁ := firstMoment P) (p₂ := secondMoment P)
    (first_moment_nonneg E) hb₀ hj hupper
  have hpack := packed_weights_bound sync hx (by linarith) hxy hE hP hEs hPs hdisj hMassE hMassP
  have hscale := mul_le_mul_of_nonneg_left hpack (pow_nonneg r_pos.le 3)
  have he := packed_moments_eq sync x y
  dsimp only at hscale he
  unfold packedShortfall
  nlinarith only [h,hscale,he,hboost]

theorem boost_premium_rate {s : ℝ} (hs : s ≤ T) :
    boost/(r^3*c*exp (-s)) ≤ (7/25)*(1-earlyExp) := by
  have hc : 0 < c := by unfold c; linarith [r_coarse.2]
  have hr : 0 < r := r_pos
  have hE : earlyExp ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg hs)
  have hNon : 0 ≤ (7/25 : ℝ)*r^3*c*(1-earlyExp) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr earlyExp_coarse.2.le)
  apply (div_le_iff₀ (by positivity)).mpr
  unfold boost
  nlinarith only [mul_le_mul_of_nonneg_left hE hNon]

theorem boost_loss_bound (recover : Bool) {x a b d lostE lostP lostPremium : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hxy : x+a+b+d ≤ 1)
    (he : lostE ≤ (if recover then 6-3*r else 6)*boost*x)
    (hp : lostP ≤ 2*boost*(a+b+d))
    (hpr : lostPremium ≤ ((7/25)*(1-earlyExp)^2*r^4)*
      (exp (x+a)+exp (x+b)+exp (x+d)-3)) :
    lostE+lostP+lostPremium ≤ boostPacked recover x (a+b+d) := by
  have hcoeff : 0 ≤ (7/25)*(1-earlyExp)^2*r^4 := by positivity
  have h := mul_le_mul_of_nonneg_left (sum_pair_exp_upper_linear ha hb hd hxy) hcoeff
  unfold boostPacked
  nlinarith only [he,hp,hpr,h]

private theorem exp_recovery_lower : (65/100 : ℝ) < exp (-(41/100)) := by
  have h := Real.exp_bound (x := -(41/100)) (by norm_num) (n := 3) (by decide)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h.1]

/-- The synchronous credit has a strictly positive net bracket throughout
the early boost window in the smaller overlap rectangle. -/
theorem synchronous_positive_early {s x y : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ T) (hxy : x+y ≤ 41/100) :
    0 < 3*(2*r*exp (-s)-r^2*(exp (-s))^2)*exp (-(x+y))-1 := by
  let a := r*exp (-s)
  have hu : exp (-s) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs₀)
  have ha : a ≤ 1 := (mul_le_of_le_one_right r_pos.le hu).trans r_le_one
  have he : earlyExp ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg hs)
  have hlow : (3065/10000 : ℝ) ≤ a := by
    have h1 : (5/6 : ℝ) ≤ exp (-s) := earlyExp_coarse.1.le.trans he
    have h2 := mul_le_mul r_coarse.1.le h1 (by norm_num : (0:ℝ)≤5/6) r_pos.le
    dsimp only [a]
    exact (by norm_num : (3065/10000:ℝ) ≤ (0.3678:ℝ)*(5/6)).trans h2
  have hsyn : (2*(3065/10000)-(3065/10000)^2 : ℝ) ≤ 2*a-a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) (show (0:ℝ) ≤ 2-a-3065/10000 by linarith only [ha])]
  have hExp := exp_recovery_lower.le.trans (exp_le_exp.mpr (neg_le_neg hxy))
  have hprod := mul_le_mul hsyn hExp (by norm_num : (0:ℝ) ≤ 65/100)
    (show 0 ≤ 2*a-a^2 by linarith only [hsyn])
  dsimp only [a] at hprod
  nlinarith only [hprod]

set_option maxRecDepth 4000 in
/-- The analytic expression is the exact object certified by the rectangle
checker, including the correction and both cover flags. -/
theorem packed_shortfall_eq_checked (sync recover : Bool) (x y : ℝ) :
    packedShortfall sync recover x y = ThreeRecords.shortfall sync recover x y := by
  have hThird : x+y*(1/3 : ℝ) = x+y/3 := by ring
  cases sync <;> cases recover <;>
    norm_num [packedShortfall,oldPacked,smoothPacked,syncPacked,boostPacked,smoothK,slopeCorrection,
      derivativeGap,boost,c,ThreeRecords.shortfall,ThreeRecords.lossExpr,ThreeRecords.realConstant,
      Interval.Expr.eval, hThird, max_comm,mul_one_div] <;> ring

/-- Baseline budget obtained if none of the three nominal rebates is lost. -/
def nominalThreeBudget (price : ℝ) : ℝ := 3*(price-c)+c^3+3*(Z+dbar)+6*H

theorem nominal_three_at_U : nominalThreeBudget U = G-beta := by
  unfold nominalThreeBudget U G b c
  ring

theorem nominal_three_at_opening : nominalThreeBudget opening = G-beta+3*b₂ := by
  have he : nominalThreeBudget opening = nominalThreeBudget U+3*b₂ := by unfold nominalThreeBudget opening; ring
  rw [he,nominal_three_at_U]

theorem arbitrary_three_from_shortfall {loss budget error : ℝ}
    (hloss : loss ≤ 27/10000) (hbudget : nominalThreeBudget U-loss-error ≤ budget) :
    G-27/10000-beta-error ≤ budget := by
  rw [nominal_three_at_U] at hbudget
  linarith only [hloss,hbudget]

theorem full_three_from_shortfall {loss budget error : ℝ}
    (hloss : loss ≤ -beta) (hbudget : nominalThreeBudget opening-loss-error ≤ budget) :
    G+3*b₂-error ≤ budget := by
  rw [nominal_three_at_opening] at hbudget
  linarith only [hloss,hbudget]

/-- Use the half-open cells of the finite date grid to realize any date mask
as a measurable subset of the continuum. -/
def dateCell {k : ℕ} (i : Fin k) : Set ℝ :=
  Set.Ioc ((i.val:ℝ)/k) (((i.val:ℝ)+1)/k)

def dateSet {k : ℕ} (E : Finset (Fin k)) : Set ℝ := ⋃ i ∈ E, dateCell i

theorem dateCell_subset {k : ℕ} (i : Fin k) : dateCell i ⊆ Set.Icc 0 1 := by
  intro s hs
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hk.le).trans hs.1.le,hs.2.trans ((div_le_one hk).mpr hi)⟩

theorem dateSet_measurable {k : ℕ} (E : Finset (Fin k)) : MeasurableSet (dateSet E) :=
  Finset.measurableSet_biUnion E (fun _ _ => measurableSet_Ioc)

theorem dateSet_subset {k : ℕ} (E : Finset (Fin k)) : dateSet E ⊆ Set.Icc 0 1 := by
  intro s hs
  obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hs
  exact dateCell_subset i hi

theorem dateCell_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) : Disjoint (dateCell i) (dateCell j) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have first {a b : Fin k} (hab : a < b) : Disjoint (dateCell a) (dateCell b) := by
    apply Set.disjoint_left.mpr
    intro s hsa hsb
    have h : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt (show a.val<b.val from hab)
    exact (not_lt_of_ge (hsa.2.trans (div_le_div_of_nonneg_right h hk.le))) hsb.1
  rcases lt_or_gt_of_ne hij with h | h
  · exact first h
  · exact (first h).symm

theorem dateSets_disjoint {k : ℕ} {E P : Finset (Fin k)} (h : Disjoint E P) :
    Disjoint (dateSet E) (dateSet P) := by
  apply Set.disjoint_left.mpr
  intro s hE hP
  obtain ⟨i,hi,his⟩ := Set.mem_iUnion₂.mp hE
  obtain ⟨j,hj,hjs⟩ := Set.mem_iUnion₂.mp hP
  have he : i ≠ j := fun eq => (Finset.disjoint_left.mp h) hi (eq.symm ▸ hj)
  exact (Set.disjoint_left.mp (dateCell_disjoint he)) his hjs

theorem dateCell_mass {k : ℕ} (i : Fin k) : volume.real (dateCell i) = 1/(k:ℝ) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  unfold dateCell
  rw [volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hk.le)]
  ring

theorem dateSet_mass {k : ℕ} (E : Finset (Fin k)) : volume.real (dateSet E) = (E.card:ℝ)/k := by
  unfold dateSet
  rw [measureReal_biUnion_finset (fun i _ j _ hij => dateCell_disjoint hij)
      (fun _ _ => measurableSet_Ioc) (fun i _ =>
        ne_top_of_le_ne_top (isCompact_Icc.measure_ne_top (μ := volume)) (measure_mono (dateCell_subset i)))]
  simp [dateCell_mass,nsmul_eq_mul,div_eq_mul_inv]

private theorem neg_exp_increment {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    exp (-p*a)-exp (-p*b) ≤ p*(b-a) := by
  have h0 := Real.add_one_le_exp (-p*(b-a))
  have he : exp (-p*a)*exp (-p*(b-a)) = exp (-p*b) := by rw [←exp_add]; congr 1; ring
  have hsub := mul_le_mul_of_nonneg_left h0 (exp_pos (-p*a)).le
  rw [he] at hsub
  have hExp : exp (-p*a) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) ha)
  have hmul := mul_le_of_le_one_left (mul_nonneg hp (sub_nonneg.mpr hab)) hExp
  nlinarith only [hsub,hmul]

/-- Uniform interval-grid error for bounded masks of dates. This applies with
p=1 and p=2 to the two moments in the three-record analytic reduction. -/
theorem dateSet_exponential_error {k : ℕ} (hk : 0 < k) (E : Finset (Fin k)) {p : ℝ} (hp : 0 ≤ p) :
    |(∫ s in dateSet E, exp (-p*s))-(∑ i ∈ E, exp (-p*((i.val:ℝ)/k)))/k| ≤ p/k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let f (s : ℝ) := exp (-p*s)
  have hf : Continuous f := by unfold f; fun_prop
  have hCell (i : Fin k) :
      f ((i.val:ℝ)/k)/k-p/k^2 ≤ (∫ s in dateCell i, f s) ∧
        (∫ s in dateCell i, f s) ≤ f ((i.val:ℝ)/k)/k := by
    let a : ℝ := (i.val:ℝ)/k
    let b : ℝ := ((i.val:ℝ)+1)/k
    have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hk'.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hk'.le
    have hba : b-a = 1/k := by dsimp [b,a]; ring
    have hlow := neg_exp_increment hp ha hab
    rw [hba] at hlow
    have hLow : f a-p/k ≤ f b := by dsimp [f]; linarith only [hlow, show p*(1/(k:ℝ))=p/k by ring]
    have h₁ : (∫ _s in dateCell i, f a-p/k) ≤ ∫ s in dateCell i, f s :=
      setIntegral_mono_on (date_integrable continuous_const (dateCell_subset i))
        (date_integrable hf (dateCell_subset i)) measurableSet_Ioc (fun s hs =>
          hLow.trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 (neg_nonpos.mpr hp))))
    have h₂ : (∫ s in dateCell i, f s) ≤ ∫ _s in dateCell i, f a :=
      setIntegral_mono_on (date_integrable hf (dateCell_subset i))
        (date_integrable continuous_const (dateCell_subset i)) measurableSet_Ioc (fun s hs =>
          exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.1.le (neg_nonpos.mpr hp)))
    simp only [setIntegral_const,smul_eq_mul,dateCell_mass] at h₁ h₂
    refine ⟨?_,?_⟩
    · change f a/k-p/k^2 ≤ _
      calc
        _ = 1/(k:ℝ)*(f a-p/k) := by ring
        _ ≤ _ := h₁
    · simpa [a,div_eq_mul_inv,mul_comm] using h₂
  have he : (∫ s in dateSet E, f s) = ∑ i ∈ E, ∫ s in dateCell i, f s :=
    integral_biUnion_finset E (fun _ _ => measurableSet_Ioc) (fun i _ j _ h => dateCell_disjoint h)
      (fun i _ => date_integrable hf (dateCell_subset i))
  have hl := Finset.sum_le_sum (s := E) (fun i _ => (hCell i).1)
  have hu := Finset.sum_le_sum (s := E) (fun i _ => (hCell i).2)
  have hcard : (E.card:ℝ) ≤ k := by exact_mod_cast (by simpa using Finset.card_le_univ E : E.card ≤ k)
  have herr : (E.card:ℝ)*(p/k^2) ≤ p/k := by
    calc
      _ ≤ (k:ℝ)*(p/k^2) := mul_le_mul_of_nonneg_right hcard (div_nonneg hp (sq_nonneg _))
      _ = _ := by field_simp [hk'.ne']
  rw [Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,←he] at hl
  rw [←Finset.sum_div,←he] at hu
  exact abs_le.mpr ⟨by linarith only [hl,herr],by linarith only [hu,div_nonneg hp hk'.le]⟩

/-- Integration with the prefix count is exact on the noncoincident date
cells. This is the continuum outside-E identity for a finite stage grid. -/
theorem outside_grid_identity {k : ℕ} (hk : 0 < k) (S : Finset ℕ) :
    (∑ i ∈ S, ∫ s in Set.Icc ((i:ℝ)/k) (((i:ℝ)+1)/k),
      exp (-s+((i:ℝ)-(precedingCount S i:ℝ))/k)) =
      1-exp (-(S.card:ℝ)/k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let w := exp (-(1:ℝ)/k)
  have he (i : ℕ) :
      (∫ s in Set.Icc ((i:ℝ)/k) (((i:ℝ)+1)/k), exp (-s+((i:ℝ)-(precedingCount S i:ℝ))/k)) =
        (1-w)*w^(precedingCount S i) := by
    let m := precedingCount S i
    let d : ℝ := ((i:ℝ)-(m:ℝ))/k
    have hi : (i:ℝ)/k ≤ (((i:ℝ)+1)/k) := div_le_div_of_nonneg_right (by linarith) hk'.le
    change (∫ s in Set.Icc ((i:ℝ)/k) (((i:ℝ)+1)/k), exp (-s+d)) = _
    simp_rw [exp_add]
    rw [integral_mul_const]
    change (firstMoment (Set.Icc ((i:ℝ)/k) (((i:ℝ)+1)/k))) * exp d = _
    rw [first_moment_interval hi,sub_mul,←exp_add,←exp_add]
    change exp (-((i:ℝ)/k)+d)-exp (-(((i:ℝ)+1)/k)+d) = (1-w)*w^m
    have hd₁ : -((i:ℝ)/k)+d = -(m:ℝ)/k := by dsimp [d]; ring
    have hd₂ : -(((i:ℝ)+1)/k)+d = -(m:ℝ)/k+(-(1:ℝ)/k) := by dsimp [d]; ring
    rw [hd₁,hd₂,exp_add]
    have hw : w^m = exp (-(m:ℝ)/k) := by
      unfold w
      rw [←exp_nat_mul]
      congr 1
      ring
    rw [hw]
    unfold w
    ring
  simp_rw [he]
  rw [outside_prefix_survival]
  unfold w
  rw [←exp_nat_mul]
  congr 2
  ring

end
end SubadditiveProphet.Budgets.ThreeAnalytic
