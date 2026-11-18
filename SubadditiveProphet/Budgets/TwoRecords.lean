import SubadditiveProphet.Budgets.Interval
import SubadditiveProphet.Integrals
import SubadditiveProphet.Interpolation

/-! Integrated selector gains for the two-record cover budget. -/
namespace SubadditiveProphet.Budgets.TwoRecords
open Interval Real intervalIntegral
noncomputable section

private def boostCoefficient : ℝ := (7/25)*earlyExp*(1-earlyExp)

/-- The dimensionless rebate on the early window, including the boost. -/
def earlyY (s : ℝ) : ℝ := (1-exp (-s))/2 + boostCoefficient / exp (-s)

/-- Target row length for the two-date selector. -/
def rowLength (s : ℝ) : ℝ :=
  let y := earlyY s
  y/2+y^2/(8*c)+y^3/(16*c^2)+5*y^4/(128*c^3)

def earlyArea : ℝ := ∫ s in (0:ℝ)..T, rowLength s

def earlyGain : ℝ := r^2 * ∫ s in (0:ℝ)..T, rowLength s * (2*(1+c)*r*exp (-s)-1)

/-- Sum of the row-deletion, kernel and local-rebate error coefficients. -/
def erasureCoefficient : ℝ :=
  2*r^2*(2*(1+c)*r-1)*rowLength T +
    r^2*exp (1/50)*earlyArea +
    2*r^3*(1-earlyExp)*exp (1/50)*(earlyY T + c*rowLength T)

private abbrev Terms (α : Type) := List (ℤ × α)

private def scale {α : Type} (mul : α → α → α) (a : α) (ps : Terms α) : Terms α :=
  ps.map fun x => (x.1, mul a x.2)

private def monomialMul {α : Type} (mul : α → α → α) (x y : ℤ × α) : ℤ × α :=
  (x.1+y.1, mul x.2 y.2)

private def convolution {α : Type} (mul : α → α → α) (ps qs : Terms α) : Terms α :=
  ps.flatMap fun x => qs.map (monomialMul mul x)

private def selectorTerms {α : Type} (pt : ℚ → α) (mul div : α → α → α) (c b : α) : Terms α :=
  let y := [(0,pt (1/2)),(1,pt (-1/2)),(-1,b)]
  let y₂ := convolution mul y y
  let y₃ := convolution mul y₂ y
  let y₄ := convolution mul y₃ y
  scale mul (pt (1/2)) y ++ scale mul (div (pt 1) (mul (pt 8) c)) y₂ ++
    scale mul (div (pt 1) (mul (pt 16) (mul c c))) y₃ ++
    scale mul (div (pt 5) (mul (pt 128) (mul (mul c c) c))) y₄

private def evalTerm (x : ℤ × ℝ) (s : ℝ) : ℝ := x.2 * exp (-(x.1:ℝ)*s)

private def evaluate (xs : Terms ℝ) (s : ℝ) : ℝ := (xs.map fun x => evalTerm x s).sum

@[simp] private theorem evaluate_append (xs ys : Terms ℝ) (s : ℝ) :
    evaluate (xs++ys) s = evaluate xs s+evaluate ys s := by
  simp [evaluate]

private theorem evaluate_scale (a : ℝ) (xs : Terms ℝ) (s : ℝ) :
    evaluate (scale (·*·) a xs) s = a * evaluate xs s := by
  induction xs with
  | nil => simp [evaluate,scale]
  | cons x xs ih =>
      simp only [evaluate,scale,List.map_cons,List.sum_cons,evalTerm] at ih ⊢
      simp only [List.map_map] at ih ⊢
      rw [ih]
      ring

private theorem evalTerm_mul (x y : ℤ × ℝ) (s : ℝ) :
    evalTerm (monomialMul (·*·) x y) s = evalTerm x s*evalTerm y s := by
  simp only [evalTerm,monomialMul,Int.cast_add,neg_add,add_mul,Real.exp_add]
  ring

private theorem evaluate_monomialMul (x : ℤ × ℝ) (ys : Terms ℝ) (s : ℝ) :
    evaluate (ys.map (monomialMul (·*·) x)) s = evalTerm x s * evaluate ys s := by
  induction ys with
  | nil => simp [evaluate]
  | cons y ys ih =>
      simp only [evaluate,List.map_cons,List.sum_cons, evalTerm_mul] at ih ⊢
      rw [ih, mul_add]

private theorem evaluate_convolution (xs ys : Terms ℝ) (s : ℝ) :
    evaluate (convolution (·*·) xs ys) s = evaluate xs s*evaluate ys s := by
  induction xs with
  | nil => simp [convolution,evaluate]
  | cons x xs ih =>
      change evaluate ((ys.map (monomialMul (·*·) x))++convolution (·*·) xs ys) s = _
      rw [evaluate_append,evaluate_monomialMul,ih]
      simp [evaluate,add_mul]

private def realSelector : Terms ℝ := selectorTerms (fun x : ℚ => (x:ℝ)) (·*·) (·/·) c boostCoefficient

private def realKernel : Terms ℝ := [(1,2*(1+c)*r),(0,-1)]

private theorem evaluate_linear (s : ℝ) :
    evaluate [(0,(1:ℝ)/2),(1,-(1:ℝ)/2),(-1,boostCoefficient)] s = earlyY s := by
  simp [evaluate, evalTerm, earlyY]
  have h : exp s = (exp (-s))⁻¹ := by simp [Real.exp_neg]
  rw [h]
  ring

private theorem evaluate_selector (s : ℝ) : evaluate realSelector s = rowLength s := by
  unfold realSelector selectorTerms
  simp only [evaluate_append,evaluate_scale,evaluate_convolution]
  push_cast
  simp only [evaluate_linear]
  unfold rowLength
  ring

private theorem evaluate_kernel (s : ℝ) : evaluate realKernel s = 2*(1+c)*r*exp (-s)-1 := by
  simp [realKernel,evaluate,evalTerm,sub_eq_add_neg]

private def moment (n : ℤ) : ℝ :=
  if n=0 then T else (1-exp (-(n:ℝ)*T))/(n:ℝ)

private theorem integral_moment (n : ℤ) : (∫ s in (0:ℝ)..T, exp (-(n:ℝ)*s)) = moment n := by
  by_cases hn : n = 0
  · simp [hn,moment]
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [integral_comp_mul_left exp (neg_ne_zero.mpr hn')]
    simp [moment,hn,integral_exp,div_eq_inv_mul]
    ring

private theorem evaluate_continuous (xs : Terms ℝ) : Continuous (evaluate xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons x xs ih =>
      change Continuous (fun s => evalTerm x s+evaluate xs s)
      have h : Continuous (evalTerm x) := by unfold evalTerm; fun_prop
      exact h.add ih

private def integrateTerms (xs : Terms ℝ) : ℝ := (xs.map fun x => x.2*moment x.1).sum

private theorem integral_evaluate (xs : Terms ℝ) :
    (∫ s in (0:ℝ)..T, evaluate xs s) = integrateTerms xs := by
  induction xs with
  | nil => simp [evaluate,integrateTerms]
  | cons x xs ih =>
      have h : Continuous (evalTerm x) := by unfold evalTerm; fun_prop
      change (∫ s in (0:ℝ)..T, evalTerm x s+evaluate xs s) = x.2*moment x.1+integrateTerms xs
      rw [integral_add (h.intervalIntegrable 0 T) ((evaluate_continuous xs).intervalIntegrable 0 T), ih]
      simp only [evalTerm, integral_const_mul, integral_moment]

private theorem earlyArea_eq : earlyArea = integrateTerms realSelector := by
  unfold earlyArea
  simp_rw [← evaluate_selector]
  exact integral_evaluate realSelector

private theorem earlyGain_eq : earlyGain = r^2 * integrateTerms (convolution (·*·) realSelector realKernel) := by
  unfold earlyGain
  simp_rw [← evaluate_selector, ← evaluate_kernel, ← evaluate_convolution, integral_evaluate]

private def rBox : Box := ⟨0.36787944117144232159,0.36787944117144232160⟩
private def earlyBox : Box := ⟨0.833601340415735308741,0.833601340415735308742⟩
private def lateBox : Box := ⟨1.19961419387986831059,1.19961419387986831060⟩
private def xBox : Box := ⟨1.02020134002675581016,1.02020134002675581017⟩
private def cBox : Box := (Box.pt 1).sub rBox
private def boostBox : Box := ((Box.pt (7/25)).mul earlyBox).mul ((Box.pt 1).sub earlyBox)

private theorem r_in : rBox.Contains r := by
  have h := Box.contains_expPoint (-1) 24 (by decide) (by norm_num)
  have hb := h.weaken (J := rBox) (by decide +kernel) (by decide +kernel)
  norm_num [r] at hb ⊢
  exact hb

private theorem early_in : earlyBox.Contains earlyExp := by
  have h := Box.contains_expPoint (-91/500) 20 (by decide) (by norm_num)
  have hb := h.weaken (J := earlyBox) (by decide +kernel) (by decide +kernel)
  norm_num [earlyExp,T] at hb ⊢
  exact hb

private theorem late_in : lateBox.Contains (exp T) := by
  have h := Box.contains_expPoint (91/500) 20 (by decide) (by norm_num)
  have hb := h.weaken (J := lateBox) (by decide +kernel) (by decide +kernel)
  norm_num [T] at hb ⊢
  exact hb

private theorem x_in : xBox.Contains (exp (1/50)) := by
  have h := Box.contains_expPoint (1/50) 18 (by decide) (by norm_num)
  have hb := h.weaken (J := xBox) (by decide +kernel) (by decide +kernel)
  norm_num at hb ⊢
  exact hb

private theorem c_in : cBox.Contains c := by
  simpa [cBox,c] using (Box.contains_pt 1).sub r_in

private theorem boost_in : boostBox.Contains boostCoefficient := by
  simpa [boostBox,boostCoefficient] using
    ((Box.contains_pt (7/25)).mul early_in).mul ((Box.contains_pt 1).sub early_in)

private def survivalBox : ℤ → Box
  | .ofNat m => earlyBox.pow m
  | .negSucc m => lateBox.pow (m+1)

private theorem survival_in (n : ℤ) : (survivalBox n).Contains (exp (-(n:ℝ)*T)) := by
  cases n with
  | ofNat m =>
      change (earlyBox.pow m).Contains (exp (-(m:ℝ)*T))
      rw [show -(m:ℝ)*T = (m:ℝ)*(-T) by ring, Real.exp_nat_mul]
      exact early_in.pow m
  | negSucc m =>
      rw [show -(Int.negSucc m:ℝ)*T = ((m+1:ℕ):ℝ)*T by simp, Real.exp_nat_mul]
      exact late_in.pow (m+1)

private def momentBox (n : ℤ) : Box :=
  if n=0 then Box.pt (91/500) else ((Box.pt 1).sub (survivalBox n)).mul (Box.pt ((n:ℚ)⁻¹))

private theorem moment_in (n : ℤ) : (momentBox n).Contains (moment n) := by
  by_cases hn : n = 0
  · simp only [momentBox,moment,hn,if_true]
    simpa [T] using Box.contains_pt (91/500)
  · simp only [momentBox,moment,hn,if_false]
    have h := ((Box.contains_pt 1).sub (survival_in n)).mul (Box.contains_pt ((n:ℚ)⁻¹))
    simpa only [Rat.cast_inv,Rat.cast_intCast,Rat.cast_one,div_eq_mul_inv] using h

private abbrev Related (boxes : Terms Box) (terms : Terms ℝ) : Prop :=
  List.Forall₂ (fun (bx : ℤ × Box) (rt : ℤ × ℝ) => bx.1 = rt.1 ∧ bx.2.Contains rt.2) boxes terms

private theorem related_append {bs bt : Terms Box} {xs xt : Terms ℝ}
    (hs : Related bs xs) (ht : Related bt xt) : Related (bs++bt) (xs++xt) := by
  induction hs with
  | nil => exact ht
  | cons hxy _ ih => exact .cons hxy ih

private theorem related_scale {I : Box} {a : ℝ} {bs : Terms Box} {xs : Terms ℝ}
    (ha : I.Contains a) (hx : Related bs xs) : Related (scale Box.mul I bs) (scale (·*·) a xs) := by
  induction hx with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons ⟨hxy.1,ha.mul hxy.2⟩ ih

private theorem related_monomialMul {b : ℤ × Box} {x : ℤ × ℝ} {bs : Terms Box} {xs : Terms ℝ}
    (he : b.1 = x.1) (ha : b.2.Contains x.2) (hx : Related bs xs) :
    Related (bs.map (monomialMul Box.mul b)) (xs.map (monomialMul (·*·) x)) := by
  induction hx with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons ⟨congrArg₂ (·+·) he hxy.1,ha.mul hxy.2⟩ ih

private theorem related_convolution {bs bt : Terms Box} {xs xt : Terms ℝ}
    (hs : Related bs xs) (ht : Related bt xt) :
    Related (convolution Box.mul bs bt) (convolution (·*·) xs xt) := by
  induction hs with
  | nil => exact .nil
  | cons hxy _ ih => exact related_append (related_monomialMul hxy.1 hxy.2 ht) ih

private def boxSelector : Terms Box := selectorTerms Box.pt Box.mul Box.div cBox boostBox

private theorem related_selector : Related boxSelector realSelector := by
  have hy : Related [(0,Box.pt (1/2)),(1,Box.pt (-1/2)),(-1,boostBox)]
      [(0,((1/2:ℚ):ℝ)),(1,((-1/2:ℚ):ℝ)),(-1,boostCoefficient)] :=
    .cons ⟨rfl,Box.contains_pt _⟩ (.cons ⟨rfl,Box.contains_pt _⟩ (.cons ⟨rfl,boost_in⟩ .nil))
  have hy₂ := related_convolution hy hy
  have hy₃ := related_convolution hy₂ hy
  have hy₄ := related_convolution hy₃ hy
  have h₂ := (Box.contains_pt 1).div ((Box.contains_pt 8).mul c_in) (by decide +kernel)
  have h₃ := (Box.contains_pt 1).div ((Box.contains_pt 16).mul (c_in.mul c_in)) (by decide +kernel)
  have h₄ := (Box.contains_pt 5).div ((Box.contains_pt 128).mul ((c_in.mul c_in).mul c_in)) (by decide +kernel)
  exact related_append
    (related_append (related_append (related_scale (Box.contains_pt (1/2)) hy) (related_scale h₂ hy₂))
      (related_scale h₃ hy₃)) (related_scale h₄ hy₄)

private def boxKernel : Terms Box := [(1,((Box.pt 2).mul ((Box.pt 1).add cBox)).mul rBox),(0,Box.pt (-1))]

private theorem related_kernel : Related boxKernel realKernel := by
  have h := ((Box.contains_pt 2).mul ((Box.contains_pt 1).add c_in)).mul r_in
  exact .cons ⟨rfl,by norm_num at h; exact h⟩
    (.cons ⟨rfl,by simpa only [Rat.cast_neg,Rat.cast_one] using Box.contains_pt (-1)⟩ .nil)

private def integrateBoxes : Terms Box → Box
  | [] => Box.pt 0
  | x::xs => (x.2.mul (momentBox x.1)).add (integrateBoxes xs)

private theorem integrate_in {bs : Terms Box} {xs : Terms ℝ} (h : Related bs xs) :
    (integrateBoxes bs).Contains (integrateTerms xs) := by
  induction h with
  | nil => simpa [integrateBoxes,integrateTerms] using Box.contains_pt 0
  | cons hxy _ ih =>
      change (Box.add (Box.mul _ (momentBox _)) _).Contains (_ * moment _ + _)
      exact (hxy.2.mul (hxy.1.symm ▸ moment_in _)).add ih

private def areaBox : Box := integrateBoxes boxSelector
private def gainBox : Box := (rBox.pow 2).mul (integrateBoxes (convolution Box.mul boxSelector boxKernel))

private theorem area_in : areaBox.Contains earlyArea := by
  rw [earlyArea_eq]
  exact integrate_in related_selector

private theorem gain_in : gainBox.Contains earlyGain := by
  rw [earlyGain_eq]
  exact (r_in.pow 2).mul (integrate_in (related_convolution related_selector related_kernel))

private def yEndBox : Box := (((Box.pt 1).sub earlyBox).div (Box.pt 2)).add (boostBox.div earlyBox)

private theorem yEnd_in : yEndBox.Contains (earlyY T) := by
  have h := (((Box.contains_pt 1).sub early_in).div (Box.contains_pt 2) (by decide)).add
    (boost_in.div early_in (by decide +kernel))
  simpa [earlyY,earlyExp,yEndBox] using h

private def rowEndBox : Box :=
  let y := yEndBox
  (y.div (Box.pt 2)).add ((y.pow 2).div ((Box.pt 8).mul cBox)) |>.add
    ((y.pow 3).div ((Box.pt 16).mul (cBox.pow 2))) |>.add
    (((Box.pt 5).mul (y.pow 4)).div ((Box.pt 128).mul (cBox.pow 3)))

private theorem rowEnd_in : rowEndBox.Contains (rowLength T) := by
  have hy := yEnd_in
  have h := (hy.div (Box.contains_pt 2) (by decide)).add
    ((hy.pow 2).div ((Box.contains_pt 8).mul c_in) (by decide +kernel)) |>.add
    ((hy.pow 3).div ((Box.contains_pt 16).mul (c_in.pow 2)) (by decide +kernel)) |>.add
    (((Box.contains_pt 5).mul (hy.pow 4)).div ((Box.contains_pt 128).mul (c_in.pow 3)) (by decide +kernel))
  simpa [rowLength,rowEndBox] using h

private def zeroKernelBox : Box := ((((Box.pt 2).mul ((Box.pt 1).add cBox)).mul rBox).sub (Box.pt 1))

private theorem zeroKernel_in : zeroKernelBox.Contains (2*(1+c)*r-1) := by
  simpa [zeroKernelBox] using
    (((Box.contains_pt 2).mul ((Box.contains_pt 1).add c_in)).mul r_in).sub (Box.contains_pt 1)

private def erasureBox : Box :=
  ((((Box.pt 2).mul (rBox.pow 2)).mul zeroKernelBox).mul rowEndBox).add
    (((rBox.pow 2).mul xBox).mul areaBox) |>.add
    (((((Box.pt 2).mul (rBox.pow 3)).mul ((Box.pt 1).sub earlyBox)).mul xBox).mul
      (yEndBox.add (cBox.mul rowEndBox)))

private theorem erasure_in : erasureBox.Contains erasureCoefficient := by
  have h := ((((Box.contains_pt 2).mul (r_in.pow 2)).mul zeroKernel_in).mul rowEnd_in).add
    (((r_in.pow 2).mul x_in).mul area_in) |>.add
    (((((Box.contains_pt 2).mul (r_in.pow 3)).mul ((Box.contains_pt 1).sub early_in)).mul x_in).mul
      (yEnd_in.add (c_in.mul rowEnd_in)))
  simpa [erasureCoefficient,erasureBox] using h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem early_selector_capacity : rowLength T^2 < earlyArea := by
  have hgap := area_in.sub (rowEnd_in.pow 2)
  have hcheck : 0 < (areaBox.sub (rowEndBox.pow 2)).lo := by decide +kernel
  exact sub_pos.mp (hgap.pos hcheck)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem early_gain_lower : (8710506/10^11 : ℝ) < earlyGain := by
  have hcheck : (8710506/10^11 : ℚ) < gainBox.lo := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).2 hcheck
  push_cast at h
  exact h.trans_le gain_in.1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem erasure_coefficient_upper : erasureCoefficient < 8/1000 := by
  have hcheck : erasureBox.hi < (8/1000 : ℚ) := by decide +kernel
  have h := (Rat.cast_lt (K := ℝ)).2 hcheck
  push_cast at h
  exact erasure_in.2.trans_lt h

theorem early_new_mass_cap : exp (1/50)*(1+rowLength T) < 1+c := by
  have h := ((Box.contains_pt 1).add c_in).sub (x_in.mul ((Box.contains_pt 1).add rowEnd_in))
  have hcheck : 0 < (((Box.pt 1).add cBox).sub (xBox.mul ((Box.pt 1).add rowEndBox))).lo := by decide +kernel
  exact sub_pos.mp (by simpa using h.pos hcheck)

theorem early_kernel_at_end_pos : 0 < 2*(1+c)*r*earlyExp-1 := by
  have h := ((((Box.contains_pt 2).mul ((Box.contains_pt 1).add c_in)).mul r_in).mul early_in).sub
    (Box.contains_pt 1)
  have hcheck : 0 < (((((Box.pt 2).mul ((Box.pt 1).add cBox)).mul rBox).mul earlyBox).sub (Box.pt 1)).lo :=
    by decide +kernel
  simpa using h.pos hcheck

private theorem boostCoefficient_nonneg : 0 ≤ boostCoefficient := by
  have h₁ : 0 ≤ earlyExp := by linarith [earlyExp_coarse.1]
  have h₂ : 0 ≤ 1-earlyExp := sub_nonneg.mpr earlyExp_coarse.2.le
  exact mul_nonneg (mul_nonneg (by norm_num) h₁) h₂

theorem earlyY_monotone : Monotone earlyY := by
  intro s t hst
  have h := exp_le_exp.mpr (neg_le_neg hst)
  unfold earlyY
  exact add_le_add (by linarith) (div_le_div_of_nonneg_left boostCoefficient_nonneg (exp_pos _) h)

theorem earlyY_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ earlyY s := by
  have h : exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold earlyY
  exact add_nonneg (by linarith) (div_nonneg boostCoefficient_nonneg (exp_pos _).le)

theorem rowLength_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rowLength s := by
  have hc : 0 < c := by unfold c; linarith [r_coarse.2]
  have hy := earlyY_nonneg hs
  unfold rowLength
  positivity

theorem rowLength_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : rowLength s ≤ rowLength t := by
  have hc : 0 < c := by unfold c; linarith [r_coarse.2]
  have hy := earlyY_nonneg hs
  have h := earlyY_monotone hst
  unfold rowLength
  dsimp only
  gcongr

theorem early_mass_cap {s x w : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hx : x ≤ 1/50)
    (hw₀ : 0 ≤ w) (hw : w ≤ rowLength s) : exp x * (1+w) < 1+c := by
  refine lt_of_le_of_lt ?_ early_new_mass_cap
  exact mul_le_mul (exp_le_exp.mpr hx) (add_le_add_right (hw.trans (rowLength_mono hs hsT)) 1)
    (by linarith) (exp_pos _).le

theorem early_kernel_pos {s : ℝ} (hs : s ≤ T) : 0 < 2*(1+c)*r*exp (-s)-1 := by
  have hc : 0 < c := by unfold c; linarith [r_coarse.2]
  have hr : 0 < r := by linarith [r_coarse.1]
  have h : earlyExp ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg hs)
  exact lt_of_lt_of_le early_kernel_at_end_pos (sub_le_sub_right
    (mul_le_mul_of_nonneg_left h (by positivity)) 1)

/-- Rebate that is lost at one coincident date. -/
def lostAt (s : ℝ) : ℝ :=
  let u := exp (-s)
  r^3*u*(2-r*u) + r^3*c/2*u*(1-u) + if s ≤ T then boost else 0

def tailAt (s : ℝ) : ℝ := r^3*c*(exp (-s)-r)

theorem tail_eq_integral (s : ℝ) : (∫ t in s..1, r^3*c*exp (-t)) = tailAt s := by
  rw [integral_const_mul]
  have h : (∫ t in s..1, exp (-t)) = exp (-s)-r := by
    calc
      _ = ∫ t in s..1, exp ((-1)*t) := intervalIntegral.integral_congr (fun t _ => by simp)
      _ = _ := by
        rw [integral_comp_mul_left exp (by norm_num : (-1:ℝ) ≠ 0)]
        simp [integral_exp, r, sub_eq_add_neg, add_comm]
  rw [h]
  rfl

theorem lostAt_le_tail {s : ℝ} (hs : 0 ≤ s) :
    lostAt s ≤ r^2/2 + tailAt s - 4/1000 := by
  have h := twoRecord_date_slack (u := exp (-s)) (exp_le_one_iff.mpr (by linarith))
  have hb : 0 ≤ boost := by
    have hr : 0 ≤ r := by linarith [r_coarse.1]
    have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
    have he : 0 ≤ earlyExp := by linarith [earlyExp_coarse.1]
    unfold boost
    exact mul_nonneg (by positivity) (sub_nonneg.mpr earlyExp_coarse.2.le)
  unfold lostAt tailAt
  split_ifs <;> linarith only [h,hb]

private theorem old_rebate_between {a cc Y v : ℝ} (ha : 0 < a) (hc : 0 < cc)
    (hv : a ≤ v) (hcap : v ≤ (1+cc)*a) :
    SliceProduct.rebateAt a cc (a^2*cc*Y) 0 v = a^2*(2-a) + a^2*cc*Y + a*(1+Y)*(v-a) := by
  have hgap : (1+cc)*a-a ≠ 0 := by nlinarith only [mul_pos hc ha]
  rcases eq_or_lt_of_le hv with rfl | hlt
  · simp [SliceProduct.rebateAt,SliceProduct.small,ha.ne']
  · simp only [SliceProduct.rebateAt,SliceProduct.small,SliceProduct.middle,SliceProduct.large,
      add_zero,mul_one,mul_zero, if_neg hlt.not_ge, if_pos hcap]
    field_simp [hgap,ha.ne',hc.ne']
    ring

/-- Pointwise gain from permitting one rival hit. The losses in the extension
past the intermediate vertex are paid at the second-slope bound. -/
theorem local_added_rebate_gain {a cc Y p v w : ℝ} (ha : 0 < a) (hc : 0 < cc)
    (hpY : p ≤ Y) (hpc : p < cc) (hv : a ≤ v)
    (hw₀ : 0 ≤ w) (hw : w ≤ p) (hcap : v*(1+w) ≤ (1+cc)*a) :
    (1+cc)*a*v*w - a*(Y+cc*p)*(v-a) ≤
      SliceProduct.rebateAt a cc (a^2*cc*Y) p (v*(1+w)) -
        SliceProduct.rebateAt a cc (a^2*cc*Y) 0 v := by
  let A := (1+cc)*a
  let B := a*(1+p)
  let m := v*(1+w)
  let base := a^2*(2-a) + a^2*cc*Y
  let mid := base + A*(a*p)
  let large := a^2*(2-a) + a^2*cc + 2*(a^2*cc*Y)
  have hwv : v ≤ m := by dsimp [m]; nlinarith only [mul_nonneg (ha.le.trans hv) hw₀]
  have hm : a ≤ m := hv.trans hwv
  have hg : 0 < A-B := by
    dsimp [A,B]
    nlinarith only [mul_pos ha (sub_pos.mpr hpc)]
  have hdiff : a ≤ (large-mid)/(A-B) := by
    apply (le_div_iff₀ hg).mpr
    dsimp [A,B,base,mid,large]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg a) hc.le) (sub_nonneg.mpr hpY)]
  have hmid : mid = base + A*(B-a) := by
    dsimp [mid,B]
    ring
  have hnew : base + A*(m-a) - (A-a)*(v-a)*(1+w) ≤ SliceProduct.rebateAt a cc (a^2*cc*Y) p m := by
    have hA : 0 ≤ A-a := by dsimp [A]; nlinarith only [mul_nonneg ha.le hc.le]
    have hnonneg : 0 ≤ (A-a)*(v-a)*(1+w) := by positivity
    rcases eq_or_lt_of_le hm with he | hma
    · rw [← he]
      simpa [SliceProduct.rebateAt,SliceProduct.small,ha.ne',base] using sub_le_self base hnonneg
    · have hmeq : m ≤ A := hcap
      change _ ≤ if m ≤ a then m*base/a else if m ≤ B then base+A*(m-a)
        else if m ≤ A then mid+(large-mid)*(m-B)/(A-B)
        else min _ _
      rw [if_neg hma.not_ge]
      split_ifs with hmb
      · exact sub_le_self _ hnonneg
      · have hdiff' := mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr (le_of_not_ge hmb))
        have hmb' : m-B ≤ (v-a)*(1+w) := by
          dsimp [m,B]
          nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hw)]
        have hl := mul_le_mul_of_nonneg_left hmb' hA
        calc
          _ ≤ base + A*(B-a) + a*(m-B) := by nlinarith only [hl]
          _ = mid + a*(m-B) := by rw [hmid]
          _ ≤ _ := by
            rw [mul_div_right_comm (large-mid) (m-B) (A-B)]
            exact add_le_add le_rfl hdiff'
  rw [old_rebate_between ha hc hv (hwv.trans hcap)]
  have hp' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (mul_nonneg ha.le hc.le))
    (sub_nonneg.mpr hv)
  dsimp [m,A,base] at hnew ⊢
  nlinarith only [hnew,hp']

/-- Total ordinary-piece deduction before the asynchronous addition. The
overlap raises the double-hit probability and changes both credited rebates. -/
def ordinaryDeduction (x lost premium : ℝ) : ℝ :=
  c^2 + r^2*(exp x-1) + 2*(Z+H-lost+premium)

/-- The quadratic part of the double-hit excess pays for the triangular
exception to the prefix-premium integral. -/
theorem ordinary_overlap_slack {x lost premium tail : ℝ} (hx : 0 ≤ x)
    (hlost : lost ≤ (r^2/2)*x + tail - (4/1000)*x)
    (hpremium : tail - r^2*x^2/4 ≤ premium) :
    c^2 + 2*(Z+H) + (8/1000)*x ≤ ordinaryDeduction x lost premium := by
  have hexp := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) (sq_nonneg r)
  unfold ordinaryDeduction
  nlinarith only [hexp,hlost,hpremium]

/-- Compose the three individual erasure bounds in the manuscript. -/
theorem erasure_loss_upper {x rowLoss kernelLoss localLoss : ℝ}
    (hrow : rowLoss ≤ 2*r^2*(2*(1+c)*r-1)*rowLength T*x)
    (hkernel : kernelLoss ≤ r^2*exp (1/50)*earlyArea*x)
    (hlocal : localLoss ≤ 2*r^3*(1-earlyExp)*exp (1/50)*(earlyY T+c*rowLength T)*x) :
    rowLoss + kernelLoss + localLoss ≤ erasureCoefficient*x := by
  rw [erasureCoefficient, add_mul, add_mul]
  exact add_le_add (add_le_add hrow hkernel) hlocal

/-- The gain from asynchronous pairs pays for the two-record premium when
overlap is small. At larger overlap the ordinary deduction already pays it. -/
theorem two_record_budget {x lost premium tail deduction : ℝ} (hx : 0 ≤ x)
    (hlost : lost ≤ (r^2/2)*x + tail - (4/1000)*x)
    (hpremium : tail - r^2*x^2/4 ≤ premium)
    (hbase : ordinaryDeduction x lost premium ≤ deduction)
    (hasync : x ≤ 1/50 → ordinaryDeduction x lost premium + earlyGain - erasureCoefficient*x ≤ deduction) :
    G + 3*b₂ ≤ 2*(opening-c) + deduction := by
  have hslack := ordinary_overlap_slack hx hlost hpremium
  have heq : 2*(opening-c) + c^2 + 2*(Z+H) = G+2*b₂ := by
    unfold opening U G
    ring
  have hb₂ : b₂ < (8710506/10^11 : ℝ) := by norm_num [b₂]
  rcases le_or_gt x (1/50) with hsmall | hlarge
  · have herr := mul_le_mul_of_nonneg_right erasure_coefficient_upper.le hx
    linarith only [heq,hslack,hasync hsmall,early_gain_lower,hb₂,herr]
  · have hlarge' := mul_le_mul_of_nonneg_left hlarge.le (by norm_num : (0:ℝ) ≤ 8/1000)
    have hmargin : b₂ < (8/1000 : ℝ)*(1/50) := by norm_num [b₂]
    linarith only [heq,hslack,hbase,hlarge',hmargin]

private theorem preceding_count_bound {ι : Type} [LinearOrder ι] (E : Finset ι) :
    2 * (∑ i ∈ E, (E.filter fun j => j < i).card) ≤ E.card^2 := by
  classical
  let L := (E ×ˢ E).filter (fun p : ι × ι => p.2 < p.1)
  let R := (E ×ˢ E).filter (fun p : ι × ι => p.1 < p.2)
  have hswap : L.map (Equiv.prodComm ι ι).toEmbedding = R := by
    ext ⟨i,j⟩
    constructor
    · intro hij
      obtain ⟨⟨u,v⟩, huv, huv'⟩ := Finset.mem_map.mp hij
      change (v,u) = (i,j) at huv'
      cases huv'
      simpa [L,R, and_comm] using huv
    · intro hij
      exact Finset.mem_map.mpr ⟨(j,i),by simpa [L,R,and_comm] using hij,rfl⟩
  have hsame : L.card = R.card := by rw [← hswap, Finset.card_map]
  have hdisj : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro p hpL hpR
    exact lt_asymm (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hpR).2
  have hsub : L ∪ R ⊆ E ×ˢ E := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, ← hsame] at hle
  have hcount : L.card = ∑ i ∈ E, (E.filter fun j => j < i).card := by
    simp only [L, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rw [hcount] at hle
  simpa only [pow_two, two_mul] using hle

/-- Finite tail summation for the old two-record premium. A pair of coincident
dates can be in the removed triangle in at most one order. -/
theorem finite_prefix_premium_lower {ι : Type} [Fintype ι] [LinearOrder ι]
    (E : Finset ι) (d : ι → ℝ) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i ∈ E, d i ≤ D) :
    (∑ j ∈ E, ∑ i ∈ Finset.univ.filter (fun i => j < i), d i) - D*(E.card:ℝ)^2/2 ≤
      ∑ i ∈ Finset.univ \ E, d i * (((E.filter fun j => j < i).card : ℕ):ℝ) := by
  classical
  let l (i : ι) : ℝ := (E.filter fun j => j < i).card
  have htotal : (∑ j ∈ E, ∑ i ∈ Finset.univ.filter (fun i => j < i), d i) = ∑ i, d i*l i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [l, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  have hcount : 2*(∑ i∈E,l i) ≤ (E.card:ℝ)^2 := by
    unfold l
    exact_mod_cast preceding_count_bound E
  have hpart : (∑ i ∈ Finset.univ \ E, d i*l i) + (∑ i ∈ E, d i*l i) = ∑ i, d i*l i :=
    Finset.sum_sdiff (Finset.subset_univ E)
  have hremoved : (∑ i ∈ E, d i*l i) ≤ D*(∑ i∈E,l i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (by dsimp [l]; positivity)
  have htriangle := mul_le_mul_of_nonneg_left hcount hD
  nlinarith only [htotal,hpart,hremoved,htriangle]

end
end SubadditiveProphet.Budgets.TwoRecords
