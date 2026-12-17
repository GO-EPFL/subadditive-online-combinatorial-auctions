import SubadditiveProphet.Refined.ThreeDyadic
import Mathlib.Analysis.Complex.Exponential

namespace SubadditiveProphet.Refined.ThreeDyadic
open Finset
open scoped BigOperators

private theorem value_add (a b : ℤ) : value (a+b) = value a+value b := by
  unfold value
  push_cast
  ring

private theorem value_unit : value unit = 1 := by norm_num [value,unit]

private theorem value_ord {a b : ℤ} (h : a ≤ b) : value a ≤ value b := by
  unfold value
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit])

private theorem value_div_le (a d : ℤ) (hd : 0 < d) : value (a/d) ≤ value a/(d:ℚ) := by
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have he := Int.ediv_mul_le a hd.ne'
  have h : ((a/d:ℤ):ℚ)*d ≤ (a:ℚ) := by exact_mod_cast he
  apply (le_div_iff₀ hdQ).2
  unfold value
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by norm_num [unit])

private theorem le_value_ceilDiv (a d : ℤ) (hd : 0 < d) : value a/(d:ℚ) ≤ value ((a+d-1)/d) := by
  have hdQ : (0:ℚ) < d := by exact_mod_cast hd
  have h := Int.lt_ediv_add_one_mul_self (a+d-1) hd
  have hz : a ≤ ((a+d-1)/d)*d := by
    rw [add_mul] at h
    omega
  have h' : (a:ℚ) ≤ (((a+d-1)/d:ℤ):ℚ)*d := by exact_mod_cast hz
  apply (div_le_iff₀ hdQ).2
  unfold value
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h' (by norm_num [unit])

private theorem roundTerm_le (x t d : ℤ) (hd : 0 < d) :
    value (roundTerm x t d false) ≤ value t * value x / (d:ℚ) := by
  unfold roundTerm
  simp only [Bool.false_eq_true,if_false]
  exact (value_div_le _ _ hd).trans (div_le_div_of_nonneg_right (value_mul_le _ _) (by exact_mod_cast hd.le))

private theorem le_roundTerm (x t d : ℤ) (hd : 0 < d) :
    value t * value x / (d:ℚ) ≤ value (roundTerm x t d true) := by
  unfold roundTerm
  simp only [ite_true]
  exact (div_le_div_of_nonneg_right (mul_le_value_up _ _) (by exact_mod_cast hd.le)).trans
    (le_value_ceilDiv _ _ hd)

private noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x^n/n.factorial

private theorem expTerm_succ_mul (x : ℝ) (n : ℕ) :
    expTerm x n*x/(n+1:ℝ) = expTerm x (n+1) := by
  unfold expTerm
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  rw [div_mul_eq_mul_div, div_div, mul_comm (n.factorial:ℝ)]

private theorem taylorState_lower (x : ℤ) (hx : 0 ≤ value x) (n : ℕ) :
    ((value (taylorState x false n).1 : ℚ):ℝ) ≤ ∑ j ∈ range (n+1), expTerm (value x) j ∧
      ((value (taylorState x false n).2 : ℚ):ℝ) ≤ expTerm (value x) n := by
  induction n with
  | zero => simp [taylorState,value_unit,expTerm]
  | succ n ih =>
    let d : ℤ := (n+1:ℕ)
    have hd : 0 < d := by dsimp [d]; positivity
    have h := (Rat.cast_le (K := ℝ)).mpr (roundTerm_le x (taylorState x false n).2 d hd)
    have hx' : 0 ≤ ((value x:ℚ):ℝ) := by exact_mod_cast hx
    have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih.2 hx')
      (show 0 ≤ (n:ℝ)+1 by positivity)
    have hd' : (d:ℝ) = n+1 := by dsimp [d]; push_cast; rfl
    push_cast at h
    rw [hd'] at h
    have ht' := (h.trans ht).trans_eq (expTerm_succ_mul (value x) n)
    change ((value ((taylorState x false n).1 + roundTerm x (taylorState x false n).2 d false):ℚ):ℝ) ≤ _ ∧
      ((value (roundTerm x (taylorState x false n).2 d false):ℚ):ℝ) ≤ _
    rw [value_add,Rat.cast_add,sum_range_succ]
    exact ⟨add_le_add ih.1 ht',ht'⟩

private theorem taylorState_upper (x : ℤ) (hx : 0 ≤ value x) (n : ℕ) :
    (∑ j ∈ range (n+1), expTerm (value x) j) ≤ ((value (taylorState x true n).1 : ℚ):ℝ) ∧
      expTerm (value x) n ≤ ((value (taylorState x true n).2 : ℚ):ℝ) := by
  induction n with
  | zero => simp [taylorState,value_unit,expTerm]
  | succ n ih =>
    let d : ℤ := (n+1:ℕ)
    have hd : 0 < d := by dsimp [d]; positivity
    have h := (Rat.cast_le (K := ℝ)).mpr (le_roundTerm x (taylorState x true n).2 d hd)
    have hx' : 0 ≤ ((value x:ℚ):ℝ) := by exact_mod_cast hx
    have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih.2 hx')
      (show 0 ≤ (n:ℝ)+1 by positivity)
    have hd' : (d:ℝ) = n+1 := by dsimp [d]; push_cast; rfl
    push_cast at h
    rw [hd'] at h
    have ht' := (expTerm_succ_mul (value x) n).symm.le.trans (ht.trans h)
    change _ ≤ ((value ((taylorState x true n).1 + roundTerm x (taylorState x true n).2 d true):ℚ):ℝ) ∧
      _ ≤ ((value (roundTerm x (taylorState x true n).2 d true):ℚ):ℝ)
    rw [value_add,Rat.cast_add,sum_range_succ]
    exact ⟨add_le_add ih.1 ht',ht'⟩

private theorem exp_tail_bound {x : ℝ} (hx : 0 ≤ x) (h3 : x ≤ 3) :
    Real.exp x ≤ (∑ j ∈ range 25, expTerm x j)+2*expTerm x 25 := by
  have harg : ‖(x:ℂ)‖ / (Nat.succ 25:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg hx]
    norm_num
    linarith only [h3]
  have h := Complex.exp_bound' harg
  have hnorm : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_of_nonneg hx]
  rw [hnorm] at h
  have h' : |Real.exp x - ∑ j ∈ range 25, expTerm x j| ≤ expTerm x 25 * 2 := by
    rw [show expTerm x 25=x^25/(Nat.factorial 25:ℝ) from rfl]
    unfold expTerm
    exact_mod_cast h
  linarith only [(abs_le.mp h').2]

theorem expNonneg_sound (x : ℤ) (hx : 0 ≤ value x) (h3 : value x ≤ 3) :
    ((value (expNonneg x false):ℚ):ℝ) ≤ Real.exp (value x) ∧
      Real.exp (value x) ≤ ((value (expNonneg x true):ℚ):ℝ) := by
  have hx' : 0 ≤ ((value x:ℚ):ℝ) := by exact_mod_cast hx
  have h3' : ((value x:ℚ):ℝ) ≤ 3 := by exact_mod_cast h3
  have hlo := taylorState_lower x hx 24
  have hhi := taylorState_upper x hx 24
  have ht := hhi.2
  have hterm := (Rat.cast_le (K := ℝ)).mpr (le_roundTerm x (taylorState x true 24).2 25 (by decide))
  push_cast at hterm
  have hT := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hx') (by norm_num : (0:ℝ)≤25)
  have ht' : expTerm (value x) 25 ≤ ((value (roundTerm x (taylorState x true 24).2 25 true):ℚ):ℝ) := by
    have he := expTerm_succ_mul (value x) 24
    norm_num only [Nat.cast_ofNat] at he
    rw [← he]
    exact hT.trans hterm
  refine ⟨hlo.1.trans (Real.sum_le_exp_of_nonneg hx' 25), ?_⟩
  unfold expNonneg
  simp only [ite_true,value_add,show (value (2 * roundTerm x (taylorState x true 24).2 25 true) : ℚ) =
    2 * value (roundTerm x (taylorState x true 24).2 25 true) by unfold value; push_cast; ring,Rat.cast_add,
    Rat.cast_mul,Rat.cast_ofNat]
  exact (exp_tail_bound hx' h3').trans (add_le_add hhi.1 (mul_le_mul_of_nonneg_left ht' (by norm_num)))

private theorem lowerState_pos (x : ℤ) (hx : 0 ≤ x) (n : ℕ) :
    unit ≤ (taylorState x false n).1 ∧ 0 ≤ (taylorState x false n).2 := by
  induction n with
  | zero => exact ⟨le_rfl,by norm_num [taylorState,unit]⟩
  | succ n ih =>
    have h : 0 ≤ roundTerm x (taylorState x false n).2 (n+1:ℕ) false := by
      unfold roundTerm mul
      simp only [Bool.false_eq_true,if_false]
      exact Int.ediv_nonneg (Int.ediv_nonneg (Int.mul_nonneg ih.2 hx) (by norm_num [unit])) (by positivity)
    exact ⟨ih.1.trans (Int.le_add_of_nonneg_right h),h⟩

theorem exponential_sound (x : ℤ) (hx : |value x| ≤ 3) :
    ((value (exponential x false):ℚ):ℝ) ≤ Real.exp (value x) ∧
      Real.exp (value x) ≤ ((value (exponential x true):ℚ):ℝ) := by
  by_cases hneg : x < 0
  · have hv : value (-x) = -value x := by simp [value,neg_div]
    have hpos : 0 ≤ value (-x) := by
      simpa [value] using value_ord (show (0:ℤ) ≤ -x by omega)
    have h3 : value (-x) ≤ 3 := by
      rw [hv]
      simpa only [neg_neg] using neg_le_neg (abs_le.mp hx).1
    obtain ⟨h₁,h₂⟩ := expNonneg_sound (-x) hpos h3
    have hL : 0 < expNonneg (-x) false := by
      have h := (lowerState_pos (-x) (by omega) 24).1
      exact (show 0 < unit by norm_num [unit]).trans_le h
    have hU : 0 < expNonneg (-x) true := by
      have hp : (0:ℝ) < ((value (expNonneg (-x) true):ℚ):ℝ) := (Real.exp_pos _).trans_le h₂
      have hp' : (0:ℚ) < value (expNonneg (-x) true) := Rat.cast_pos.mp hp
      unfold value at hp'
      exact_mod_cast ((div_pos_iff_of_pos_right (show (0:ℚ) < unit by norm_num [unit])).mp hp')
    have hL' : 0 < ((value (expNonneg (-x) false):ℚ):ℝ) := by
      have hLQ : (0:ℚ) < value (expNonneg (-x) false) :=
        div_pos (by exact_mod_cast hL) (by norm_num [unit])
      exact Rat.cast_pos.mpr hLQ
    have hlo := (Rat.cast_le (K := ℝ)).mpr (value_divLo_le unit _ hU)
    have hhi := (Rat.cast_le (K := ℝ)).mpr (div_le_value_divHi unit _ hL)
    rw [value_unit, Rat.cast_div, Rat.cast_one, one_div] at hlo hhi
    rw [hv, Rat.cast_neg, Real.exp_neg] at h₁ h₂
    simp only [exponential, if_pos hneg, Bool.false_eq_true, ite_false, ite_true]
    have hp : 0 < (Real.exp (value x))⁻¹ := inv_pos.mpr (Real.exp_pos _)
    refine ⟨hlo.trans ?_, ?_⟩
    · simpa only [inv_inv] using inv_anti₀ hp h₂
    · exact (by simpa only [inv_inv] using inv_anti₀ hL' h₁ : _ ≤ _).trans hhi
  · have hp : 0 ≤ value x := by simpa [value] using value_ord (le_of_not_gt hneg)
    simpa only [exponential,if_neg hneg] using expNonneg_sound x hp ((abs_le.mp hx).2)

theorem phi_sound (x : ℤ) (hx : 0 < x) (h3 : value x ≤ 3) :
    ((value (phi x false):ℚ):ℝ) ≤ (Real.exp (value x)-1)/(value x:ℚ) ∧
      (Real.exp (value x)-1)/(value x:ℚ) ≤ ((value (phi x true):ℚ):ℝ) := by
  have hP : 0 ≤ value x := by simpa [value] using value_ord hx.le
  have hS := exponential_sound x (by simpa only [abs_of_nonneg hP] using h3)
  have hV (b : Bool) : value (exponential x b-unit)=value (exponential x b)-1 := by
    unfold value
    push_cast [sub_div]
    rw [div_self]
    norm_num [unit]
  have hp : (0:ℝ) ≤ ((value x:ℚ):ℝ) := Rat.cast_nonneg.mpr hP
  have hL := (Rat.cast_le (K := ℝ)).mpr (value_divLo_le (exponential x false-unit) x hx)
  have hU := (Rat.cast_le (K := ℝ)).mpr (div_le_value_divHi (exponential x true-unit) x hx)
  rw [Rat.cast_div,hV,Rat.cast_sub,Rat.cast_one] at hL hU
  simp only [phi,if_neg hx.ne',Bool.false_eq_true,ite_false,ite_true]
  exact ⟨hL.trans (div_le_div_of_nonneg_right (sub_le_sub_right hS.1 _) hp),
    (div_le_div_of_nonneg_right (sub_le_sub_right hS.2 _) hp).trans hU⟩


private theorem unit_pos : (0:ℤ) < unit := by norm_num [unit]

theorem up_mono_left_of_nonneg {a b z : ℤ} (hab : a ≤ b) (hz : 0 ≤ z) :
    up a z ≤ up b z := by
  unfold up mul
  exact neg_le_neg (Int.ediv_le_ediv unit_pos (mul_le_mul_of_nonneg_right (neg_le_neg hab) hz))

private theorem lowerState_mono {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (taylorState x false n).1 ≤ (taylorState y false n).1 ∧
      (taylorState x false n).2 ≤ (taylorState y false n).2 := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have hp : (taylorState x false n).2*x ≤ (taylorState y false n).2*y := by
      have hxTerm := (lowerState_pos x hx n).2
      have hyTerm := (lowerState_pos y (hx.trans hxy) n).2
      exact mul_le_mul ih.2 hxy hx hyTerm
    have hNext : roundTerm x (taylorState x false n).2 (n+1:ℕ) false ≤
        roundTerm y (taylorState y false n).2 (n+1:ℕ) false := by
      unfold roundTerm mul
      simp only [Bool.false_eq_true,if_false]
      exact Int.ediv_le_ediv (by positivity) (Int.ediv_le_ediv unit_pos hp)
    exact ⟨add_le_add ih.1 hNext,hNext⟩

theorem exponential_upper_monotone_nonpos {x y : ℤ} (hxy : x ≤ y) (hy : y ≤ 0) :
    exponential x true ≤ exponential y true := by
  have Dpos {z : ℤ} (hz : z≤0) : 0 < expNonneg (-z) false :=
    unit_pos.trans_le ((lowerState_pos (-z) (by omega) 24).1)
  have Dmono : expNonneg (-y) false ≤ expNonneg (-x) false :=
    (lowerState_mono (neg_nonneg.mpr hy) (neg_le_neg hxy) 24).1
  have hnum : -unit*unit ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr unit_pos.le) unit_pos.le
  have hDiv : divHi unit (expNonneg (-x) false) ≤ divHi unit (expNonneg (-y) false) := by
    unfold divHi divLo
    apply neg_le_neg
    apply (Int.le_ediv_iff_mul_le (Dpos (hxy.trans hy))).2
    have hfloor : -unit*unit / expNonneg (-y) false ≤ 0 := by
      simpa using Int.ediv_le_ediv (Dpos hy) hnum
    calc
      _ ≤ (-unit*unit / expNonneg (-y) false)*expNonneg (-y) false :=
        mul_le_mul_of_nonpos_left Dmono hfloor
      _ ≤ _ := Int.ediv_mul_le _ (Dpos hy).ne'
  rcases lt_or_eq_of_le hy with hy' | rfl
  · simp only [exponential,if_pos (hxy.trans_lt hy'),if_pos hy',ite_true]
    exact hDiv
  rcases lt_or_eq_of_le hxy with hx' | rfl
  · have h0 : divHi unit (expNonneg (-0) false) = exponential 0 true := by decide +kernel
    calc
      exponential x true = divHi unit (expNonneg (-x) false) := by
        simp only [exponential,if_pos hx',ite_true]
      _ ≤ divHi unit (expNonneg (-0) false) := hDiv
      _ = exponential 0 true := h0
  · rfl

private theorem upperState_pos (x : ℤ) (hx : 0 ≤ x) (n : ℕ) :
    unit ≤ (taylorState x true n).1 ∧ 0 ≤ (taylorState x true n).2 := by
  have upperRound_nonneg (z d : ℤ) (hz : 0 ≤ z) (hd : 0 < d) :
      0 ≤ roundTerm x z d true := by
    have hstep : 0 ≤ up z x := by
      simpa [up,mul] using up_mono_left_of_nonneg hz hx
    unfold roundTerm
    simp only [ite_true]
    exact Int.ediv_nonneg (by omega) hd.le
  induction n with
  | zero => exact ⟨le_rfl,unit_pos.le⟩
  | succ n ih =>
    have h := upperRound_nonneg _ (n+1:ℕ) ih.2 (by positivity)
    exact ⟨ih.1.trans (Int.le_add_of_nonneg_right h), h⟩

theorem exponential_lower_nonneg_nonpos {x : ℤ} (hx : x ≤ 0) :
    0 ≤ exponential x false := by
  rcases lt_or_eq_of_le hx with hx' | rfl
  · have h1 := (upperState_pos (-x) (by omega) 24).1
    have ht := (upperState_pos (-x) (by omega) 24).2
    have hu : 0 ≤ up (taylorState (-x) true 24).2 (-x) := by
      simpa [up,mul] using up_mono_left_of_nonneg ht (neg_nonneg.mpr hx)
    have hr : 0 ≤ roundTerm (-x) (taylorState (-x) true 24).2 25 true := by
      unfold roundTerm
      simp only [ite_true]
      exact Int.ediv_nonneg (by omega) (by norm_num)
    have hUp : 0 ≤ expNonneg (-x) true := by
      unfold expNonneg
      simp only [ite_true]
      exact add_nonneg (unit_pos.le.trans h1) (mul_nonneg (by norm_num) hr)
    simp only [exponential,if_pos hx',Bool.false_eq_true,if_false,divLo]
    exact Int.ediv_nonneg (mul_nonneg unit_pos.le unit_pos.le) hUp
  · decide +kernel

end SubadditiveProphet.Refined.ThreeDyadic
