import SubadditiveProphet.Budgets.Interval

/-! A fixed rational grid for fast outward-rounded interval arithmetic. -/
namespace SubadditiveProphet.Budgets.Interval

structure Grid where
  lo : ℤ
  hi : ℤ
deriving DecidableEq

namespace Grid

def unit : ℤ := 10^9

def value (n : ℤ) : ℚ := (n : ℚ) / unit

def toBox (I : Grid) : Box := ⟨value I.lo,value I.hi⟩

def Contains (I : Grid) (x : ℝ) : Prop := I.toBox.Contains x

def fromBox (I : Box) : Grid :=
  ⟨⌊I.lo*(unit:ℚ)⌋,⌈I.hi*(unit:ℚ)⌉⟩

def pt (x : ℚ) : Grid := fromBox (Box.pt x)

def add (I J : Grid) : Grid := ⟨I.lo+J.lo,I.hi+J.hi⟩

def neg (I : Grid) : Grid := ⟨-I.hi,-I.lo⟩

def sub (I J : Grid) : Grid := add I (neg J)

private def ceilDiv (x d : ℤ) : ℤ := -((-x)/d)

def mul (I J : Grid) : Grid :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))/unit,
    ceilDiv (max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))) unit⟩

def maximum (I J : Grid) : Grid := ⟨max I.lo J.lo,max I.hi J.hi⟩

def divInt (I : Grid) (d : ℤ) : Grid := ⟨I.lo / d, ceilDiv I.hi d⟩

def inv (I : Grid) : Grid := ⟨unit^2/I.hi,ceilDiv (unit^2) I.lo⟩

def div (I J : Grid) : Grid := mul I (inv J)

def pow (I : Grid) : ℕ → Grid
  | 0 => pt 1
  | n+1 => (pow I n).mul I

private theorem unit_pos : 0 < unit := by norm_num [unit]

private theorem unit_pos_rat : (0:ℚ) < unit := by exact_mod_cast unit_pos

private theorem value_mono : Monotone value := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) unit_pos_rat.le

private theorem value_add (n m : ℤ) : value (n+m) = value n+value m := by
  simp [value,add_div]

private theorem value_neg (n : ℤ) : value (-n) = -(value n) := by
  simp [value,neg_div]

private theorem value_ediv_le (x d : ℤ) (hd : 0 < d) :
    value (x/d) ≤ value x / (d:ℚ) := by
  have h := Int.ediv_mul_le x hd.ne'
  have hq : ((x/d:ℤ):ℚ)*(d:ℚ) ≤ (x:ℚ) := by exact_mod_cast h
  have hd₀ : (0:ℚ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hd₀).2
  simp only [value,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hq unit_pos_rat.le

private theorem le_value_ceilDiv (x d : ℤ) (hd : 0 < d) :
    value x/(d:ℚ) ≤ value (ceilDiv x d) := by
  have h := neg_le_neg (value_ediv_le (-x) d hd)
  simpa only [ceilDiv,value_neg,neg_div,neg_neg] using h

theorem Contains.fromBox {I : Box} {x : ℝ} (h : I.Contains x) : (fromBox I).Contains x := by
  apply h.weaken
  · exact (div_le_iff₀ unit_pos_rat).2 (Int.floor_le _)
  · exact (le_div_iff₀ unit_pos_rat).2 (Int.le_ceil _)

theorem contains_pt (x : ℚ) : (pt x).Contains (x : ℝ) :=
  Contains.fromBox (Box.contains_pt x)

theorem Contains.add {I J : Grid} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,toBox,Grid.add,Box.add,value_add] using Box.Contains.add hI hJ

theorem Contains.neg {I : Grid} {x : ℝ} (hI : I.Contains x) : I.neg.Contains (-x) := by
  simpa only [Contains,toBox,Grid.neg,Box.neg,value_neg] using Box.Contains.neg hI

theorem Contains.sub {I J : Grid} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Grid.sub,sub_eq_add_neg] using hI.add hJ.neg

private theorem value_product (n m : ℤ) :
    value (n*m)/(unit:ℚ) = value n*value m := by
  unfold value
  push_cast
  ring

theorem Contains.mul {I J : Grid} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  apply (Box.Contains.mul (I := I.toBox) (J := J.toBox) hI hJ).weaken
  · apply (value_ediv_le _ unit unit_pos).trans
    have hm : Monotone (fun n : ℤ => value n/(unit:ℚ)) := fun _ _ h =>
      div_le_div_of_nonneg_right (value_mono h) unit_pos_rat.le
    simp only [toBox,Box.mul,hm.map_min,value_product]
    rfl
  · apply _root_.le_trans _ (le_value_ceilDiv _ unit unit_pos)
    have hm : Monotone (fun n : ℤ => value n/(unit:ℚ)) := fun _ _ h =>
      div_le_div_of_nonneg_right (value_mono h) unit_pos_rat.le
    simp only [toBox,Box.mul,hm.map_max,value_product]
    rfl

theorem Contains.maximum {I J : Grid} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y) :
    (I.maximum J).Contains (max x y) := by
  simpa only [Contains,toBox,Grid.maximum,Box.maximum,value_mono.map_max] using Box.Contains.maximum hI hJ

theorem Contains.divInt {I : Grid} {v : ℝ} (hI : I.Contains v) (d : ℤ) (hd : 0 < d) :
    (I.divInt d).Contains (v/(d:ℝ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  exact ⟨(Rat.cast_le.2 (value_ediv_le I.lo d hd)).trans
      (by push_cast; exact div_le_div_of_nonneg_right hI.1 hd'.le),
    ((div_le_div_of_nonneg_right hI.2 hd'.le).trans
      (by exact_mod_cast le_value_ceilDiv I.hi d hd))⟩

private theorem value_reciprocal (n : ℤ) (hn : n ≠ 0) :
    value (unit^2)/(n:ℚ) = (value n)⁻¹ := by
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hu : (unit:ℚ) ≠ 0 := unit_pos_rat.ne'
  unfold value
  push_cast
  field_simp

theorem Contains.inv {I : Grid} {v : ℝ} (h : I.Contains v) (hp : 0 < I.lo) :
    I.inv.Contains v⁻¹ := by
  have h₁ : 0 < I.toBox.lo := div_pos (by exact_mod_cast hp) unit_pos_rat
  have hh : 0 < I.hi := by
    have hl := Rat.cast_le.1 (h.1.trans h.2)
    change value I.lo ≤ value I.hi at hl
    unfold value at hl
    have hp' : (0:ℚ) < I.lo := by exact_mod_cast hp
    have hh' : (0:ℚ) < I.hi := hp'.trans_le ((div_le_div_iff_of_pos_right unit_pos_rat).mp hl)
    exact_mod_cast hh'
  apply (Box.Contains.inv (I := I.toBox) h h₁).weaken
  · exact (value_ediv_le _ _ hh).trans_eq (value_reciprocal _ hh.ne')
  · exact (value_reciprocal _ hp.ne').symm.le.trans (le_value_ceilDiv _ _ hp)

theorem Contains.div {I J : Grid} {x y : ℝ} (hI : I.Contains x) (hJ : J.Contains y)
    (hp : 0 < J.lo) : (I.div J).Contains (x/y) := by
  simpa only [Grid.div,div_eq_mul_inv] using hI.mul (hJ.inv hp)

theorem Contains.pow {I : Grid} {x : ℝ} (hI : I.Contains x) (n : ℕ) :
    (I.pow n).Contains (x^n) := by
  induction n with
  | zero => simpa only [Grid.pow,pow_zero,Rat.cast_one] using contains_pt 1
  | succ n ih => simpa only [Grid.pow,pow_succ] using ih.mul hI

theorem Contains.pos {I : Grid} {x : ℝ} (hI : I.Contains x) (h : 0 < I.lo) : 0 < x :=
  (Box.Contains.pos (I := I.toBox) hI (div_pos (by exact_mod_cast h) unit_pos_rat))

private def taylorTerms (I : Grid) : ℕ → Grid × Grid
  | 0 => (pt 1,pt 0)
  | n+1 =>
    let prev := taylorTerms I n
    ((prev.1.mul I).divInt ((n+1:ℕ):ℤ),prev.2.add prev.1)

private theorem taylorTerms_sound {I : Grid} {x : ℝ} (h : I.Contains x) (n : ℕ) :
    (taylorTerms I n).1.Contains (x^n/(n.factorial:ℝ)) ∧
    (taylorTerms I n).2.Contains (∑ j ∈ Finset.range n, x^j/(j.factorial:ℝ)) := by
  induction n with
  | zero =>
    exact ⟨by simpa [taylorTerms] using contains_pt 1,by simpa [taylorTerms] using contains_pt 0⟩
  | succ n ih =>
    have hn : 0 < ((n+1:ℕ):ℤ) := by positivity
    have hterm := (ih.1.mul h).divInt _ hn
    have hs := ih.2.add ih.1
    refine ⟨?_,by simpa only [taylorTerms,Finset.sum_range_succ] using hs⟩
    convert hterm using 1
    · rfl
    · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Int.cast_natCast]
      rw [div_mul_eq_mul_div,div_div,mul_comm (n.factorial:ℝ)]

def expAt (z : ℤ) : Grid :=
  let I := (taylorTerms ⟨z,z⟩ 10).2
  ⟨I.lo-1000,I.hi+1000⟩

private theorem expAt_sound (z : ℤ) (hz : |z| ≤ unit) :
    (expAt z).Contains (Real.exp (value z : ℝ)) := by
  have hG : (⟨z,z⟩:Grid).Contains (value z : ℝ) := ⟨le_rfl,le_rfl⟩
  have h := (taylorTerms_sound hG 10).2
  have hv : |(value z : ℝ)| ≤ 1 := by
    have hs : |(z:ℚ)| ≤ (unit:ℚ) := by exact_mod_cast hz
    have ht : |value z| ≤ 1 := by
      rw [value,abs_div,abs_of_nonneg unit_pos_rat.le,div_le_one unit_pos_rat]
      exact hs
    exact_mod_cast ht
  have hErr := Real.exp_bound (x := (value z : ℝ)) (n := 10) hv (by norm_num)
  rw [abs_le] at hErr
  have hpow := pow_le_one₀ (abs_nonneg (value z : ℝ)) hv (n := 10)
  have hr : |(value z : ℝ)|^10*((↑(Nat.succ 10):ℝ)/(↑(Nat.factorial 10)*↑(10:ℕ))) ≤ 1/10^6 := by
    norm_num [Nat.factorial]
    linarith
  have hstep : (value 1000 : ℝ) = 1/10^6 := by norm_num [value,unit]
  change (value ((taylorTerms ⟨z,z⟩ 10).2.lo-1000) : ℝ) ≤ _ ∧
    _ ≤ (value ((taylorTerms ⟨z,z⟩ 10).2.hi+1000) : ℝ)
  rw [sub_eq_add_neg,value_add,value_add,value_neg,Rat.cast_add,Rat.cast_add,Rat.cast_neg,hstep]
  change ((value ((taylorTerms ⟨z,z⟩ 10).2.lo)):ℝ) ≤ _ ∧
    _ ≤ ((value ((taylorTerms ⟨z,z⟩ 10).2.hi)):ℝ) at h
  exact ⟨by linarith [h.1,hErr.1,hr], by linarith [h.2,hErr.2,hr]⟩

def exp (I : Grid) : Grid := ⟨(expAt I.lo).lo,(expAt I.hi).hi⟩

theorem Contains.exp {I : Grid} {x : ℝ} (h : I.Contains x) (hl : |I.lo| ≤ unit) (hh : |I.hi| ≤ unit) :
    I.exp.Contains (Real.exp x) := by
  change ((value ((expAt I.lo).lo) : ℚ) : ℝ) ≤ Real.exp x ∧
    Real.exp x ≤ ((value ((expAt I.hi).hi) : ℚ) : ℝ)
  have hlo : (value I.lo : ℝ) ≤ x := h.1
  have hhi : x ≤ (value I.hi : ℝ) := h.2
  exact ⟨(expAt_sound I.lo hl).1.trans (Real.exp_le_exp.2 hlo),
    (Real.exp_le_exp.2 hhi).trans (expAt_sound I.hi hh).2⟩

/-- Fifteen Taylor terms leave at most one lattice unit of error on [-1,1]. -/
def expAtTight (z : ℤ) : Grid :=
  let I := (taylorTerms ⟨z,z⟩ 15).2
  ⟨I.lo-1,I.hi+1⟩

private theorem expAtTight_sound (z : ℤ) (hz : |z| ≤ unit) :
    (expAtTight z).Contains (Real.exp (value z : ℝ)) := by
  have hG : (⟨z,z⟩:Grid).Contains (value z : ℝ) := ⟨le_rfl,le_rfl⟩
  have h := (taylorTerms_sound hG 15).2
  have hv : |(value z : ℝ)| ≤ 1 := by
    have hs : |(z:ℚ)| ≤ (unit:ℚ) := by exact_mod_cast hz
    have ht : |value z| ≤ 1 := by
      rw [value,abs_div,abs_of_nonneg unit_pos_rat.le,div_le_one unit_pos_rat]
      exact hs
    exact_mod_cast ht
  have herr := Real.exp_bound (x := (value z : ℝ)) (n := 15) hv (by norm_num)
  rw [abs_le] at herr
  have hpow := pow_le_one₀ (abs_nonneg (value z : ℝ)) hv (n := 15)
  have hr : |(value z : ℝ)|^15*((↑(Nat.succ 15):ℝ)/(↑(Nat.factorial 15)*↑(15:ℕ))) ≤ 1/10^9 := by
    norm_num [Nat.factorial]
    linarith
  have hstep : (value 1 : ℝ) = 1/10^9 := by norm_num [value,unit]
  change (value ((taylorTerms ⟨z,z⟩ 15).2.lo-1) : ℝ) ≤ _ ∧
    _ ≤ (value ((taylorTerms ⟨z,z⟩ 15).2.hi+1) : ℝ)
  rw [sub_eq_add_neg,value_add,value_add,value_neg,Rat.cast_add,Rat.cast_add,Rat.cast_neg,hstep]
  change ((value ((taylorTerms ⟨z,z⟩ 15).2.lo)):ℝ) ≤ _ ∧
    _ ≤ ((value ((taylorTerms ⟨z,z⟩ 15).2.hi)):ℝ) at h
  exact ⟨by linarith [h.1,herr.1,hr],by linarith [h.2,herr.2,hr]⟩

def expTight (I : Grid) : Grid := ⟨(expAtTight I.lo).lo,(expAtTight I.hi).hi⟩

theorem Contains.expTight {I : Grid} {x : ℝ} (h : I.Contains x)
    (hl : |I.lo| ≤ unit) (hh : |I.hi| ≤ unit) : I.expTight.Contains (Real.exp x) := by
  change (value (expAtTight I.lo).lo : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ (value (expAtTight I.hi).hi : ℝ)
  have hlo : (value I.lo : ℝ) ≤ x := h.1
  have hhi : x ≤ (value I.hi : ℝ) := h.2
  exact ⟨(expAtTight_sound I.lo hl).1.trans (Real.exp_le_exp.2 hlo),
    (Real.exp_le_exp.2 hhi).trans (expAtTight_sound I.hi hh).2⟩

end Grid
end SubadditiveProphet.Budgets.Interval
