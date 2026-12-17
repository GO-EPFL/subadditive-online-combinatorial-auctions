import SubadditiveProphet.Construction.ProphetBound
import SubadditiveProphet.Construction.SliceSchedule
import SubadditiveProphet.Refined.Market

namespace SubadditiveProphet.Refined
open Finset CommonPartition

def effectiveRebate {k q : ℕ} (i : Fin k) (col : Column k q) (B : Finset (Good k q)) : ℚ :=
  let mass := (B.card : ℚ) / (slice col i).card
  SubadditiveProphet.Schedule.lam i * min (Schedule.normalizedRebate i mass) mass

theorem effectiveRebate_empty {k q : ℕ} (i : Fin k) (col : Column k q)
    (hb : 0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1/2) :
    effectiveRebate i col ∅ = 0 := by
  have h1 : 0 ≤ (Schedule.breakpoint i)^2 * (1-Schedule.breakpoint i) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hb.2])
  have h2 : 0 ≤ Schedule.plateau i := by
    unfold Schedule.plateau
    exact mul_nonneg (sq_nonneg _) (by linarith only [hb.2])
  simp only [effectiveRebate,card_empty,Nat.cast_zero,zero_div,Schedule.normalizedRebate,mul_zero,
    add_zero,min_eq_left (le_min h1 h2),min_self]

theorem sliceValue_le_offered_rebate {k q : ℕ} (i : Fin k) (col : Column k q)
    {B T : Finset (Good k q)} (hB : offered i col B) (hT : T ⊆ slice col i) :
    (sliceValue i col).value T ≤ (T.card : ℚ) -
      ((slice col i).card : ℚ) * effectiveRebate i col B +
        SubadditiveProphet.Schedule.lam i * (B \ T).card := by
  classical
  let m : ℚ := (slice col i).card
  let v : ℚ := B.card / m
  let discount := SubadditiveProphet.Schedule.lam i
  let C := localMenu i col
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i, mem_slice.mpr rfl⟩)
  have hD := (SubadditiveProphet.Schedule.lam_mem i).1
  have hprice : max 0 (v - Schedule.normalizedRebate i v) =
      v - min (Schedule.normalizedRebate i v) v := by
    rcases le_total (Schedule.normalizedRebate i v) v with h | h
    · simp [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    · simp [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
  have hcoverB := C.value_le_piece (Sum.inr ⟨B,hB⟩) (S := T ∩ B) inter_subset_right
  change C.value (T ∩ B) ≤ max 0 (v - Schedule.normalizedRebate i v) at hcoverB
  rw [hprice] at hcoverB
  have hrest : C.value (T \ B) ≤ ((T \ B).card : ℚ)/m := by
    rw [div_eq_mul_inv, ← one_div]
    exact Construction.singleton_bound C.valuation _ _ (fun x _ => C.value_le_piece (Sum.inl x) Subset.rfl)
  have hcover := C.value_subadditive (T ∩ B) (T \ B)
  rw [show (T ∩ B) ∪ (T \ B) = T by ext x; simp; tauto] at hcover
  have hred : C.value T ≤ v - min (Schedule.normalizedRebate i v) v + (T \ B).card/m :=
    hcover.trans (add_le_add hcoverB hrest)
  have hBT : (B.card : ℚ) + (T \ B).card = T.card + (B \ T).card := by
    exact_mod_cast (show B.card + (T \ B).card = T.card + (B \ T).card by
      have h1 := card_sdiff_add_card_inter B T
      have h2 := card_sdiff_add_card_inter T B
      rw [inter_comm T B] at h2
      omega)
  have hmass : v + (T \ B).card/m = T.card/m + (B \ T).card/m := by
    dsimp [v]
    rw [← add_div, ← add_div, hBT]
  have hzero : (baseSliceValue i col).value (T ∩ slice col i) = (baseSliceValue i col).value T :=
    congrArg (baseSliceValue i col).value (inter_eq_left.mpr hT)
  have hv := (baseSliceValue i col).proportionalValue_le (slice col i) T
  rw [hzero] at hv
  apply hv.trans
  change m * (((1-discount)/m) * ((T ∩ slice col i).card : ℚ) + discount*C.value (T ∩ slice col i)) ≤ _
  rw [inter_eq_left.mpr hT]
  change _ ≤ (T.card:ℚ) - m*(discount*min (Schedule.normalizedRebate i v) v) +
    discount*(B \ T).card
  calc
    _ = m*((1-discount)*(T.card/m)+discount*C.value T) := by ring
    _ ≤ m*((1-discount)*(T.card/m)+
        discount*(v-min (Schedule.normalizedRebate i v) v+(T \ B).card/m)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hred hD) _) hm.le
    _ = m*(T.card/m-discount*min (Schedule.normalizedRebate i v) v+
        discount*((B \ T).card/m)) := by
      linear_combination (m*discount)*hmass
    _ = _ := by field_simp [hm.ne']

def Schedule.firstBasicRebate {k : ℕ} (i : Fin k) : ℚ :=
  let b := Schedule.breakpoint i
  SubadditiveProphet.Schedule.lam i * (b*(2-b)*SubadditiveProphet.Schedule.a i)

/-- The basic rebate is stable under a small error in the mass of a piece. -/
theorem firstBasicRebate_le_effective {k q : ℕ} (i : Fin k) (col : Column k q)
    (B : Finset (Good k q)) {err : ℚ} (hErr : 0 ≤ err)
    (hb : 0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1/2)
    (ha : SubadditiveProphet.Schedule.a i ≤ Schedule.breakpoint i)
    (hB : SubadditiveProphet.Schedule.a i - err ≤ (B.card:ℚ)/(slice col i).card) :
    Schedule.firstBasicRebate i - err ≤ effectiveRebate i col B := by
  let b := Schedule.breakpoint i
  let a := SubadditiveProphet.Schedule.a i
  let m : ℚ := (B.card:ℚ)/(slice col i).card
  let h := b*(2-b)
  have hh : 0 ≤ h ∧ h ≤ 1 := by
    refine ⟨mul_nonneg hb.1 (by linarith only [hb.2]),?_⟩
    dsimp [h]
    nlinarith only [sq_nonneg (1-b)]
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hA : h*a-err ≤ h*m := by
    have h₁ := mul_le_mul_of_nonneg_left hB hh.1
    have h₂ := mul_le_of_le_one_left hErr hh.2
    change h*(a-err) ≤ h*m at h₁
    nlinarith only [h₁,h₂]
  have hB' : h*a-err ≤ b^2*(1-b)+b*m := by
    have h₁ := mul_nonneg (mul_nonneg hb.1 (show 0 ≤ 1-b by linarith only [hb.2]))
      (sub_nonneg.mpr ha)
    have h₂ := mul_le_mul_of_nonneg_left hB hb.1
    have h₃ := mul_le_of_le_one_left hErr (show b ≤ 1 by linarith only [hb.2])
    change b*(a-err) ≤ b*m at h₂
    dsimp [h]
    nlinarith only [h₁,h₂,h₃]
  have hC : h*a-err ≤ b^2*(3-2*b) := by
    have h₁ := mul_le_mul_of_nonneg_left ha hh.1
    have h₂ := mul_nonneg (sq_nonneg b) (show 0 ≤ 1-b by linarith only [hb.2])
    dsimp [h] at h₁ ⊢
    nlinarith only [h₁,h₂,hErr]
  have hFloor : h*a-err ≤ min (Schedule.normalizedRebate i m) m :=
    le_min (le_min hA (le_min hB' hC)) (hA.trans (mul_le_of_le_one_left hm hh.2))
  have hl := SubadditiveProphet.Schedule.lam_mem i
  have hr := mul_le_mul_of_nonneg_left hFloor hl.1
  have he := mul_le_of_le_one_left hErr hl.2
  change SubadditiveProphet.Schedule.lam i * (h*a) - err ≤
    SubadditiveProphet.Schedule.lam i * min (Schedule.normalizedRebate i m) m
  nlinarith only [hr,he]

theorem Schedule.breakpoint_bounds {k : ℕ} (hk : 1 < k)
    (hr : SubadditiveProphet.Schedule.r k ≤ 3/8) (i : Fin k) :
    0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1/2 := by
  have hw := (SubadditiveProphet.Schedule.w_pos hk).le
  have ha0 : 0 ≤ SubadditiveProphet.Schedule.a i := mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)
  have ha := SubadditiveProphet.Schedule.a_le_r hk i
  unfold Schedule.breakpoint
  split_ifs <;> constructor <;> linarith only [ha0,ha,hr]

theorem Schedule.a_le_breakpoint {k : ℕ} (hk : 1 < k) (i : Fin k) :
    SubadditiveProphet.Schedule.a i ≤ Schedule.breakpoint i := by
  have hw := (SubadditiveProphet.Schedule.w_pos hk).le
  have ha : 0 ≤ SubadditiveProphet.Schedule.a i := mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)
  unfold Schedule.breakpoint
  split_ifs <;> linarith only [ha]


end SubadditiveProphet.Refined
