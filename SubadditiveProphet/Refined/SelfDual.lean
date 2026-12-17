import SubadditiveProphet.Market

namespace SubadditiveProphet.Valuation

open Finset

variable {α : Type} [DecidableEq α]

/-- The proportional reduction on the share of a bundle inside the target. -/
def proportionalValue (v : Valuation α) (T S : Finset α) : ℚ :=
  v.value T * (v.value (S ∩ T) / (v.value (S ∩ T) + v.value (T \ S)))

private theorem inter_union_sdiff (T S : Finset α) : (S ∩ T) ∪ (T \ S) = T := by
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

private theorem le_proportionalDenominator (v : Valuation α) (T S : Finset α) :
    v.value T ≤ v.value (S ∩ T) + v.value (T \ S) := by
  simpa only [inter_union_sdiff] using v.subadditive (S ∩ T) (T \ S)

private theorem proportionalValue_mono (v : Valuation α) (T : Finset α) :
    Monotone (v.proportionalValue T) := by
  intro S W hSW
  obtain hz | hH := (v.nonneg T).eq_or_lt
  · simp [proportionalValue, ← hz]
  have h := hH.trans_le (v.le_proportionalDenominator T S)
  have h' := hH.trans_le (v.le_proportionalDenominator T W)
  have hs : v.value (S ∩ T) ≤ v.value (W ∩ T) := v.monotone (inter_subset_inter hSW (Subset.rfl : T ⊆ T))
  have hw : v.value (T \ W) ≤ v.value (T \ S) := v.monotone (sdiff_subset_sdiff (Subset.rfl : T ⊆ T) hSW)
  unfold proportionalValue
  apply mul_le_mul_of_nonneg_left _ hH.le
  apply (div_le_div_iff₀ h h').2
  have hprod : v.value (S ∩ T) * v.value (T \ W) ≤
      v.value (W ∩ T) * v.value (T \ S) :=
    mul_le_mul hs hw (v.nonneg _) (v.nonneg _)
  nlinarith only [hprod]

private theorem proportionalValue_of_subset (v : Valuation α) {T S : Finset α} (hS : S ⊆ T) :
    v.proportionalValue T S = v.value T * (v.value S / (v.value S + v.value (T \ S))) := by
  simp [proportionalValue, inter_eq_left.mpr hS]

theorem proportionalValue_le (v : Valuation α) (T S : Finset α) :
    v.proportionalValue T S ≤ v.value (S ∩ T) := by
  obtain hz | hH := (v.nonneg T).eq_or_lt
  · simpa [proportionalValue, ← hz] using v.nonneg (S ∩ T)
  unfold proportionalValue
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (hH.trans_le (v.le_proportionalDenominator T S))).2
  exact (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (v.le_proportionalDenominator T S) (v.nonneg _))

theorem proportionalValue_target (v : Valuation α) (T : Finset α) :
    v.proportionalValue T T = v.value T := by
  by_cases h : v.value T = 0
  · simp [proportionalValue, h]
  · simp [proportionalValue, v.normalized, h]

theorem proportionalValue_compl (v : Valuation α) {T S : Finset α} (hS : S ⊆ T) :
    v.proportionalValue T S + v.proportionalValue T (T \ S) = v.value T := by
  rw [v.proportionalValue_of_subset hS, v.proportionalValue_of_subset sdiff_subset,
    Finset.sdiff_sdiff_eq_self hS, add_comm (v.value (T \ S)), ← mul_add, ← add_div]
  by_cases h : v.value T = 0
  · simp [h]
  · have hd : 0 < v.value S + v.value (T \ S) := by
      have hl := v.le_proportionalDenominator T S
      rw [inter_eq_left.mpr hS] at hl
      exact (lt_of_le_of_ne (v.nonneg T) (Ne.symm h)).trans_le hl
    rw [div_self hd.ne', mul_one]

private theorem proportionalValue_disjoint (v : Valuation α) {T A B : Finset α}
    (hA : A ⊆ T) (hB : B ⊆ T) (hAB : Disjoint A B) :
    v.proportionalValue T (A ∪ B) ≤ v.proportionalValue T A + v.proportionalValue T B := by
  let C := T \ (A ∪ B)
  have hC : C ⊆ T := sdiff_subset
  have hU : A ∪ B ⊆ T := union_subset hA hB
  obtain hz | hH := (v.nonneg T).eq_or_lt
  · simp [proportionalValue, ← hz]
  let total := v.value A + v.value B + v.value C
  have hTA : T \ A = B ∪ C := by
    ext x
    have ha := @hA x
    have hb := @hB x
    have hd : ¬ (x ∈ A ∧ x ∈ B) := fun ⟨h₁,h₂⟩ => (Finset.disjoint_left.mp hAB h₁ h₂).elim
    simp only [C, mem_sdiff, mem_union]
    tauto
  have hTB : T \ B = A ∪ C := by
    ext x
    have ha := @hA x
    have hb := @hB x
    have hd : ¬ (x ∈ A ∧ x ∈ B) := fun ⟨h₁,h₂⟩ => (Finset.disjoint_left.mp hAB h₁ h₂).elim
    simp only [C, mem_sdiff, mem_union]
    tauto
  have hTC : T \ C = A ∪ B := Finset.sdiff_sdiff_eq_self hU
  have hshares (S : Finset α) (hS : S ⊆ T) (hd : v.value S + v.value (T \ S) ≤ total) :
      v.value T * (v.value S / total) ≤ v.proportionalValue T S := by
    rw [v.proportionalValue_of_subset hS]
    have hl := v.le_proportionalDenominator T S
    rw [inter_eq_left.mpr hS] at hl
    apply mul_le_mul_of_nonneg_left _ hH.le
    exact div_le_div_of_nonneg_left (v.nonneg S) (hH.trans_le hl) hd
  have hla : v.value A + v.value (T \ A) ≤ total := by
    rw [hTA]
    dsimp [total]
    linarith only [v.subadditive B C]
  have hlb : v.value B + v.value (T \ B) ≤ total := by
    rw [hTB]
    dsimp [total]
    linarith only [v.subadditive A C]
  have hlc : v.value C + v.value (T \ C) ≤ total := by
    rw [hTC]
    dsimp [total]
    linarith only [v.subadditive A B]
  have ht : 0 < total := by
    have hl := v.le_proportionalDenominator T A
    rw [inter_eq_left.mpr hA] at hl
    exact hH.trans_le (hl.trans hla)
  have hs := add_le_add (add_le_add (hshares A hA hla) (hshares B hB hlb)) (hshares C hC hlc)
  rw [← mul_add, ← mul_add, ← add_div, ← add_div] at hs
  change v.value T * (total / total) ≤ _ at hs
  rw [div_self ht.ne', mul_one] at hs
  have hc := v.proportionalValue_compl hU
  change v.proportionalValue T (A ∪ B) + v.proportionalValue T C = v.value T at hc
  linarith only [hs, hc]

set_option maxHeartbeats 3000000 in
/-- Proportional reduction preserves monotonicity, subadditivity, and the value
of the target bundle. All reduced values are rational. -/
def proportional (v : Valuation α) (T : Finset α) : Valuation α where
  value := v.proportionalValue T
  normalized := by simp [proportionalValue, v.normalized]
  monotone := v.proportionalValue_mono T
  subadditive A B := by
    let X := A ∩ T
    let Y := (B ∩ T) \ A
    have hX : X ⊆ T := inter_subset_right
    have hY : Y ⊆ T := sdiff_subset.trans inter_subset_right
    have hXY : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x h₁ h₂
      exact (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).1
    have hU : X ∪ Y = (A ∪ B) ∩ T := by
      ext x
      simp only [X, Y, mem_union, mem_inter, mem_sdiff]
      tauto
    have restrict (S : Finset α) : v.proportionalValue T (S ∩ T) = v.proportionalValue T S := by
      have he : T \ (S ∩ T) = T \ S := by
        ext x
        simp only [mem_sdiff, mem_inter]
        tauto
      simp only [proportionalValue, he, inter_assoc, inter_self]
    rw [← restrict (A ∪ B), ← hU]
    apply (v.proportionalValue_disjoint hX hY hXY).trans
    rw [show X = A ∩ T from rfl, restrict A]
    exact add_le_add_right (v.proportionalValue_mono T (show Y ⊆ B from
      sdiff_subset.trans inter_subset_left)) _

theorem proportional_loss (v : Valuation α) (T S : Finset α) :
    v.value (S ∩ T) - (v.proportional T).value S =
      v.value (S ∩ T) / (v.value (S ∩ T) + v.value (T \ S)) *
        (v.value (S ∩ T) + v.value (T \ S) - v.value T) := by
  by_cases hz : v.value (S ∩ T) + v.value (T \ S) = 0
  · have h := v.nonneg (S ∩ T)
    have h' := v.nonneg (T \ S)
    have hx : v.value (S ∩ T) = 0 := by linarith only [h, h', hz]
    simp [proportional, proportionalValue, hx]
  · simp only [proportional, proportionalValue]
    field_simp

end SubadditiveProphet.Valuation
