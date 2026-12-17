import SubadditiveProphet.Refined.TwoBaseline

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset

/-- Fraction of earlier dates belonging to the coincidence set. -/
noncomputable def prefixFraction {k : ℕ} (E : Finset (Fin k)) (i : Fin k) : ℝ :=
  (((E.filter fun j => j < i).card : ℕ) : ℝ)/k

/-- The uniform sum of all later rates. -/
noncomputable def discreteTail {k : ℕ} (q : Fin k → ℝ) (j : Fin k) : ℝ :=
  (∑ i ∈ univ.filter (j < ·), q i)/k

theorem prefix_le_total {k : ℕ} (E : Finset (Fin k)) (i : Fin k) :
    prefixFraction E i ≤ (E.card:ℝ)/k := by
  unfold prefixFraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (Nat.cast_nonneg _)

/-- Finite Fubini identity for the cumulative coincidence fraction. -/
theorem sum_prefix_rate_eq_sum_tail {k : ℕ} (E : Finset (Fin k)) (q : Fin k → ℝ) :
    (∑ i, q i*prefixFraction E i) = ∑ j ∈ E, discreteTail q j := by
  unfold prefixFraction discreteTail
  have hcard (i : Fin k) :
      (((E.filter fun j => j < i).card : ℕ):ℝ) = ∑ j ∈ E, if j < i then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hcard, ← mul_div_assoc, mul_sum, sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_div, sum_filter, sum_div]
  apply sum_congr rfl
  intro i hi
  by_cases h : j < i <;> simp [h]

/-- The shared-date gain can be zero by declining both pieces. Moving the
ordinary rebate to the loss side leaves the maximum of the two lower
thresholds used in the checker. -/
theorem shared_gain_lower {q l x f X₀ A error : ℝ}
    (hq : 0 ≤ q) (hl : l ≤ x) (hError : 0 ≤ error)
    (hA : 2*X₀+2*q*l-f-error ≤ A) :
    2*q*l+max (-2*q*x) (2*X₀-f)-error ≤ max 0 A := by
  rw [add_max, ← max_sub_sub_right]
  refine max_le ?_ ?_
  · have h := mul_le_mul_of_nonneg_left hl hq
    exact (show 2*q*l + (-2*q*x) - error ≤ 0 by linarith only [h,hError]).trans (le_max_left _ _)
  · exact (show 2*q*l + (2*X₀-f) - error ≤ A by linarith only [hA]).trans (le_max_right _ _)

/-- Discrete version of the baseline loss expression. Each stage pays its
uniform error once, whether the stage is shared or distinct. -/
theorem discrete_rebate_bound {k : ℕ} (E : Finset (Fin k)) {q X X₀ P ordinary shared : Fin k → ℝ}
    {f error : ℝ} (hError : 0 ≤ error) (hq : ∀ i, 0 ≤ q i)
    (hDistinct : ∀ i, i ∉ E → 2*X i - P i + 2*q i*prefixFraction E i - error ≤ ordinary i)
    (hShared : ∀ i ∈ E, 2*X₀ i + 2*q i*prefixFraction E i - f - error ≤ shared i) :
    (∑ i, (2*X i - P i)) -
      (∑ i ∈ E, ((2*X i - P i) - 2*discreteTail q i -
        max (-2*(q i)*((E.card:ℝ)/k)) (2*(X₀ i)-f))) - (k:ℝ)*error ≤
      (∑ i ∈ univ \ E, ordinary i) + ∑ i ∈ E, max 0 (shared i) := by
  classical
  let b (i : Fin k) := 2*X i - P i
  let A (i : Fin k) := max (-2*q i*((E.card:ℝ)/k)) (2*X₀ i-f)
  have h₁ := sum_le_sum (s := univ \ E) (fun i hi => hDistinct i (mem_sdiff.mp hi).2)
  have h₂ := sum_le_sum (s := E) (fun i hi =>
    shared_gain_lower (hq i) (prefix_le_total E i) hError (hShared i hi))
  have hk : ((univ \ E).card:ℝ)+(E.card:ℝ) = (k:ℝ) := by
    exact_mod_cast (show (univ \ E).card+E.card = k by
      simpa using card_sdiff_add_card_eq_card (subset_univ E))
  have hb : (∑ i : Fin k, b i) = (∑ i ∈ univ \ E,b i)+∑ i ∈ E,b i :=
    (Finset.sum_sdiff (f := b) (subset_univ E)).symm
  have hqsum : (∑ i : Fin k, q i * prefixFraction E i) =
      (∑ i ∈ univ \ E,q i*prefixFraction E i)+∑ i ∈ E,q i*prefixFraction E i :=
    (Finset.sum_sdiff (f := fun i => q i*prefixFraction E i) (subset_univ E)).symm
  rw [sum_prefix_rate_eq_sum_tail E q] at hqsum
  change (∑ i ∈ univ \ E, (b i + 2*q i*prefixFraction E i-error)) ≤ _ at h₁
  change (∑ i ∈ E, (2*q i*prefixFraction E i+A i-error)) ≤ _ at h₂
  change (∑ i,b i) - (∑ i ∈ E,(b i-2*discreteTail q i-A i))-(k:ℝ)*error ≤ _
  simp only [sum_sub_distrib,sum_add_distrib, sum_const, nsmul_eq_mul] at h₁ h₂ ⊢
  simp only [mul_assoc, ← mul_sum] at h₁ h₂ ⊢
  have hErr : ((univ \ E).card:ℝ)*error + (E.card:ℝ)*error = (k:ℝ)*error := by
    rw [← add_mul,hk]
  linarith only [h₁,h₂,hErr,hqsum,hb]

end SubadditiveProphet.Refined.TwoBaseline
