import SubadditiveProphet.HitAssociation

namespace SubadditiveProphet.Refined

open Finset IndependentTests

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

private def hitShare (w : ℕ → ℚ) (S : Finset α) (j : α) : ℚ :=
  if j ∈ S then w S.card / S.card else 0

omit [Nonempty α] in
private theorem sum_hitShare (w : ℕ → ℚ) (S : Finset α) :
    ∑ j : α, hitShare w S j = if S = ∅ then 0 else w S.card := by
  classical
  by_cases hS : S = ∅
  · simp [hitShare,hS]
  · have hcard : (S.card : ℚ) ≠ 0 := by
      exact_mod_cast (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hS))
    rw [if_neg hS]
    unfold hitShare
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    field_simp

omit [Nonempty α] in
private theorem hitShare_symmetric (w : ℕ → ℚ) (i j : α) :
    (∑ S : Finset α, hitShare w S i) = ∑ S : Finset α, hitShare w S j := by
  classical
  let e := Equiv.swap i j
  refine Fintype.sum_equiv e.finsetCongr _ _ (fun S => ?_)
  have hj : e i = j := Equiv.swap_apply_left i j
  have hm : j ∈ e.finsetCongr S ↔ i ∈ S := by
    rw [← hj, Equiv.finsetCongr_apply]
    simp
  have hc : (e.finsetCongr S).card = S.card := by rw [Equiv.finsetCongr_apply,card_map]
  simp only [hitShare, hm, hc]

private theorem hitShare_marginal (w : ℕ → ℚ) (i : α) :
    (∑ S : Finset α, hitShare w S i) =
      (∑ S : Finset α, if S = ∅ then 0 else w S.card) / (Fintype.card α : ℚ) := by
  have htotal : ∑ S : Finset α, (if S = ∅ then 0 else w S.card) =
      (Fintype.card α : ℚ) * (∑ S : Finset α, hitShare w S i) := by
    simp only [← sum_hitShare]
    rw [sum_comm]
    conv_lhs =>
      arg 2
      intro j
      rw [hitShare_symmetric w j i]
    simp only [sum_const,card_univ,nsmul_eq_mul]
  rw [htotal, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- Average a decreasing function over nonempty Bernoulli hit sets. Selecting
one uniformly random hit makes that function larger. Exchangeability makes
the selected hit uniform among the tested dates. -/
theorem single_hit_expectation_ge {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (g : Finset α → ℚ) (hg : Antitone g) :
    (independentHits p hp hp').expect g ≤
      (1-p)^Fintype.card α * g ∅ +
        (1-(1-p)^Fintype.card α) * ((∑ j : α, g {j})/(Fintype.card α : ℚ)) := by
  classical
  let μ : Law (Finset α) := independentHits p hp hp'
  let w := independent p (Fintype.card α)
  have hWeight (S : Finset α) : μ.mass S = w S.card := rfl
  have h0 : μ.mass ∅ = (1-p)^Fintype.card α := by simp [μ, independentHits, independent]
  have hsum : (∑ S : Finset α, if S = ∅ then 0 else w S.card) = 1-μ.mass ∅ := by
    have hsplit : (∑ S : Finset α, if S = ∅ then 0 else w S.card) = ∑ S : Finset α, (w S.card - (if S = ∅ then w S.card else 0)) := by
      apply sum_congr rfl
      intro S _
      split_ifs <;> simp
    rw [hsplit,sum_sub_distrib]
    simp only [← hWeight,μ.total,sum_ite_eq',mem_univ,if_true]
  have h point : μ.mass point*g point ≤
      (if point = ∅ then μ.mass ∅*g ∅ else 0) + ∑ j : α, hitShare w point j * g {j} := by
    by_cases he : point = ∅
    · subst point
      simp [hitShare]
    · rw [if_neg he,zero_add]
      calc
        _ = ∑ j : α, hitShare w point j * g point := by
          rw [← sum_mul,sum_hitShare,if_neg he,hWeight]
        _ ≤ _ := by
          apply sum_le_sum
          intro j _
          by_cases hj : j ∈ point
          · simp only [hitShare,if_pos hj]
            exact mul_le_mul_of_nonneg_left (hg (singleton_subset_iff.mpr hj))
              (div_nonneg (μ.nonneg _) (Nat.cast_nonneg _))
          · simp [hitShare,hj]
  have htotal := sum_le_sum (s := (univ : Finset (Finset α))) (fun S _ => h S)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at htotal
  rw [sum_comm] at htotal
  simp only [← sum_mul,hitShare_marginal,hsum] at htotal
  rw [← mul_sum,h0] at htotal
  unfold Law.expect
  simpa only [div_eq_mul_inv,mul_assoc,mul_comm ((Fintype.card α:ℚ)⁻¹)] using htotal

/-- Bound the average loss from allowing just one hit in a Bernoulli interval
by the increase in expectation from forcing the interval to have no hits. -/
theorem mean_single_hit_loss_le {p q₀ baseline : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (g : Finset α → ℚ) (hg : Antitone g) (h₀ : g ∅ = q₀)
    (hbaseline : baseline ≤ (independentHits p hp hp').expect g) :
    (1-(1-p)^Fintype.card α) * ((∑ j : α, (q₀ - g {j}))/(Fintype.card α : ℚ)) ≤ q₀-baseline := by
  have h := hbaseline.trans (single_hit_expectation_ge hp hp' g hg)
  rw [h₀] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sub_div,mul_comm (Fintype.card α : ℚ) q₀,
    mul_div_cancel_right₀ _ (by positivity)]
  nlinarith only [h]

end SubadditiveProphet.Refined
