import SubadditiveProphet.Budgets.Recurrence
import SubadditiveProphet.Constants

namespace SubadditiveProphet.Budgets
open Finset

variable {Ω ι : Type} [Fintype Ω] [DecidableEq ι]

theorem four_budget_when_near_small_with_gap (P : Law Ω) (hits : Ω → Finset ι) (base : ℚ)
    (rebate : Finset ι → ι → ℚ) (J : Finset ι) (hJ : J.card = 4) (target gap error : ℝ)
    (hm : ∀ a ∈ J, ∀ b ∈ J.erase a, rebate (J.erase a) b ≤ rebate J b)
    (hprev : ∀ a ∈ J, target-gap-error ≤ (deletionBudget P hits base rebate (J.erase a) : ℝ))
    (hsmall : (nearWholeHitProbability P hits J : ℝ) ≤ target-4*gap+error) :
    target-(5/3)*error ≤ (deletionBudget P hits base rebate J : ℝ) := by
  have hrec := (Rat.cast_le (K := ℝ)).mpr
    (deletionBudget_recurrence P hits base rebate J (card_pos.mp (by omega)) hm)
  push_cast at hrec
  have hsum := sum_le_sum hprev
  simp only [sum_const,nsmul_eq_mul,hJ,Nat.cast_ofNat] at hsum
  norm_num [hJ] at hrec
  linarith only [hrec,hsum,hsmall]

theorem four_budget_when_near_small (P : Law Ω) (hits : Ω → Finset ι) (base : ℚ)
    (rebate : Finset ι → ι → ℚ) (J : Finset ι) (hJ : J.card = 4) (error : ℝ)
    (hm : ∀ a ∈ J, ∀ b ∈ J.erase a, rebate (J.erase a) b ≤ rebate J b)
    (hprev : ∀ a ∈ J, G-(27/10000+beta)-error ≤ (deletionBudget P hits base rebate (J.erase a) : ℝ))
    (hsmall : (nearWholeHitProbability P hits J : ℝ) ≤ G-4*(27/10000+beta)+error) :
    G-(5/3)*error ≤ (deletionBudget P hits base rebate J : ℝ) :=
  four_budget_when_near_small_with_gap P hits base rebate J hJ G (27/10000+beta) error hm hprev hsmall

/-- For bounded record count, the deletion induction preserves a uniform
vanishing error. Only the four-record base case and the high-near-hit branch
need their own estimates. -/
theorem deletionBudget_ge_all_sizes (P : Law Ω) (hits : Ω → Finset ι) (base : ℚ)
    (rebate : Finset ι → ι → ℚ) (ambient : Finset ι) (N : ℕ) {target error : ℝ} (he : 0 ≤ error)
    (mono : ∀ J, ∀ a ∈ J, ∀ b ∈ J.erase a, rebate (J.erase a) b ≤ rebate J b)
    (baseFour : ∀ J ⊆ ambient, J.card = 4 → J.card ≤ N →
      target-error ≤ (deletionBudget P hits base rebate J : ℝ))
    (highNear : ∀ J ⊆ ambient, 5 ≤ J.card → J.card ≤ N → target < (nearWholeHitProbability P hits J : ℝ) →
      target-error ≤ (deletionBudget P hits base rebate J : ℝ)) :
    ∀ J ⊆ ambient, 4 ≤ J.card → J.card ≤ N →
      target-(2:ℝ)^N*error ≤ (deletionBudget P hits base rebate J : ℝ) := by
  have aux : ∀ J ⊆ ambient, 4 ≤ J.card → J.card ≤ N →
      target-(2:ℝ)^J.card*error ≤ (deletionBudget P hits base rebate J : ℝ) := by
    intro J
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      intro hA hJ hN
      have herr : error ≤ (2:ℝ)^J.card*error := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) he
      by_cases ht : J.card = 4
      · exact (sub_le_sub_left herr _).trans (baseFour J hA ht hN)
      by_cases hhigh : target < (nearWholeHitProbability P hits J : ℝ)
      · exact (sub_le_sub_left herr _).trans (highNear J hA (by omega) hN hhigh)
      have hnear : (nearWholeHitProbability P hits J : ℝ) ≤ target := le_of_not_gt hhigh
      have hm : 1 ≤ J.card := by omega
      have hn := card_pos.mp (show 0 < J.card by omega)
      have hc : (0:ℝ) < ((J.card-1:ℕ):ℝ) := by exact_mod_cast (show 0 < J.card-1 by omega)
      have hrec := (Rat.cast_le (K := ℝ)).mpr (deletionBudget_recurrence P hits base rebate J hn (mono J))
      push_cast at hrec
      let E := (2:ℝ)^(J.card-1)*error
      have hsum : ∑ a ∈ J, (target-E) ≤ ∑ a ∈ J, (deletionBudget P hits base rebate (J.erase a) : ℝ) := by
        apply sum_le_sum
        intro a ha
        have hcard := card_erase_of_mem ha
        have h := ih (J.erase a) (erase_ssubset ha) ((erase_subset a J).trans hA) (by omega) (by omega)
        simpa only [E,hcard] using h
      simp only [sum_const,nsmul_eq_mul] at hsum
      have he0 : 0 ≤ E := mul_nonneg (by positivity) he
      have hcoef : (J.card:ℝ) = ((J.card-1:ℕ):ℝ)+1 := by rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel]
      have hpow : (2:ℝ)^J.card*error = 2*E := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
        unfold E
        ring
      have hdiff : (J.card:ℝ)*E ≤ ((J.card-1:ℕ):ℝ)*(2*E) := by
        have hden : (1:ℝ) ≤ ((J.card-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ J.card-1 by omega)
        rw [hcoef]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hden) he0]
      rw [hpow]
      apply le_of_mul_le_mul_left _ hc
      nlinarith only [hrec,hsum,hnear,hdiff,congrArg (fun x : ℝ => x*target) hcoef]
  intro J hA hJ hN
  have hpow : (2:ℝ)^J.card ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hN
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hpow he) _).trans (aux J hA hJ hN)

end SubadditiveProphet.Budgets
