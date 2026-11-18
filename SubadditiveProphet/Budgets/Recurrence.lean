import SubadditiveProphet.Market
import SubadditiveProphet.Records

/-! Deletion of one record in the budget and the Harris elimination step. -/
namespace SubadditiveProphet.Budgets
open Finset
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [DecidableEq ι]

def wholeHitProbability (P : Law Ω) (hits : Ω → Finset ι) (J : Finset ι) : ℚ :=
  P.expect (fun x => if J ⊆ hits x then 1 else 0)

def nearWholeHitProbability (P : Law Ω) (hits : Ω → Finset ι) (J : Finset ι) : ℚ :=
  P.expect (fun x => if (J \ hits x).card ≤ 1 then 1 else 0)

def deletionBudget (P : Law Ω) (hits : Ω → Finset ι) (base : ℚ)
    (rebate : Finset ι → ι → ℚ) (J : Finset ι) : ℚ :=
  (J.card:ℚ)*base+wholeHitProbability P hits J+∑ j ∈ J, rebate J j

theorem wholeHitProbability_delete (P : Law Ω) (hits : Ω → Finset ι) (J : Finset ι) (hJ : J.Nonempty) :
    ∑ a ∈ J, wholeHitProbability P hits (J.erase a) =
      ((J.card-1:ℕ):ℚ)*wholeHitProbability P hits J+nearWholeHitProbability P hits J := by
  unfold wholeHitProbability nearWholeHitProbability Law.expect
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  have h : ∑ a ∈ J, (if J.erase a ⊆ hits x then (1:ℚ) else 0) =
      (((J.filter fun a => J.erase a ⊆ hits x).card : ℕ) : ℚ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h,deletion_count J (hits x) hJ]
  push_cast
  split_ifs <;> ring

private theorem sum_erase_sum (J : Finset ι) (hJ : J.Nonempty) (f : ι → ℚ) :
    ∑ a ∈ J, ∑ j ∈ J.erase a, f j = ((J.card-1:ℕ):ℚ)*(∑ j ∈ J, f j) := by
  have h₁ : 1 ≤ J.card := card_pos.mpr hJ
  calc
    _ = ∑ a ∈ J, ((∑ j ∈ J, f j) - f a) := by
      apply sum_congr rfl
      intro a ha
      have h := sum_erase_add J f ha
      linarith
    _ = _ := by simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_sub h₁,Nat.cast_one]; ring

theorem deletionBudget_recurrence (P : Law Ω) (hits : Ω → Finset ι) (base : ℚ)
    (rebate : Finset ι → ι → ℚ) (J : Finset ι) (hJ : J.Nonempty)
    (hmono : ∀ a ∈ J, ∀ b ∈ J.erase a, rebate (J.erase a) b ≤ rebate J b) :
    (∑ a ∈ J, deletionBudget P hits base rebate (J.erase a))-nearWholeHitProbability P hits J
      ≤ ((J.card-1:ℕ):ℚ)*deletionBudget P hits base rebate J := by
  unfold deletionBudget
  rw [sum_add_distrib,sum_add_distrib,wholeHitProbability_delete P hits J hJ]
  have hc :
      ∑ a ∈ J, ((J.erase a).card:ℚ)*base = ((J.card-1:ℕ):ℚ)*((J.card:ℚ)*base) := by
    calc
      _ = ∑ _a ∈ J, ((J.card-1:ℕ):ℚ)*base := by
        exact sum_congr rfl fun a ha => by rw [card_erase_of_mem ha]
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hr : (∑ a ∈ J, ∑ j ∈ J.erase a, rebate (J.erase a) j) ≤
      ((J.card-1:ℕ):ℚ)*(∑ j ∈ J, rebate J j) := by
    rw [← sum_erase_sum J hJ]
    exact sum_le_sum fun a ha => sum_le_sum (hmono a ha)
  rw [hc]
  linarith only [hr]

/-- The deletion branch allows errors in the smaller budgets and the
near-unanimous hit probability. The bound is uniform in the family of records. -/
theorem deletionBudget_ge_of_erases (P : Law Ω) (hits : Ω → Finset ι) (base : ℚ)
    (rebate : Finset ι → ι → ℚ) (J : Finset ι) (hJ : 2 ≤ J.card)
    (hmono : ∀ a ∈ J, ∀ b ∈ J.erase a, rebate (J.erase a) b ≤ rebate J b)
    (target eraseError hitError : ℚ)
    (herase : ∀ a ∈ J, target-eraseError ≤ deletionBudget P hits base rebate (J.erase a))
    (hhit : nearWholeHitProbability P hits J ≤ target+hitError) :
    target-((J.card:ℚ)*eraseError+hitError)/((J.card-1:ℕ):ℚ) ≤ deletionBudget P hits base rebate J := by
  have hn : J.Nonempty := card_pos.mp (by omega)
  have hd := deletionBudget_recurrence P hits base rebate J hn hmono
  have hprev := sum_le_sum herase
  rw [sum_const,nsmul_eq_mul] at hprev
  have hc : 0 < ((J.card-1:ℕ):ℚ) := by exact_mod_cast (show 0 < J.card-1 by omega)
  have he : (J.card:ℚ)=((J.card-1:ℕ):ℚ)+1 := by
    rw [Nat.cast_sub (show 1 ≤ J.card by omega),Nat.cast_one,sub_add_cancel]
  have h : target-deletionBudget P hits base rebate J ≤
      ((J.card:ℚ)*eraseError+hitError)/((J.card-1:ℕ):ℚ) := by
    apply (le_div_iff₀ hc).2
    nlinarith only [hd,hprev,hhit,congrArg (fun v : ℚ => v*target) he]
  linarith only [h]

/-- Eliminate the all-hit conditional probability from the Harris lower bound.
The same inequality accommodates estimates on a finite grid with explicit
errors in the conditional correlation and the near-unanimous probability. -/
theorem harris_eliminate {t u r₀ p w target hitError correlationError : ℝ}
    (ht : 1 ≤ t) (hu : 0 < u) (hr : 0 ≤ r₀) (hru : r₀ ≤ u)
    (htarget : target-hitError ≤ 1-u+u*w)
    (hcorr : (1-r₀/u)*(w+(t-1)*p) ≤ t*p+correlationError) :
    1-u+(u-r₀)/(u+(t-1)*r₀)*(target-hitError-1+u)
      - u^2*correlationError/(u+(t-1)*r₀) ≤ 1-u+u*p := by
  let den := u+(t-1)*r₀
  have hden : 0 < den := add_pos_of_pos_of_nonneg hu (mul_nonneg (sub_nonneg.mpr ht) hr)
  have hnorm : 1-r₀/u = (u-r₀)/u := by rw [sub_div,div_self hu.ne']
  rw [hnorm,div_mul_eq_mul_div,div_le_iff₀ hu] at hcorr
  have hscaled : (u-r₀)*w ≤ den*p+u*correlationError := by
    dsimp [den]
    nlinarith only [hcorr]
  have hmain : (u-r₀)*(target-hitError-1+u) ≤ den*(u*p)+u^2*correlationError := by
    calc
      _ ≤ (u-r₀)*(u*w) :=
        mul_le_mul_of_nonneg_left (by linarith only [htarget]) (sub_nonneg.mpr hru)
      _ = u*((u-r₀)*w) := by ring
      _ ≤ u*(den*p+u*correlationError) := mul_le_mul_of_nonneg_left hscaled hu.le
      _ = _ := by ring
  have hnum : ((u-r₀)*(target-hitError-1+u)-u^2*correlationError)/den ≤ u*p := by
    apply (div_le_iff₀ hden).2
    linarith only [hmain,mul_comm den (u*p)]
  change 1-u+(u-r₀)/den*(target-hitError-1+u)-u^2*correlationError/den ≤ 1-u+u*p
  rw [div_mul_eq_mul_div]
  linarith only [hnum,sub_div ((u-r₀)*(target-hitError-1+u)) (u^2*correlationError) den]

end
end SubadditiveProphet.Budgets
