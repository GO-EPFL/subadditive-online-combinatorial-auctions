import SubadditiveProphet.Market

/-! The counting and probability estimates in the low-degree projection argument.
A weight is the squared coefficient mass with a given coordinate support. -/
namespace SubadditiveProphet.Information
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def influence (w : Finset ι → ℚ) (d : ℕ) (i : ι) : ℚ :=
  ∑ A : Finset ι, if A.card ≤ d ∧ i ∈ A then w A else 0

theorem total_influence_le (w : Finset ι → ℚ) (d : ℕ) (hw : ∀ A, 0 ≤ w A)
    (ht : ∑ A, w A ≤ 1) : ∑ i, influence w d i ≤ d := by
  unfold influence
  rw [sum_comm]
  calc
    _ ≤ ∑ A : Finset ι, (d:ℚ)*w A := by
      apply sum_le_sum
      intro A _
      by_cases h : A.card ≤ d
      · simp [h, Finset.sum_ite_mem, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hw A)
      · simp [h, mul_nonneg (Nat.cast_nonneg _) (hw A)]
    _ = (d:ℚ)* ∑ A, w A := (mul_sum ..).symm
    _ ≤ d := by simpa using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℚ) d)

/-- A discarded Fourier coefficient is counted by at least one later witness.
This bound holds simultaneously for every visible set J of the permitted size. -/
theorem discarded_le_influence (w : Finset ι → ℚ) (hw : ∀ A, 0 ≤ w A)
    (J later : Finset ι) (d : ℕ) (hJ : J.card ≤ d) :
    (∑ A : Finset ι, if A ⊆ J ∧ (A ∩ later).Nonempty then w A else 0) ≤
      ∑ i ∈ later, influence w d i := by
  unfold influence
  rw [sum_comm (s := later)]
  apply sum_le_sum
  intro A _
  split_ifs with h
  · obtain ⟨i, hi⟩ := h.2
    have hA := (card_le_card h.1).trans hJ
    have hi' := mem_inter.mp hi
    calc
      w A = (if A.card ≤ d ∧ i ∈ A then w A else 0) := by simp [hA,hi'.1]
      _ ≤ _ := single_le_sum (f := fun j => if A.card ≤ d ∧ j ∈ A then w A else 0)
        (fun j _ => by split <;> first | apply hw | rfl) hi'.2
  · exact sum_nonneg fun j _ => by split <;> first | apply hw | rfl

variable {Ω : Type} [Fintype Ω]

def prob (p : Law Ω) (s : Finset Ω) : ℚ := ∑ x ∈ s, p.mass x

/-- The future witness choices may be dependent. Only the marginal inclusion
probability of each fixed column enters the expectation. -/
theorem expected_weight_le (p : Law Ω) (chosen : Ω → Finset ι) (weight : ι → ℚ)
    (hw : ∀ i, 0 ≤ weight i) (bound : ℚ)
    (h : ∀ i, prob p (univ.filter fun x => i ∈ chosen x) ≤ bound) :
    p.expect (fun x => ∑ i ∈ chosen x, weight i) ≤ bound * ∑ i, weight i := by
  unfold Law.expect
  have hsum (x : Ω) :
      p.mass x*(∑ i ∈ chosen x, weight i) =
        ∑ i : ι, (if i ∈ chosen x then p.mass x else 0)*weight i := by
    simp [ite_mul, sum_ite_mem, mul_sum]
  simp_rw [hsum]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hw i)
  simpa [prob,sum_filter] using h i

theorem markov (p : Law Ω) (X : Ω → ℚ) (hX : ∀ x, 0 ≤ X x) (a : ℚ) (ha : 0 < a) :
    prob p (univ.filter fun x => a ≤ X x) ≤ p.expect X / a := by
  apply (le_div_iff₀ ha).mpr
  unfold prob Law.expect
  rw [sum_mul, sum_filter]
  apply sum_le_sum
  intro x _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (p.nonneg x)
  · exact mul_nonneg (p.nonneg x) (hX x)

end
end SubadditiveProphet.Information
