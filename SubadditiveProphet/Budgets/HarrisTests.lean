import SubadditiveProphet.Budgets.Recurrence
import SubadditiveProphet.HitAssociation

/-! Harris's inequality on the residual tests after removing unanimous dates. -/
namespace SubadditiveProphet.Budgets
open Finset
open IndependentTests
noncomputable section

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Each successful record has at least one positive residual test. -/
def testHits (J : Finset ι) (tests : ι → Finset α) (Z : Finset α) : Finset ι :=
  J.filter fun j => ¬Disjoint Z (tests j)

omit [DecidableEq ι] in
theorem testHits_mono (J : Finset ι) (tests : ι → Finset α) : Monotone (testHits J tests) := by
  intro X Y h j hj
  have hh := mem_filter.mp hj
  exact mem_filter.mpr ⟨hh.1,fun hy => hh.2 (hy.mono_left h)⟩

private theorem indicator_mono {β : Type} [Preorder β] (P : β → Prop) [∀ b, Decidable (P b)]
    (h : ∀ a b, a ≤ b → P a → P b) : Monotone (fun x => if P x then (1:ℚ) else 0) := by
  intro a b hab
  by_cases ha : P a
  · simp [ha,h a b hab ha]
  · simp only [if_neg ha]
    split_ifs <;> norm_num

private theorem expect_complement_eq {β : Type} [Fintype β] (P : Law β)
    (F : β → Prop) [∀ t, Decidable (F t)] :
    P.expect (fun t => if ¬F t then 1 else 0) = 1-P.expect (fun t => if F t then 1 else 0) := by
  calc
    _ = P.expect (fun t => 1 - if F t then 1 else 0) := by
      congr 1
      funext t
      by_cases h : F t <;> simp [h]
    _ = P.expect (fun _ => 1) - P.expect (fun t => if F t then 1 else 0) := by
      simp only [Law.expect,mul_sub,sum_sub_distrib]
    _ = _ := by rw [Law.expect_const]

theorem testHit_marginal {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (J : Finset ι) (tests : ι → Finset α) {j : ι} (hj : j ∈ J) :
    (independentHits p hp hp').expect (fun Z => if j ∈ testHits J tests Z then 1 else 0) =
      1-(1-p)^(tests j).card := by
  have h (Z : Finset α) : j ∈ testHits J tests Z ↔ ¬Disjoint Z (tests j) := by
    simp only [testHits,mem_filter,hj,true_and]
  simp only [h,expect_complement_eq,independentHits_expect_disjoint]

/-- For a family whose residual test sets have one common cardinality, apply
Harris separately to a record and to the joint hits of all the other records.
Summing these bounds gives the manuscript's conditional Harris inequality. -/
theorem residualHarris {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (J : Finset ι) (hJ : J.Nonempty) (tests : ι → Finset α) (d : ℕ)
    (hcard : ∀ j ∈ J, (tests j).card = d) :
    let P : Law (Finset α) := independentHits p hp hp'
    let H := testHits J tests
    (1-(1-p)^d)*(nearWholeHitProbability P H J+((J.card-1:ℕ):ℚ)*wholeHitProbability P H J)
      ≤ (J.card:ℚ)*wholeHitProbability P H J := by
  classical
  let P : Law (Finset α) := independentHits p hp hp'
  let H := testHits J tests
  let v := 1-(1-p)^d
  have h (j : ι) (hj : j ∈ J) :
      v*wholeHitProbability P H (J.erase j) ≤ wholeHitProbability P H J := by
    let a (Z : Finset α) : ℚ := if j ∈ H Z then 1 else 0
    let b (Z : Finset α) : ℚ := if J.erase j ⊆ H Z then 1 else 0
    have ha : Monotone a := indicator_mono (fun Z : Finset α => j ∈ H Z)
      (fun _ _ hX hJ => testHits_mono J tests hX hJ)
    have hb : Monotone b := indicator_mono (fun Z : Finset α => J.erase j ⊆ H Z)
      (fun _ _ hX hY => hY.trans (testHits_mono J tests hX))
    have hl := harris_hits hp hp' a b ha hb
    have hm := testHit_marginal hp hp' J tests hj
    rw [hcard j hj] at hm
    change P.expect a = v at hm
    change P.expect a * wholeHitProbability P H (J.erase j) ≤ P.expect (fun Z => a Z*b Z) at hl
    have hr : (fun Z => a Z*b Z) = (fun Z => if J ⊆ H Z then 1 else 0) := by
      funext Z
      by_cases hh : j ∈ H Z
      · have hIff : J.erase j ⊆ H Z ↔ J ⊆ H Z := by
          constructor
          · intro hE
            rw [← insert_erase hj,insert_subset_iff]
            exact ⟨hh,hE⟩
          · intro hE
            exact (erase_subset _ _).trans hE
        simp [a,b,hh,hIff]
      · have hN : ¬ J ⊆ H Z := fun h => hh (h hj)
        simp [a,b,hh,hN]
    rw [hm,hr] at hl
    exact hl
  have hsum := sum_le_sum h
  rw [← mul_sum,wholeHitProbability_delete P H J hJ,sum_const,nsmul_eq_mul,add_comm] at hsum
  exact hsum

end
end SubadditiveProphet.Budgets
