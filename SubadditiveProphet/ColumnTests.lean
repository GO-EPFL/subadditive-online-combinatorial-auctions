import SubadditiveProphet.IndependentTests
import SubadditiveProphet.Valuations
import Mathlib.Algebra.Order.BigOperators.Expect

namespace SubadditiveProphet.IndependentTests
open Finset
open scoped BigOperators
noncomputable section

/-- Independent Bernoulli tests on the indicated labels. -/
def independentHits {α : Type} [Fintype α] [DecidableEq α] (p : ℚ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : Law (Finset α) where
  mass s := independent p (Fintype.card α) s.card
  nonneg s := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  total := by
    simp only [independent, Fintype.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- A categorical draw hits its own label if that label is tested. -/
def observedHits {α : Type} [DecidableEq α] (A : Finset α) (x : α) : Finset A :=
  if hx : x ∈ A then {⟨x,hx⟩} else ∅

@[simp]
theorem mem_observedHits {α : Type} [DecidableEq α] (A : Finset α) (x : α) (a : A) :
    a ∈ observedHits A x ↔ a.val = x := by
  unfold observedHits
  split_ifs with hx
  · simp only [mem_singleton, Subtype.ext_iff]
  · simp only [notMem_empty, false_iff]
    exact fun h => hx (h ▸ a.property)

theorem categoricalHits_mass {k : ℕ} (hk : 0 < k) (A : Finset (Fin k)) (s : Finset A) :
    ((Law.uniform k hk).pushforward (observedHits A)).mass s =
      categorical (1/(k:ℚ)) (Fintype.card A) s.card := by
  classical
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  let witnesses := univ.filter fun x : Fin k => observedHits A x = s
  have hmass : ((Law.uniform k hk).pushforward (observedHits A)).mass s = (witnesses.card : ℚ) / k := by
    simp [Law.pushforward, Law.uniform, witnesses, nsmul_eq_mul, div_eq_mul_inv]
    left
    apply congrArg Finset.card
    ext x
    simp
  rw [hmass]
  by_cases h0 : s.card = 0
  · have hs := card_eq_zero.mp h0
    have hw : witnesses = univ \ A := by
      ext x
      simp only [witnesses, hs, mem_filter, mem_univ, true_and, mem_sdiff, observedHits]
      split_ifs <;> simp_all
    have hA : A.card ≤ k := by simpa using card_le_univ A
    rw [hw, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
    simp only [categorical,h0,if_true, Fintype.card_coe, Nat.cast_sub hA]
    field_simp [hk0]
  · by_cases h1 : s.card = 1
    · obtain ⟨a,ha⟩ := card_eq_one.mp h1
      have hw : witnesses = {a.val} := by
        ext x
        simp only [witnesses, ha, mem_filter, mem_univ, true_and, mem_singleton, observedHits]
        split_ifs with hx
        · simp [Subtype.ext_iff, eq_comm]
        · have hn : x ≠ a.val := fun he => hx (he.symm ▸ a.property)
          simp [hn]
      simp [hw,h1,categorical]
    · have hw : witnesses = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have he := congrArg card (mem_filter.mp hx).2
        unfold observedHits at he
        split_ifs at he
        · exact h1 (by simpa using he.symm)
        · exact h0 (by simpa using he.symm)
      simp [hw,h0,h1,categorical]

theorem oneColumn_variation_le {k : ℕ} (hk : 0 < k) (A : Finset (Fin k))
    (hp' : (1/(k:ℚ)) ≤ 1) :
    variation ((Law.uniform k hk).pushforward (observedHits A))
        (independentHits (1/(k:ℚ)) (by positivity) hp') ≤
      (A.card : ℚ) * (A.card-1 : ℕ) * (1/(k:ℚ))^2 := by
  unfold variation
  simp only [categoricalHits_mass, independentHits]
  rw [total_variation (1/(k:ℚ)) (by positivity) hp']
  simpa only [Fintype.card_coe] using quadratic_bound A.card (1/(k:ℚ)) (by positivity) hp'

/-- Every tested column may be replaced by independent bits. The event may
use the entire array of tests, and the bound depends only on the active labels. -/
theorem categorical_columns_replacement {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) (A : ι → Finset (Fin k)) (f : (∀ i, Finset (A i)) → ℚ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    |(Law.piLaw fun _ : ι => Law.uniform k hk).expect (fun x => f fun i => observedHits (A i) (x i)) -
      (Law.piLaw fun i => independentHits p (by positivity) hp').expect f| ≤
      ∑ i, ((A i).card : ℚ) * ((A i).card-1 : ℕ) * p^2 := by
  dsimp only
  rw [← Law.expect_pushforward, Law.piLaw_pushforward]
  exact (abs_expect_sub_le_variation _ _ _ hf).trans <|
    (piLaw_variation ..).trans (sum_le_sum fun i _ => oneColumn_variation_le hk (A i) _)

theorem uniform_columns_expect {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) (f : (ι → Fin k) → ℚ) :
    (Law.piLaw fun _ : ι => Law.uniform k hk).expect f = 𝔼 x, f x := by
  simp only [Law.piLaw, Law.expect, Law.uniform, prod_const, card_univ,
    Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin]
  rw [← mul_sum, one_div_pow]
  simp [div_eq_mul_inv, Nat.cast_pow, mul_comm]

end
end SubadditiveProphet.IndependentTests
