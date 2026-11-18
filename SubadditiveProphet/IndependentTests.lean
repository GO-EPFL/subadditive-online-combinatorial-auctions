import SubadditiveProphet.Market

namespace SubadditiveProphet.Law
open Finset

/-- Push a finite law forward along an observable of a sample. -/
noncomputable def pushforward {α β : Type} [Fintype α] [Fintype β] (P : Law α) (f : α → β) : Law β := by
  classical
  refine ⟨fun b => ∑ a ∈ univ.filter (fun a => f a = b), P.mass a,
    fun b => sum_nonneg (fun a _ => P.nonneg a), ?_⟩
  simp only [sum_filter]
  rw [sum_comm]
  simpa using P.total

theorem expect_pushforward {α β : Type} [Fintype α] [Fintype β] (P : Law α)
    (f : α → β) (g : β → ℚ) : (P.pushforward f).expect g = P.expect (fun a => g (f a)) := by
  classical
  simp only [pushforward, expect, sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul]

/-- Independent coordinates with possibly different finite outcome spaces. -/
noncomputable def piLaw {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P : ∀ i, Law (α i)) : Law (∀ i, α i) := by
  classical
  refine ⟨fun x => ∏ i, (P i).mass (x i), fun x => prod_nonneg (fun i _ => (P i).nonneg (x i)), ?_⟩
  rw [← Fintype.prod_sum]
  simp only [Law.total, Finset.prod_const_one]

theorem piLaw_pushforward {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (P : ∀ i, Law (α i)) (f : ∀ i, α i → β i) :
    (piLaw P).pushforward (fun x i => f i (x i)) = piLaw (fun i => (P i).pushforward (f i)) := by
  classical
  suffices ((piLaw P).pushforward (fun x i => f i (x i))).mass =
      (piLaw (fun i => (P i).pushforward (f i))).mass by
    generalize (piLaw P).pushforward (fun x i => f i (x i)) = X at *
    generalize piLaw (fun i => (P i).pushforward (f i)) = Y at *
    cases X
    cases Y
    congr
  funext y
  simp only [piLaw, pushforward]
  have h : (univ.filter fun x : ∀ i, α i => (fun i => f i (x i)) = y) =
      Fintype.piFinset (fun i => univ.filter (fun a => f i a = y i)) := by
    ext x
    simp [funext_iff, Fintype.mem_piFinset]
  rw [h, ← prod_univ_sum]

end SubadditiveProphet.Law

/-! Total variation for categorical symbol tests in a single column. -/
namespace SubadditiveProphet.IndependentTests
open Finset

def categorical (p : ℚ) (l h : ℕ) : ℚ :=
  if h=0 then 1-l*p else if h=1 then p else 0

def independent (p : ℚ) (l h : ℕ) : ℚ := p^h*(1-p)^(l-h)

/-- Only singleton-hit outcomes can lose mass under independent replacement. -/
theorem excess (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) (l h : ℕ) :
    max 0 (categorical p l h-independent p l h) =
      if h=1 then p*(1-(1-p)^(l-1)) else 0 := by
  have hw := sub_nonneg.mpr hp'
  rcases h with _|h
  · simp only [categorical,independent,if_true,pow_zero,one_mul,Nat.sub_zero,
      Nat.zero_ne_one,if_false]
    apply max_eq_left
    have hb := one_add_mul_le_pow (show (-2:ℚ) ≤ -p by linarith) l
    rw [← sub_eq_add_neg] at hb
    linarith
  · rcases h with _|h
    · change max 0 (categorical p l 1-independent p l 1) = p*(1-(1-p)^(l-1))
      simp [categorical,independent]
      have hPow := pow_le_one₀ hw (show 1-p ≤ 1 by linarith) (n := l-1)
      rw [max_eq_right (by nlinarith [mul_nonneg hp (sub_nonneg.mpr hPow)])]
      ring
    · simp [categorical,independent, mul_nonneg (pow_nonneg hp _) (pow_nonneg hw _)]

theorem total_variation {α : Type} [Fintype α] [DecidableEq α] (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ s : Finset α, max 0 (categorical p (Fintype.card α) s.card -
      independent p (Fintype.card α) s.card)) =
      Fintype.card α*p*(1-(1-p)^(Fintype.card α-1)) := by
  simp_rw [excess p hp hp']
  rw [←sum_filter]
  have hs : univ.filter (fun s : Finset α => s.card=1) = (univ : Finset α).powersetCard 1 := by
    ext; simp
  rw [hs,sum_const,card_powersetCard]
  simp [nsmul_eq_mul,mul_assoc]

theorem quadratic_bound (l : ℕ) (p : ℚ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (l:ℚ)*p*(1-(1-p)^(l-1)) ≤ (l:ℚ)*(l-1:ℕ)*p^2 := by
  have hb := one_add_mul_le_pow (show (-2:ℚ) ≤ -p by linarith) (l-1)
  rw [← sub_eq_add_neg] at hb
  have hl : 1-(1-p)^(l-1) ≤ (l-1:ℕ)*p := by linarith
  calc
    _ ≤ (l:ℚ)*p*((l-1:ℕ)*p) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

/-- Positive mass discrepancy of two probability laws on the same outcomes. -/
def variation {α : Type} [Fintype α] (P Q : Law α) : ℚ :=
  ∑ a, max 0 (P.mass a - Q.mass a)

private theorem variation_swap {α : Type} [Fintype α] (P Q : Law α) :
    variation P Q = variation Q P := by
  unfold variation
  have h := show ∑ a, (P.mass a - Q.mass a) = 0 by simp [sum_sub_distrib, P.total, Q.total]
  have hpoint (a : α) : max 0 (P.mass a - Q.mass a) - max 0 (Q.mass a - P.mass a) =
      P.mass a - Q.mass a := by
    rcases le_total (P.mass a) (Q.mass a) with hp | hp
    · rw [max_eq_left (sub_nonpos.mpr hp), max_eq_right (sub_nonneg.mpr hp)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr hp), max_eq_left (sub_nonpos.mpr hp), sub_zero]
  have heq := sum_congr (s₁ := (univ : Finset α)) rfl fun a _ => hpoint a
  rw [sum_sub_distrib] at heq
  linarith

private theorem expect_sub_le_variation {α : Type} [Fintype α] (P Q : Law α)
    (f : α → ℚ) (hf : ∀ a, f a ∈ Set.Icc 0 1) : P.expect f - Q.expect f ≤ variation P Q := by
  unfold Law.expect variation
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro a _
  rw [← sub_mul]
  calc
    _ ≤ max 0 (P.mass a - Q.mass a) * f a :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (hf a).1
    _ ≤ _ := mul_le_of_le_one_right (le_max_left ..) (hf a).2

private theorem variation_eq_one_sub_sum_min {α : Type} [Fintype α] (P Q : Law α) :
    variation P Q = 1 - ∑ a, min (P.mass a) (Q.mass a) := by
  unfold variation
  have h (a : α) : max 0 (P.mass a-Q.mass a) = P.mass a-min (P.mass a) (Q.mass a) := by
    rcases le_total (P.mass a) (Q.mass a) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h]
  simp only [h, sum_sub_distrib, P.total]

private theorem one_sub_prod_le_sum {ι : Type} (s : Finset ι) (z : ι → ℚ)
    (hz : ∀ i, z i ∈ Set.Icc 0 1) : 1 - (∏ i ∈ s, z i) ≤ ∑ i ∈ s, (1-z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h := prod_le_one (fun j _ => (hz j).1) (fun j _ => (hz j).2) (s := s)
    calc
      _ = (1-z i)+z i*(1-(∏ j ∈ s, z j)) := by ring
      _ ≤ (1-z i)+(1-(∏ j ∈ s, z j)) :=
        add_le_add le_rfl (mul_le_of_le_one_left (sub_nonneg.mpr h) (hz i).2)
      _ ≤ _ := add_le_add le_rfl ih

/-- Variation of a product is bounded by the sum of the coordinate variations. -/
theorem piLaw_variation {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (P Q : ∀ i, Law (α i)) : variation (Law.piLaw P) (Law.piLaw Q) ≤ ∑ i, variation (P i) (Q i) := by
  classical
  let overlap (i : ι) := ∑ a, min ((P i).mass a) ((Q i).mass a)
  have ho (i) : overlap i ∈ Set.Icc 0 1 := by
    refine ⟨sum_nonneg (fun a _ => le_min ((P i).nonneg a) ((Q i).nonneg a)), ?_⟩
    rw [← (P i).total]
    exact sum_le_sum (fun a _ => min_le_left ..)
  have hp (x : ∀ i, α i) :
      (∏ i, min ((P i).mass (x i)) ((Q i).mass (x i))) ≤
        min ((Law.piLaw P).mass x) ((Law.piLaw Q).mass x) := by
    apply le_min <;> apply prod_le_prod
    · exact fun i _ => le_min ((P i).nonneg _) ((Q i).nonneg _)
    · exact fun i _ => min_le_left ..
    · exact fun i _ => le_min ((P i).nonneg _) ((Q i).nonneg _)
    · exact fun i _ => min_le_right ..
  rw [variation_eq_one_sub_sum_min]
  have hs := sum_le_sum (s := (univ : Finset (∀ i, α i))) (fun x _ => hp x)
  have hsum := Fintype.prod_sum (fun i (a : α i) => min ((P i).mass a) ((Q i).mass a))
  rw [← hsum] at hs
  exact (sub_le_sub_left hs 1).trans (by
    simpa only [overlap, variation_eq_one_sub_sum_min] using one_sub_prod_le_sum univ overlap ho)

theorem abs_expect_sub_le_variation {α : Type} [Fintype α] (P Q : Law α)
    (f : α → ℚ) (hf : ∀ a, f a ∈ Set.Icc 0 1) : |P.expect f-Q.expect f| ≤ variation P Q := by
  rw [abs_le]
  refine ⟨?_, expect_sub_le_variation P Q f hf⟩
  have h := expect_sub_le_variation Q P f hf
  rw [variation_swap] at h
  linarith

/-- Product-law expectation for a finite list of coordinate laws. -/
def productExpectation {α : Type} [Fintype α] : List (Law α) → (List α → ℚ) → ℚ
  | [], f => f []
  | p :: ps, f => p.expect fun a => productExpectation ps (fun tail => f (a :: tail))

private theorem productExpectation_mem {α : Type} [Fintype α] (ps : List (Law α))
    (f : List α → ℚ) (hf : ∀ xs, f xs ∈ Set.Icc 0 1) :
    productExpectation ps f ∈ Set.Icc 0 1 := by
  induction ps generalizing f with
  | nil => exact hf []
  | cons p ps ih =>
    change p.expect _ ∈ Set.Icc 0 1
    constructor
    · rw [← p.expect_const 0]
      exact p.expect_mono fun a => (ih _ fun xs => hf (a :: xs)).1
    · rw [← p.expect_const 1]
      exact p.expect_mono fun a => (ih _ fun xs => hf (a :: xs)).2

/-- Changing independent coordinate laws changes the expectation of a function
in `[0,1]` by at most the sum of the coordinate variations. -/
theorem product_expectation_variation {α : Type} [Fintype α] (ps : List (Law α × Law α))
    (f : List α → ℚ) (hf : ∀ xs, f xs ∈ Set.Icc 0 1) :
    |productExpectation (ps.map Prod.fst) f - productExpectation (ps.map Prod.snd) f| ≤
      (ps.map fun p => variation p.1 p.2).sum := by
  induction ps generalizing f with
  | nil => simp [productExpectation]
  | cons p ps ih =>
    let g (a : α) := productExpectation (ps.map Prod.fst) (fun tail => f (a :: tail))
    let h (a : α) := productExpectation (ps.map Prod.snd) (fun tail => f (a :: tail))
    let E := (ps.map fun q => variation q.1 q.2).sum
    have hg a : g a ∈ Set.Icc 0 1 := productExpectation_mem _ _ (fun xs => hf (a :: xs))
    have herr a : |g a - h a| ≤ E := ih _ (fun xs => hf (a :: xs))
    have havg (Q : Law α) : |Q.expect g - Q.expect h| ≤ E := by
      have he : Q.expect g - Q.expect h = Q.expect (fun a => g a - h a) := by
        simp [Law.expect, mul_sub, sum_sub_distrib]
      rw [he, abs_le]
      constructor
      · rw [← Q.expect_const (-E)]
        exact Q.expect_mono fun a => (abs_le.mp (herr a)).1
      · rw [← Q.expect_const E]
        exact Q.expect_mono fun a => (abs_le.mp (herr a)).2
    have hforward := expect_sub_le_variation p.1 p.2 g hg
    have hreverse := expect_sub_le_variation p.2 p.1 g hg
    rw [variation_swap p.2 p.1] at hreverse
    change |p.1.expect g - p.2.expect h| ≤ variation p.1 p.2 + E
    rw [abs_le]
    have htail := abs_le.mp (havg p.2)
    constructor <;> linarith

end SubadditiveProphet.IndependentTests
