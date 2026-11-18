import SubadditiveProphet.Valuations

namespace SubadditiveProphet
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

/-- Hindsight can achieve the welfare of any disjoint allocation contained in
the inventory. The list gives the buyers in arrival order. -/
theorem allocation_le_hindsight (allocation : List (Valuation α × Finset α))
    (S : Finset α) (contained : ∀ p ∈ allocation, p.2 ⊆ S)
    (disjoint : allocation.Pairwise fun p q => Disjoint p.2 q.2) :
    (allocation.map fun p => p.1.value p.2).sum ≤ hindsight (allocation.map Prod.fst) S := by
  induction allocation generalizing S with
  | nil => simp [hindsight]
  | cons p tail ih =>
    let X : Action S := ⟨p.2, mem_powerset.mpr (contained _ List.mem_cons_self)⟩
    have h := List.pairwise_cons.mp disjoint
    have htail : ∀ q ∈ tail, q.2 ⊆ S \ p.2 := by
      intro q hq x hx
      exact mem_sdiff.mpr ⟨contained q (List.mem_cons_of_mem _ hq) hx,
        fun hp => disjoint_left.mp (h.1 q hq) hp hx⟩
    simp only [List.map_cons, List.sum_cons, hindsight]
    calc
      _ ≤ p.1.value p.2 + hindsight (tail.map Prod.fst) (S \ p.2) :=
        add_le_add le_rfl (ih _ htail h.2)
      _ ≤ _ := le_best S _ X

/-- A pointwise bound on profiles drawn from the buyers gives the same bound
on their expected payoff. Profiles outside the finite type model are irrelevant. -/
theorem le_profileExpectation_of_profiles (bs : List (Buyer α)) (f : List (Valuation α) → ℚ)
    (c : ℚ) (h : ∀ vs, List.Forall₂ (fun b v => ∃ t, b.valuation t = v) bs vs → c ≤ f vs) :
    c ≤ profileExpectation bs f := by
  induction bs generalizing f with
  | nil => exact h [] List.Forall₂.nil
  | cons b bs ih =>
    rw [profileExpectation, ← b.law.expect_const c]
    apply b.law.expect_mono
    intro t
    exact ih _ fun vs hvs => h _ (List.Forall₂.cons ⟨t, rfl⟩ hvs)

private theorem hindsight_append_ge (vs tail : List (Valuation α)) (S : Finset α) :
    hindsight vs S ≤ hindsight (vs++tail) S := by
  induction vs generalizing S with
  | nil => exact hindsight_nonneg tail S
  | cons v vs ih =>
    simp only [hindsight,List.cons_append,best]
    apply sup'_le univ_nonempty
    intro X _
    exact (add_le_add_right (ih (S \ X.val)) _).trans (le_best S _ X)

private theorem hindsight_last_ge (vs : List (Valuation α)) (v : Valuation α) (S : Finset α) :
    v.value S ≤ hindsight (vs++[v]) S := by
  induction vs with
  | nil =>
    simpa [hindsight] using le_best S (fun X => v.value X.val)
      (⟨S, mem_powerset.mpr Subset.rfl⟩ : Action S)
  | cons a vs ih =>
    let X : Action S := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    have h := le_best S (fun X => a.value X.val + hindsight (vs++[v]) (S \ X.val)) X
    exact ih.trans (by simpa [X,a.normalized,hindsight] using h)

theorem profileExpectation_mono (bs : List (Buyer α)) (f g : List (Valuation α) → ℚ)
    (h : ∀ vs, f vs ≤ g vs) : profileExpectation bs f ≤ profileExpectation bs g := by
  induction bs generalizing f g with
  | nil => exact h []
  | cons b bs ih => exact b.law.expect_mono fun i => ih _ _ fun vs => h (b.valuation i::vs)

theorem profileExpectation_append (bs cs : List (Buyer α)) (f : List (Valuation α) → ℚ) :
    profileExpectation (bs++cs) f =
      profileExpectation bs (fun vs => profileExpectation cs (fun ws => f (vs++ws))) := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append,profileExpectation,ih]

theorem profileExpectation_affine (bs : List (Buyer α)) (f : List (Valuation α) → ℚ) (a b : ℚ) :
    profileExpectation bs (fun vs => a*f vs+b) = a*profileExpectation bs f + b := by
  induction bs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    simp only [profileExpectation,ih,Law.expect]
    simp only [mul_add, sum_add_distrib, ← sum_mul, v.law.total, one_mul]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

/-- In the low state the prophet uses the early allocation. In the high
state it reserves every item for the last buyer. -/
theorem prophet_rare_lower (bs : List (Buyer α)) (v : Valuation α) (k : ℕ) (hk : 0 < k)
    (S : Finset α) :
    (1-1/(k:ℚ))*prophet bs S+v.value S ≤ prophet (bs++[rareBuyer v k hk]) S := by
  unfold prophet
  rw [profileExpectation_append, ← profileExpectation_affine]
  apply profileExpectation_mono
  intro vs
  let B := rareBuyer v k hk
  change _ ≤ ∑ i : Fin 2, B.law.mass i*hindsight (vs++[B.valuation i]) S
  rw [Fin.sum_univ_two]
  have h₀ := hindsight_append_ge vs [B.valuation (0 : Fin 2)] S
  have h₁ := hindsight_last_ge vs (B.valuation (1 : Fin 2)) S
  have h := add_le_add (mul_le_mul_of_nonneg_left h₀ (B.law.nonneg (0 : Fin 2)))
    (mul_le_mul_of_nonneg_left h₁ (B.law.nonneg (1 : Fin 2)))
  simpa [B,rareBuyer,Valuation.scale,Nat.ne_of_gt hk] using h

end
end SubadditiveProphet
