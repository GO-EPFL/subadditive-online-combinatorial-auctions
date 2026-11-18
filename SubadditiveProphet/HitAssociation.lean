import SubadditiveProphet.ColumnTests

namespace SubadditiveProphet.IndependentTests
open Finset
noncomputable section

variable {α : Type} [DecidableEq α]

private def subsetMean (p : ℚ) (s : Finset α) (f : Finset α → ℚ) : ℚ :=
  ∑ t ∈ s.powerset, independent p s.card t.card * f t

private theorem subsetMean_insert (p : ℚ) {s : Finset α} {a : α} (ha : a ∉ s)
    (f : Finset α → ℚ) :
    subsetMean p (insert a s) f = (1-p)*subsetMean p s f + p*subsetMean p s (fun t => f (insert a t)) := by
  unfold subsetMean
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have hle := card_le_card (mem_powerset.mp ht)
    rw [independent, independent, card_insert_of_notMem ha,
      show s.card+1-t.card = s.card-t.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    rw [independent, independent, card_insert_of_notMem ha, card_insert_of_notMem hat,
      Nat.add_sub_add_right, pow_succ]
    ring

omit [DecidableEq α] in
private theorem subsetMean_mono {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset α) (f g : Finset α → ℚ) (h : ∀ t ⊆ s, f t ≤ g t) :
    subsetMean p s f ≤ subsetMean p s g := by
  apply sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left (h _ (mem_powerset.mp ht))
    (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))

private theorem subsetMean_mul_le {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : Finset α) (f g : Finset α → ℚ) (hf : Monotone f) (hg : Monotone g) :
    subsetMean p s f * subsetMean p s g ≤ subsetMean p s (fun t => f t*g t) := by
  induction s using Finset.induction_on generalizing f g with
  | empty => simp [subsetMean,independent]
  | @insert a s ha ih =>
    simp only [subsetMean_insert p ha]
    let f₁ (t : Finset α) := f (insert a t)
    let g₁ (t : Finset α) := g (insert a t)
    have h₀ := ih f g hf hg
    have h₁ := ih f₁ g₁ (fun _ _ h => hf (insert_subset_insert _ h))
      (fun _ _ h => hg (insert_subset_insert _ h))
    have hf₁ := subsetMean_mono hp hp' s f f₁ (fun _ _ => hf (subset_insert _ _))
    have hg₁ := subsetMean_mono hp hp' s g g₁ (fun _ _ => hg (subset_insert _ _))
    calc
      _ ≤ (1-p)*(subsetMean p s f * subsetMean p s g) +
          p*(subsetMean p s f₁ * subsetMean p s g₁) := by
        nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
          (mul_nonneg (sub_nonneg.mpr hf₁) (sub_nonneg.mpr hg₁))]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left h₁ hp)

theorem harris_hits {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f g : Finset α → ℚ) (hf : Monotone f) (hg : Monotone g) :
    (independentHits p hp hp').expect f * (independentHits p hp hp').expect g ≤
      (independentHits p hp hp').expect (fun t => f t*g t) :=
  subsetMean_mul_le hp hp' univ f g hf hg

theorem harris_hits_antitone {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f g : Finset α → ℚ) (hf : Antitone f) (hg : Antitone g) :
    (independentHits p hp hp').expect f * (independentHits p hp hp').expect g ≤
      (independentHits p hp hp').expect (fun t => f t*g t) := by
  let D : Law (Finset α) := independentHits p hp hp'
  have hneg (u : Finset α → ℚ) : D.expect (fun t => -u t) = -D.expect u := by
    simp only [Law.expect, mul_neg, sum_neg_distrib]
  have h := harris_hits hp hp' (fun t => -f t) (fun t => -g t)
    (fun _ _ h => neg_le_neg (hf h)) (fun _ _ h => neg_le_neg (hg h))
  simpa only [← show D = independentHits p hp hp' from rfl, hneg, neg_mul_neg] using h

theorem harris_hits_product {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (fs : List (Finset α → ℚ)) (hfs : ∀ f ∈ fs, Monotone f ∧ ∀ t, 0 ≤ f t) :
    (fs.map (independentHits p hp hp').expect).prod ≤
      (independentHits p hp hp').expect (fun t => (fs.map fun f => f t).prod) := by
  let D : Law (Finset α) := independentHits p hp hp'
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hf := hfs f List.mem_cons_self
    have hrest (g) (hg : g ∈ fs) := hfs g (List.mem_cons_of_mem _ hg)
    have hnonneg : 0 ≤ D.expect f := by
      rw [← D.expect_const 0]
      exact D.expect_mono fun t => hf.2 t
    have hmono : Monotone (fun t => (fs.map fun g => g t).prod) := by
      intro x y hxy
      exact List.prod_map_le_prod_map₀ _ _ (fun g hg => (hrest g hg).2 x)
        (fun g hg => (hrest g hg).1 hxy)
    exact (mul_le_mul_of_nonneg_left (ih hrest) hnonneg).trans (harris_hits hp hp' _ _ hf.1 hmono)

/-- Join the columns of an array of active hits into a single set of hits. -/
def sigmaHitsEquiv {ι : Type} [Fintype ι] [DecidableEq ι] {γ : ι → Type}
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)] :
    (∀ i, Finset (γ i)) ≃ Finset (Σ i, γ i) where
  toFun x := univ.sigma x
  invFun t i := univ.filter fun a => Sigma.mk i a ∈ t
  left_inv x := by funext i; ext a; simp [mem_sigma]
  right_inv t := by ext ⟨i,a⟩; simp [mem_sigma]

theorem independent_columns_expect {ι : Type} [Fintype ι] [DecidableEq ι] {γ : ι → Type}
    [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)] {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : Finset (Σ i, γ i) → ℚ) :
    (Law.piLaw fun i => independentHits (α := γ i) p hp hp').expect (fun x => f (sigmaHitsEquiv x)) =
      (independentHits p hp hp').expect f := by
  unfold Law.expect
  apply Fintype.sum_equiv sigmaHitsEquiv
  intro x
  congr 1
  change (∏ i, independent p (Fintype.card (γ i)) (x i).card) =
    independent p (Fintype.card (Σ i, γ i)) (univ.sigma x).card
  simp only [independent, prod_mul_distrib, prod_pow_eq_pow_sum, Fintype.card_sigma, card_sigma]
  rw [sum_tsub_distrib]
  exact fun i _ => card_le_univ (x i)

/-- The categorical hit set on the active labels of a family of columns. -/
def categoricalColumns {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) (A : ι → Finset (Fin k)) : Law (Finset (Σ i, A i)) :=
  (Law.piLaw fun _ : ι => Law.uniform k hk).pushforward
    (fun x => sigmaHitsEquiv (fun i => observedHits (A i) (x i)))

def columnError {ι : Type} [Fintype ι] {k : ℕ} (A : ι → Finset (Fin k)) : ℚ :=
  ∑ i, ((A i).card : ℚ) * ((A i).card-1 : ℕ) * (1/(k:ℚ))^2

theorem columnError_nonneg {ι : Type} [Fintype ι] {k : ℕ} (A : ι → Finset (Fin k)) :
    0 ≤ columnError A := sum_nonneg fun _ _ => by positivity

theorem columnError_le {ι : Type} [Fintype ι] {k D : ℕ} (hk : 0 < k)
    (A : ι → Finset (Fin k)) (hmax : ∀ i, (A i).card ≤ D) (hsum : ∑ i, (A i).card ≤ k*D) :
    columnError A ≤ (D:ℚ)^2/k := by
  have hsum' : (∑ i, ((A i).card : ℚ)) ≤ (k:ℚ)*D := by exact_mod_cast hsum
  calc
    _ ≤ ∑ i, ((A i).card : ℚ)*D*(1/(k:ℚ))^2 := by
      apply sum_le_sum
      intro i _
      have h : (↑((A i).card-1) : ℚ) ≤ D := by
        exact_mod_cast (Nat.sub_le (A i).card 1).trans (hmax i)
      gcongr
    _ = (∑ i, ((A i).card : ℚ))*D*(1/(k:ℚ))^2 := by simp only [sum_mul]
    _ ≤ (k:ℚ)*D*D*(1/(k:ℚ))^2 := by gcongr
    _ = _ := by
      have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp [hk']

theorem independentHits_expect_empty {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (independentHits (α := α) p hp hp').expect (fun t => if t = ∅ then 1 else 0) =
      (1-p) ^ Fintype.card α := by
  simp only [Law.expect, independentHits, mul_ite, mul_one, mul_zero]
  simp [independent]

/-- In the Bernoulli law, every test of a specified subset fails with
probability `(1-p)` to the power of the number of specified tests. -/
theorem independentHits_expect_disjoint {p : ℚ} [Fintype α] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset α) :
    (independentHits p hp hp').expect (fun t => if Disjoint t S then (1:ℚ) else 0) = (1-p)^S.card := by
  classical
  let U := (univ : Finset α) \ S
  have hfilter : (univ.filter fun t : Finset α => Disjoint t S) = U.powerset := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_powerset,U]
    exact ⟨fun h a ha => mem_sdiff.mpr ⟨mem_univ _, fun hs => disjoint_left.mp h ha hs⟩,
      fun h => disjoint_left.mpr fun a ha => (mem_sdiff.mp (h ha)).2⟩
  have hcard : U.card + S.card = Fintype.card α := by
    simpa [U] using card_sdiff_add_card_eq_card (subset_univ S)
  simp only [Law.expect, independentHits, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hfilter]
  calc
    _ = ∑ t ∈ U.powerset, (1-p)^S.card * (p^t.card*(1-p)^(U.card-t.card)) := by
      apply sum_congr rfl
      intro t ht
      have h := card_le_card (mem_powerset.mp ht)
      rw [independent, show Fintype.card α-t.card = S.card+(U.card-t.card) by omega, pow_add]
      ring
    _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow]; simp

theorem categorical_columns_expect_error {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) (A : ι → Finset (Fin k)) (f : Finset (Σ i, A i) → ℚ)
    (hf : ∀ t, f t ∈ Set.Icc 0 1) :
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    |(categoricalColumns hk A).expect f-(independentHits p (by positivity) hp').expect f| ≤ columnError A := by
  dsimp only [categoricalColumns, columnError]
  rw [Law.expect_pushforward]
  have h := categorical_columns_replacement hk A (fun x => f (sigmaHitsEquiv x)) (fun x => hf _)
  simpa only [independent_columns_expect] using h

private theorem list_prod_unit_interval {ω : Type} (xs : List ω) (f : ω → ℚ)
    (hf : ∀ x ∈ xs, f x ∈ Set.Icc 0 1) : (xs.map f).prod ∈ Set.Icc 0 1 := by
  refine ⟨List.prod_nonneg (List.forall_mem_map.mpr (fun x hx => (hf x hx).1)), ?_⟩
  calc
    _ ≤ (xs.map (fun _ => (1:ℚ))).prod :=
      List.prod_map_le_prod_map₀ f _ (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2)
    _ = 1 := by simp

private theorem list_prod_error {ω : Type} (xs : List ω) (f g : ω → ℚ) {E : ℚ} (hE : 0 ≤ E)
    (hf : ∀ x ∈ xs, f x ∈ Set.Icc 0 1) (hg : ∀ x ∈ xs, g x ∈ Set.Icc 0 1)
    (hclose : ∀ x ∈ xs, f x-g x ≤ E) :
    (xs.map f).prod-(xs.map g).prod ≤ (xs.length : ℚ)*E := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hF (y) (hy : y ∈ xs) := hf y (List.mem_cons_of_mem _ hy)
    have hG (y) (hy : y ∈ xs) := hg y (List.mem_cons_of_mem _ hy)
    have htail := ih hF hG (fun y hy => hclose y (List.mem_cons_of_mem _ hy))
    obtain ⟨hf0,hf1⟩ := list_prod_unit_interval xs f hF
    have hfirst := (mul_le_mul_of_nonneg_right (hclose x List.mem_cons_self) hf0).trans
      (mul_le_of_le_one_right hE hf1)
    have hsecond := (mul_le_mul_of_nonneg_left htail (hg x List.mem_cons_self).1).trans
      (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hE) (hg x List.mem_cons_self).2)
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _ = (f x-g x)*(xs.map f).prod+g x*((xs.map f).prod-(xs.map g).prod) := by ring
      _ ≤ E+(xs.length:ℚ)*E := add_le_add hfirst hsecond
      _ = _ := by ring

/-- Positive association carries over from independent tests to categorical
draws, up to one error for the joint event and one for each marginal. -/
theorem categorical_columns_harris {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : 0 < k) (A : ι → Finset (Fin k)) (fs : List (Finset (Σ i, A i) → ℚ))
    (hm : ∀ f ∈ fs, Monotone f) (h01 : ∀ f ∈ fs, ∀ t, f t ∈ Set.Icc 0 1) :
    let P := categoricalColumns hk A
    (fs.map P.expect).prod ≤ P.expect (fun t => (fs.map fun f => f t).prod) +
      ((fs.length : ℚ)+1)*columnError A := by
  let P := categoricalColumns hk A
  let p : ℚ := 1/k
  let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
  let Q : Law (Finset (Σ i, A i)) := independentHits p (by positivity) hp'
  have hE := columnError_nonneg A
  have mean_mem (D : Law (Finset (Σ i, A i))) (f : Finset (Σ i, A i) → ℚ)
      (hf : ∀ t, f t ∈ Set.Icc 0 1) : D.expect f ∈ Set.Icc 0 1 := by
    constructor
    · rw [← D.expect_const 0]
      exact D.expect_mono fun t => (hf t).1
    · rw [← D.expect_const 1]
      exact D.expect_mono fun t => (hf t).2
  have hclose f (hf : ∀ t, f t ∈ Set.Icc 0 1) : |P.expect f-Q.expect f| ≤ columnError A :=
    categorical_columns_expect_error hk A f hf
  have hmarg := list_prod_error fs P.expect Q.expect hE
    (fun f hf => mean_mem P f (h01 f hf)) (fun f hf => mean_mem Q f (h01 f hf))
    (fun f hf => (abs_le.mp (hclose f (h01 f hf))).2)
  let g (t : Finset (Σ i, A i)) := (fs.map fun f => f t).prod
  have hg (t) : g t ∈ Set.Icc 0 1 := list_prod_unit_interval fs (fun f => f t) (fun f hf => h01 f hf t)
  have hjoint := (abs_le.mp (hclose g hg)).1
  have h := harris_hits_product (p := p) (by positivity) hp' fs
    (fun f hf => ⟨hm f hf, fun t => (h01 f hf t).1⟩)
  change (fs.map Q.expect).prod ≤ Q.expect g at h
  change (fs.map P.expect).prod ≤ P.expect g + ((fs.length : ℚ)+1)*columnError A
  linarith only [hmarg,hjoint,h]

end
end SubadditiveProphet.IndependentTests
