import Mathlib.Tactic

/-! Finite independent types, irrevocable online allocation, and the prophet benchmark. -/
namespace SubadditiveProphet
open Finset
noncomputable section

/-- Values and all finite-market probabilities are rational. -/
structure Valuation (α : Type) [DecidableEq α] where
  value : Finset α → ℚ
  normalized : value ∅ = 0
  monotone : Monotone value
  subadditive : ∀ X Y, value (X ∪ Y) ≤ value X + value Y

theorem Valuation.nonneg {α} [DecidableEq α] (v : Valuation α) (X : Finset α) :
    0 ≤ v.value X := v.normalized ▸ v.monotone (empty_subset X)

structure Law (α : Type) [Fintype α] where
  mass : α → ℚ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def Law.expect {α} [Fintype α] (p : Law α) (f : α → ℚ) : ℚ :=
  ∑ a, p.mass a * f a

theorem Law.expect_mono {α} [Fintype α] (p : Law α) {f g : α → ℚ}
    (h : ∀ a, f a ≤ g a) : p.expect f ≤ p.expect g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

@[simp] theorem Law.expect_const {α} [Fintype α] (p : Law α) (c : ℚ) :
    p.expect (fun _ => c) = c := by simp [Law.expect, ← sum_mul, p.total]

structure Buyer (α : Type) [DecidableEq α] where
  typeCount : ℕ
  law : Law (Fin typeCount)
  valuation : Fin typeCount → Valuation α

variable {α : Type} [DecidableEq α]

abbrev Action (S : Finset α) := {X : Finset α // X ∈ S.powerset}

instance (S : Finset α) : Nonempty (Action S) :=
  ⟨⟨∅, mem_powerset.mpr (empty_subset _)⟩⟩

def best (S : Finset α) (f : Action S → ℚ) : ℚ := univ.sup' univ_nonempty f

omit [DecidableEq α] in
theorem le_best (S : Finset α) (f : Action S → ℚ) (X : Action S) : f X ≤ best S f :=
  le_sup' f (mem_univ X)

/-- Each visit draws a fresh type from that buyer's law. The maximum is inside
the present expectation and outside the recursion for unobserved buyers. -/
def online : List (Buyer α) → Finset α → ℚ
  | [], _ => 0
  | b :: bs, S => b.law.expect fun i =>
      best S fun X => (b.valuation i).value X.val + online bs (S \ X.val)

/-- Optimize over feasible allocations of a fully observed valuation profile. -/
def hindsight : List (Valuation α) → Finset α → ℚ
  | [], _ => 0
  | v :: vs, S => best S fun X => v.value X.val + hindsight vs (S \ X.val)

/-- Iterating each buyer's finite expectation gives the independent product law. -/
def profileExpectation : List (Buyer α) → (List (Valuation α) → ℚ) → ℚ
  | [], f => f []
  | b :: bs, f => b.law.expect fun i =>
      profileExpectation bs fun vs => f (b.valuation i :: vs)

def prophet (bs : List (Buyer α)) (S : Finset α) : ℚ :=
  profileExpectation bs (fun vs => hindsight vs S)

/-- A randomized conditional action at every history, with a separate
continuation for every observed type and chosen subbundle. -/
def Policy : List (Buyer α) → Finset α → Type
  | [], _ => Unit
  | b :: bs, S => Fin b.typeCount →
      Law (Action S) × ((X : Action S) → Policy bs (S \ X.val))

def policyWelfare : (bs : List (Buyer α)) → (S : Finset α) → Policy bs S → ℚ
  | [], _, _ => 0
  | b :: bs, S, π => b.law.expect fun i =>
      (π i).1.expect fun X =>
        (b.valuation i).value X.val + policyWelfare bs (S \ X.val) ((π i).2 X)

theorem policyWelfare_le_online (bs : List (Buyer α)) (S : Finset α) (π : Policy bs S) :
    policyWelfare bs S π ≤ online bs S := by
  induction bs generalizing S with
  | nil => rfl
  | cons b bs ih =>
    apply b.law.expect_mono
    intro i
    let f (X : Action S) := (b.valuation i).value X.val + online bs (S \ X.val)
    calc
      _ ≤ (π i).1.expect (fun _ => best S f) := by
        apply Law.expect_mono
        intro X
        exact (add_le_add_right (ih _ _) _).trans (le_best S f X)
      _ = _ := Law.expect_const ..

def Law.pure {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) : Law ι where
  mass i := if a = i then 1 else 0
  nonneg i := by split <;> norm_num
  total := by simp

@[simp] theorem Law.expect_pure {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι) (f : ι → ℚ) : (Law.pure a).expect f = f a := by
  classical
  simp [Law.expect, Law.pure, ite_mul]

theorem exists_optimal_policy (bs : List (Buyer α)) (S : Finset α) :
    ∃ π : Policy bs S, policyWelfare bs S π = online bs S := by
  classical
  induction bs generalizing S with
  | nil => exact ⟨(), rfl⟩
  | cons b bs ih =>
    choose next hnext using ih
    let f (i : Fin b.typeCount) (X : Action S) :=
      (b.valuation i).value X.val + online bs (S \ X.val)
    have h (i) : ∃ X : Action S, best S (f i) = f i X := by
      obtain ⟨X, _, hX⟩ := Finset.exists_mem_eq_sup' univ_nonempty (f i)
      exact ⟨X, hX⟩
    choose winner hw using h
    refine ⟨fun i => (Law.pure (winner i), fun X => next (S \ X.val)), ?_⟩
    simp only [policyWelfare, online, Law.expect_pure, hnext]
    exact congrArg b.law.expect (funext fun i => (hw i).symm)

theorem online_nonneg (bs : List (Buyer α)) (S : Finset α) : 0 ≤ online bs S := by
  induction bs generalizing S with
  | nil => rfl
  | cons b bs ih =>
    simp only [online, Law.expect]
    apply sum_nonneg
    intro i _
    apply mul_nonneg (b.law.nonneg i)
    let X : Action S := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    exact (add_nonneg ((b.valuation i).nonneg X.val) (ih _)).trans (le_best _ _ X)

theorem hindsight_nonneg (vs : List (Valuation α)) (S : Finset α) : 0 ≤ hindsight vs S := by
  induction vs generalizing S with
  | nil => rfl
  | cons v vs ih =>
    let X : Action S := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    exact (add_nonneg (v.nonneg X.val) (ih _)).trans (le_best _ _ X)

theorem profileExpectation_nonneg (bs : List (Buyer α)) (f : List (Valuation α) → ℚ)
    (h : ∀ vs, 0 ≤ f vs) : 0 ≤ profileExpectation bs f := by
  induction bs generalizing f with
  | nil => exact h []
  | cons b bs ih =>
    simp only [profileExpectation, Law.expect]
    exact sum_nonneg fun i _ => mul_nonneg (b.law.nonneg i) (ih _ fun vs => h (b.valuation i :: vs))

theorem prophet_nonneg (bs : List (Buyer α)) (S : Finset α) : 0 ≤ prophet bs S :=
  profileExpectation_nonneg _ _ fun vs => hindsight_nonneg vs S

structure Market where
  goods : ℕ
  buyers : List (Buyer (Fin goods))

def Market.onlineValue (M : Market) : ℚ := online M.buyers univ
def Market.prophetValue (M : Market) : ℚ := prophet M.buyers univ

end
end SubadditiveProphet
