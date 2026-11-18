import SubadditiveProphet.Budgets.ThreeAsyncInventory
import SubadditiveProphet.Budgets.ThreeCertificates

/-! The three-record deletion budget and complete-cover price. -/
namespace SubadditiveProphet.Budgets.ThreeInventory
open Finset Filter Topology Construction CommonPartition
open scoped BigOperators

theorem uniform_three_basic_budget :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (R : Fin 3 → RegularRecord k q),
        G-27/10000-beta-e k ≤ (basicBudget hk univ R univ:ℝ) :=
  uniform_three_basic_budget_lower_of_shortfall fun _ _ => ThreeRecords.arbitrary_shortfall

theorem uniform_three_cover_budget :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover) →
      G+3*b₂-e k ≤ (coverPrice R:ℝ) := by
  apply uniform_full_three_of_shortfall (fun _ _ => ThreeRecords.cover_shortfall)
  intro x y hx hy
  have h := ThreeRecords.small_shortfall hx hy
  linarith only [h,hx.1,hy.1]

end SubadditiveProphet.Budgets.ThreeInventory
