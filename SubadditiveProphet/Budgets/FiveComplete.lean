import SubadditiveProphet.Budgets.FiveSmallProof
import SubadditiveProphet.Budgets.FiveInventory

namespace SubadditiveProphet.Budgets
open Filter Topology CommonPartition Construction

theorem fiveSmallScalarBound : FiveSmallScalarBound := by
  intro x z s m hx hx' hz _ _ hs _ _ hxs hxm hms hsum
  simpa only [← fiveHitBudget_eq] using
    harris_budget_five_small hx hx' hz hsum hxs hs hxm hms

theorem uniform_high_near_basic_budget :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0<k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), 5≤J.card → J.card≤7 →
        G < (inventoryMass (nearJointHitGoods J (fun j => (R j).val.witness)):ℝ) →
        G-e k ≤ (basicBudget hk J R J:ℝ) :=
  uniform_five_through_seven_high_near fiveSmallScalarBound

end SubadditiveProphet.Budgets
