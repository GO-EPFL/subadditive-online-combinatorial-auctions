import SubadditiveProphet.Construction.InventoryCases
import SubadditiveProphet.Budgets.ThreeComplete
import SubadditiveProphet.Budgets.FourInventory
import SubadditiveProphet.Budgets.FourCertificates
import SubadditiveProphet.Budgets.FiveComplete

namespace SubadditiveProphet.Construction
open Filter Topology Finset Budgets

/-- The covering valuation of the final buyer on the whole inventory. -/
theorem full_inventory_estimate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (market n).goods * (G+3*b₂-e n) ≤
        ((lastValue (n+2) ((n+2)^12)).value univ : ℝ) := by
  have three : UniformCoverBudget (· = 3) :=
    UniformCoverBudget.of_fin ThreeInventory.uniform_three_cover_budget
  have four := FourRecords.uniform_four_basic_budget FourRecords.fourRowsCertificate_pass (by
    obtain ⟨e,he,h⟩ := ThreeInventory.uniform_three_basic_budget
    refine ⟨e,he,?_⟩
    rw [show G-(27/10000+beta) = G-27/10000-beta by ring]
    exact uniform_basicBudget_of_fin h)
  exact bounded_inventory_of_cases uniform_two_cover_budget three
    (uniform_four_through_seven four uniform_high_near_basic_budget)

end SubadditiveProphet.Construction
