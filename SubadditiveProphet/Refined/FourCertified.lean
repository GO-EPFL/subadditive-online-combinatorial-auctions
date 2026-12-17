import SubadditiveProphet.Refined.FourData
import SubadditiveProphet.Refined.FourBudgetTransfer

namespace SubadditiveProphet.Refined
open Budgets.FourRecords Budgets.Interval Filter Topology Finset

/-- The committed dyadic subdivision rules out a nonpositive refined
four-record budget, provided the budget includes the local rebates used by
the supporting inequalities. -/
theorem refinedFour_numerical_positive {P : Profile}
    (D : RefinedWeightedDates P) (E : BinnedDates P) (hP : Ordered P) {value : ℝ}
    (hBudget : ∀ R, (∀ j, (R j).Contains (P.duplicateRate j)) →
      refinedBaseFour P + refinedPremium D + singletonPremium E (thirdRate (pairCap R 0 : ℝ)) ≤ value) :
    0 < value :=
  refinedFour_budget_of_certificate D E hP FourData.certificate.tree value
    (refinedTreePass_sound FourData.certificate.pass) hBudget

/-- The four-record lower bound with the checked subdivision supplied. -/
theorem uniform_four_basic_budget_verified :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (W : ι → Construction.Path k q), J.card = 4 →
        baseCover-err k ≤ (basicBudget hk J W J:ℝ) :=
  uniform_four_basic_budget_lower FourData.certificate.tree (refinedTreePass_sound FourData.certificate.pass)

end SubadditiveProphet.Refined
