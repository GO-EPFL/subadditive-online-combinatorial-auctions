import SubadditiveProphet.Market

namespace SubadditiveProphet
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

theorem online_inventory_mono (bs : List (Buyer α)) : Monotone (online bs) := by
  induction bs with
  | nil => exact fun _ _ _ => le_rfl
  | cons b bs ih =>
    intro S T hST
    simp only [online]
    apply b.law.expect_mono
    intro i
    apply sup'_le univ_nonempty
    intro X _
    let Y : Action T := ⟨X.val, mem_powerset.mpr ((mem_powerset.mp X.property).trans hST)⟩
    have hrem : S \ X.val ⊆ T \ Y.val := sdiff_subset_sdiff_left X.val hST
    exact (add_le_add le_rfl (ih hrem)).trans (le_best T _ Y)

/-- The price is the opportunity cost of an allocation in the continuation. -/
def continuationPrice (future : List (Buyer α)) (S X : Finset α) : ℚ :=
  online future S-online future (S \ X)

theorem continuationPrice_nonneg (future : List (Buyer α)) (S X : Finset α) :
    0 ≤ continuationPrice future S X :=
  sub_nonneg.mpr (online_inventory_mono future sdiff_subset)

theorem bundle_utility_le_iff_bellman (v : Valuation α) (future : List (Buyer α))
    (S : Finset α) (X Y : Action S) :
    v.value X.val-continuationPrice future S X.val ≤ v.value Y.val-continuationPrice future S Y.val ↔
      v.value X.val+online future (S \ X.val) ≤ v.value Y.val+online future (S \ Y.val) := by
  unfold continuationPrice
  constructor <;> intro h <;> linarith only [h]

/-- Every utility-maximizing demand is optimal for this Bellman stage, so the
implementation is independent of how a buyer breaks ties. -/
theorem bundle_demand_attains_stage_value (v : Valuation α) (future : List (Buyer α)) (S : Finset α)
    (X : Action S)
    (hX : ∀ Y : Action S,
      v.value Y.val-continuationPrice future S Y.val ≤ v.value X.val-continuationPrice future S X.val) :
    v.value X.val+online future (S \ X.val) =
      best S (fun Y => v.value Y.val+online future (S \ Y.val)) := by
  apply le_antisymm (le_best S _ X)
  apply sup'_le univ_nonempty
  intro Y _
  exact (bundle_utility_le_iff_bellman v future S Y X).mp (hX Y)

theorem exists_bundle_demand (v : Valuation α) (future : List (Buyer α)) (S : Finset α) :
    ∃ X : Action S, ∀ Y : Action S,
      v.value Y.val-continuationPrice future S Y.val ≤ v.value X.val-continuationPrice future S X.val := by
  let u (Y : Action S) := v.value Y.val-continuationPrice future S Y.val
  obtain ⟨X,_,hX⟩ := exists_mem_eq_sup' (univ_nonempty (α := Action S)) u
  exact ⟨X,fun Y => (le_best S u Y).trans_eq hX⟩

/-- A fixed choice among the demands uses only the current valuation,
remaining inventory and laws of the remaining buyers. -/
def bundleDemand (v : Valuation α) (future : List (Buyer α)) (S : Finset α) : Action S :=
  Classical.choose (exists_bundle_demand v future S)

def bundlePricingPolicy : (bs : List (Buyer α)) → (S : Finset α) → Policy bs S
  | [], _ => ()
  | b :: bs, S => fun i =>
    (Law.pure (bundleDemand (b.valuation i) bs S),fun X => bundlePricingPolicy bs (S \ X.val))

theorem bundlePricingPolicy_welfare (bs : List (Buyer α)) (S : Finset α) :
    policyWelfare bs S (bundlePricingPolicy bs S) = online bs S := by
  induction bs generalizing S with
  | nil => rfl
  | cons b bs ih =>
    simp only [bundlePricingPolicy,policyWelfare,online,Law.expect_pure,ih]
    apply congrArg b.law.expect
    funext i
    exact bundle_demand_attains_stage_value (b.valuation i) bs S _
      (Classical.choose_spec (exists_bundle_demand (b.valuation i) bs S))

end
end SubadditiveProphet
