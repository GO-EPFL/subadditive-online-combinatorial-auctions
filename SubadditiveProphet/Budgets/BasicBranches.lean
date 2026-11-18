import SubadditiveProphet.Budgets.BasicCost
import SubadditiveProphet.Budgets.HarrisUniform
import SubadditiveProphet.Budgets.UnanimousHits

/-! The large and high near-hit bounds on the ordinary budget of arbitrary
subfamilies, in the form used by the deletion induction. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

theorem uniform_large_basic_budget (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) [DecidableEq ι]
        (ambient J : Finset ι) (R : ι → RegularRecord k q) (hk : 0 < k),
        J ⊆ ambient → 8 ≤ J.card → J.card ≤ N →
        G-e k ≤ (basicBudget hk ambient R J : ℝ) := by
  obtain ⟨a,ha,HA⟩ := uniform_basic_base_budget N
  obtain ⟨s,hs,HS⟩ := Schedule.uniform_survival_limit 1
  refine ⟨fun k => a k+|s k|,by simpa using ha.add hs.abs,?_⟩
  filter_upwards [HA,HS] with k KA KS q ι hι ambient J R hk hA ht hN
  let W := fun j => (R j).val.witness
  let E := unanimousDates J W
  let x : ℝ := (E.card:ℝ)/k
  let u := Real.exp (-x)
  have hJ : J.Nonempty := card_pos.mp (by omega)
  have hx : 0 ≤ x := by unfold x; positivity
  have hd : E.card ≤ k := by simpa using card_le_univ E
  have hx' : x ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hd)
  have htR : (8:ℝ) ≤ (J.card:ℝ) := by exact_mod_cast ht
  have hMain := unanimous_budget_ge_eight htR hx hx'
  have hBase := KA q ι ambient J R hk hA hN
  have hHit := (Rat.cast_le (K := ℝ)).2 (unanimousHitMass_lower hk J hJ R)
  push_cast at hHit
  rw [← jointHitGoods_eq_allHitGoods] at hHit
  have hSurv := (abs_le.mp (KS E.card (by rw [one_mul]; exact hd))).2
  rw [neg_div] at hSurv
  dsimp only at hBase
  rw [neg_div] at hBase
  change (J.card:ℝ)*baseBudget u+(inventoryMass (jointHitGoods J W):ℝ)-a k ≤ _ at hBase
  change 1-(Schedule.w k:ℝ)^E.card ≤ (inventoryMass (jointHitGoods J W):ℝ) at hHit
  change (Schedule.w k:ℝ)^E.card-u ≤ s k at hSurv
  linarith only [hMain,hBase,hHit,hSurv,le_abs_self (s k)]

theorem uniform_harris_near_basic_budget (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) [DecidableEq ι]
        (ambient J : Finset ι) (R : ι → RegularRecord k q) (hk : 0 < k),
        J ⊆ ambient → J.card ≤ N →
        let W := fun j => (R j).val.witness
        let x : ℝ := ((unanimousDates J W).card:ℝ)/k
        (J.card = 5 ∧ 1/5 ≤ x) ∨ J.card = 6 ∨ J.card = 7 →
        ∀ η : ℝ, 0 ≤ η → G-η ≤ (inventoryMass (nearJointHitGoods J W):ℝ) →
        G-η-e k ≤ (basicBudget hk ambient R J : ℝ) := by
  obtain ⟨a,ha,HA⟩ := uniform_basic_base_budget N
  obtain ⟨b,hb,HB⟩ := uniform_harris_hit_of_near N
  refine ⟨fun k => a k+b k,by simpa using ha.add hb,?_⟩
  filter_upwards [HA,HB] with k KA KB q ι hι ambient J R hk hA hN W₀ x₀ hcase η hη hNear
  let W := fun j => (R j).val.witness
  let x : ℝ := ((unanimousDates J W).card:ℝ)/k
  let u := Real.exp (-x)
  have hx : 0 ≤ x := by unfold x; positivity
  have hD : (unanimousDates J W).card ≤ k := by simpa using card_le_univ (unanimousDates J W)
  have hx' : x ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hD)
  have hcard : 5 ≤ J.card := by
    rcases hcase with ⟨h,_⟩ | h | h <;> omega
  have hJ : J.Nonempty := card_pos.mp (by omega)
  have hMain : G < (J.card:ℝ)*baseBudget u+harrisHitBound (J.card:ℝ) u := by
    rcases hcase with ⟨h,h₁⟩ | h | h
    · simpa [h] using harris_budget_five_large h₁ hx'
    · simpa [h] using harris_budget_six hx hx'
    · simpa [h] using harris_budget_seven hx hx'
  have hBase := KA q ι ambient J R hk hA hN
  have hHit := KB q ι J W hJ hN η hη hNear
  rw [neg_div] at hHit
  change harrisHitBound (J.card:ℝ) u-η-b k ≤ _ at hHit
  dsimp only at hBase
  rw [neg_div] at hBase
  change (J.card:ℝ)*baseBudget u+(inventoryMass (jointHitGoods J W):ℝ)-a k ≤ _ at hBase
  linarith only [hMain,hBase,hHit]

end
end SubadditiveProphet.Budgets
