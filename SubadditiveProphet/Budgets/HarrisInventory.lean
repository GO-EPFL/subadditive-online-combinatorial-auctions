import SubadditiveProphet.Budgets.BaseCost
import SubadditiveProphet.Budgets.HarrisUniform

/-! The actual finite cover bounds in the high near-hit branches for five
through seven records. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

theorem uniform_harris_near_cover_budget (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (R : ι → RegularRecord k q),
        (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover) →
        J.card ≤ N →
        let W := fun j => (R j).val.witness
        let x : ℝ := ((unanimousDates J W).card:ℝ)/k
        (J.card = 5 ∧ 1/5 ≤ x) ∨ J.card = 6 ∨ J.card = 7 →
        ∀ η : ℝ, 0 ≤ η → G-η ≤ (inventoryMass (nearJointHitGoods J W):ℝ) →
        G+3*b₂-η-e k ≤
          ((∑ j ∈ J, ((finalMenu k q).price (some (R j)) / Fintype.card (Good k q)) : ℚ):ℝ) := by
  obtain ⟨a,ha,HA⟩ := uniform_cover_base_cost N
  obtain ⟨b,hb,HB⟩ := uniform_harris_hit_of_near N
  refine ⟨fun k => a k+b k,by simpa using ha.add hb,?_⟩
  filter_upwards [HA,HB,eventually_ge_atTop 2] with k KA KB hk q ι J R hcover hN W₀ x₀ hcase η hη hNear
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
  have hPrice := KA q ι J R hN hcover
  have hHit := KB q ι J W hJ hN η hη hNear
  rw [neg_div,jointHitGoods_eq_allHitGoods] at hHit
  have hRate : 3*b₂ ≤ (J.card:ℝ)*b₂ := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 3 ≤ J.card by omega)) (by norm_num [b₂])
  change harrisHitBound (J.card:ℝ) u-η-b k ≤ _ at hHit
  dsimp only at hPrice
  change (J.card:ℝ)*(baseBudget u+b₂)+_ - a k ≤ _ at hPrice
  nlinarith only [hMain,hPrice,hHit,hRate]

end
end SubadditiveProphet.Budgets
