import SubadditiveProphet.Construction.InventoryEstimate
import SubadditiveProphet.Budgets.LargeInventory
import SubadditiveProphet.Budgets.TwoSmallInventory

namespace SubadditiveProphet.Construction
open Finset Filter Topology CommonPartition

/-- A normalized lower bound uniform over all covers of the specified sizes. -/
def UniformCoverBudget (sizes : ℕ → Prop) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (R : ι → RegularRecord k q),
      sizes J.card → ((univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover)) →
      G+3*b₂-e k ≤ ((∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) : ℚ) : ℝ)

theorem UniformCoverBudget.of_fin {n : ℕ}
    (h : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin n → RegularRecord k q),
        ((univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover)) →
        G+3*b₂-e k ≤ ((∑ j, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) : ℚ) : ℝ)) :
    UniformCoverBudget (· = n) := by
  obtain ⟨e,he,hk⟩ := h
  refine ⟨e,he,?_⟩
  filter_upwards [hk] with k hh q ι J R hJ hC
  obtain ⟨f,hf⟩ := Budgets.fin_index_family J hJ
  have hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j : Fin n => (R (f j)).val.leftover) := by
    intro x hx
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (hC hx)
    rw [← hf] at hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    exact mem_biUnion.mpr ⟨a,ha,hj'⟩
  rw [←hf,sum_map]
  exact hh q (R ∘ f) hcover

theorem UniformCoverBudget.union {p q : ℕ → Prop} (hp : UniformCoverBudget p) (hq : UniformCoverBudget q) :
    UniformCoverBudget (fun n => p n ∨ q n) := by
  obtain ⟨a,ha,hA⟩ := hp
  obtain ⟨b,hb,hB⟩ := hq
  refine ⟨fun k => max (a k) (b k),by simpa using ha.max hb,?_⟩
  filter_upwards [hA,hB] with k hkA hkB q ι J R hs hC
  rcases hs with hs | hs
  · exact (sub_le_sub_left (le_max_left ..) _).trans (hkA q ι J R hs hC)
  · exact (sub_le_sub_left (le_max_right ..) _).trans (hkB q ι J R hs hC)

theorem uniform_two_cover_budget : UniformCoverBudget (· = 2) := by
  apply UniformCoverBudget.of_fin
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  simpa only [sub_zero, Budgets.TwoRecords.twoCoverCost] using Budgets.TwoRecords.eventual_two_cover_budget

theorem bounded_inventory_of_cases
    (two : UniformCoverBudget (· = 2)) (three : UniformCoverBudget (· = 3))
    (middle : UniformCoverBudget fun n => 4 ≤ n ∧ n ≤ 7) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (market n).goods * (G+3*b₂-e n) ≤
        ((lastValue (n+2) ((n+2)^12)).value univ : ℝ) := by
  apply inventory_estimate_of_bounded_cover_budgets
  intro B
  have hLarge : UniformCoverBudget (fun n => 8 ≤ n ∧ n ≤ B) := by
    obtain ⟨e,he,h⟩ := Budgets.uniform_large_cover_budget B
    refine ⟨e,he,?_⟩
    filter_upwards [h] with k hk q ι J R hN hC
    exact hk q ι J R hN.1 hN.2 hC
  obtain ⟨e,he,h⟩ := (((two.union three).union middle).union hLarge)
  refine ⟨e,he,?_⟩
  filter_upwards [h] with k hk J h2 hB hC
  have hc : (J.biUnion fun j => j.val.leftover) =
      J.biUnion (fun j => (id j : RegularRecord k (k^12)).val.leftover) := rfl
  apply hk (k^12) (RegularRecord k (k^12)) J id _ (hc ▸ hC)
  omega

theorem uniform_four_through_seven
    (four : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), J.card = 4 →
        G-e k ≤ (Budgets.basicBudget hk J R J:ℝ))
    (highNear : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), 5 ≤ J.card → J.card ≤ 7 →
        G < (inventoryMass (nearJointHitGoods J (fun j => (R j).val.witness)):ℝ) →
        G-e k ≤ (Budgets.basicBudget hk J R J:ℝ)) :
    UniformCoverBudget (fun n => 4 ≤ n ∧ n ≤ 7) := by
  classical
  obtain ⟨a,ha,hFour⟩ := four
  obtain ⟨b,hb,hHigh⟩ := highNear
  let E (k : ℕ) := max 0 (max (a k) (b k))
  let ε (k : ℕ) : ℝ := 2^7*E k+7*(18/(k:ℝ)+2/(k:ℝ)^2)
  have hInv := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hErr : Tendsto (fun k : ℕ => 18/(k:ℝ)+2/(k:ℝ)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using (hInv.const_mul (18:ℝ)).add ((hInv.pow 2).const_mul (2:ℝ))
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (tendsto_const_nhds (x := (0:ℝ))).max (ha.max hb)
  refine ⟨ε,by simpa [ε] using (hE.const_mul ((2:ℝ)^7)).add (hErr.const_mul 7),?_⟩
  filter_upwards [hFour,hHigh,eventually_ge_atTop 2] with k h₄ h₅ hk q ι J R hJ hcover
  have hk₀ : 0 < k := by omega
  have aux : G-(2:ℝ)^7*E k ≤ (Budgets.basicBudget hk₀ J R J:ℝ) := by
    unfold Budgets.basicBudget
    apply Budgets.deletionBudget_ge_all_sizes _ _ _ _ J 7 (le_max_left 0 _)
      (fun M a _ b _ => Budgets.averageBasicRebate_mono (erase_subset a M) R b) _ _ J Subset.rfl hJ.1 hJ.2
    · intro M hM hm _
      have h' := h₄ hk₀ q ι M R hm
      rw [← Budgets.basicBudget_ambient hk₀ hM] at h'
      exact (sub_le_sub_left ((le_max_left ..).trans (le_max_right 0 _)) _).trans h'
    · intro M hM hlo hhi hNear
      rw [Budgets.nearWholeHitProbability_subset hk₀ hM] at hNear
      have h' := h₅ hk₀ q ι M R hlo hhi hNear
      rw [← Budgets.basicBudget_ambient hk₀ hM] at h'
      exact (sub_le_sub_left ((le_max_right ..).trans (le_max_right 0 _)) _).trans h'
  have hcard : 3 ≤ J.card := by have := hJ.1; omega
  exact cover_price_from_basic_lower hk J R hJ.2 hcard hcover aux

end SubadditiveProphet.Construction
