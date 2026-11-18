import SubadditiveProphet.Budgets.BaseRebate
import SubadditiveProphet.Budgets.BaseUniform

/-! Uniform base cost of a finite cover, before estimating its all-hit mass. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

theorem uniform_cover_base_cost (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (R : ι → RegularRecord k q),
        J.card ≤ N →
        (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover) →
        let E := unanimousDates J (fun j => (R j).val.witness)
        let u := Real.exp (-((E.card:ℝ)/k))
        (J.card:ℝ)*(baseBudget u+b₂)+
            (inventoryMass (allHitGoods J (fun j => (R j).val)):ℝ)-e k ≤
          ((∑ j ∈ J, ((finalMenu k q).price (some (R j)) / Fintype.card (Good k q)) : ℚ):ℝ) := by
  obtain ⟨b,hb,HB⟩ := nonunanimous_base_budget_uniform
  let eo (k : ℕ) : ℝ := |(Schedule.opening k:ℝ)-(U+b₂)|
  let ec (k : ℕ) : ℝ := |(Schedule.c k:ℝ)-c|
  let e₀ (k : ℕ) : ℝ := (30:ℝ)/k+2/(k:ℝ)^2
  let e (k : ℕ) : ℝ := (N:ℝ)*(eo k+ec k+|b k|+e₀ k)
  have ho : Tendsto eo atTop (𝓝 0) := by
    have h := (Schedule.tendsto_opening.sub (tendsto_const_nhds (x := U+b₂))).abs
    simpa [eo,opening] using h
  have hc : Tendsto ec atTop (𝓝 0) := by
    simpa [ec,Schedule.c,c] using
      (((Schedule.tendsto_r.const_sub (1:ℝ)).sub (tendsto_const_nhds (x := 1-r))).abs)
  have he₀ : Tendsto e₀ atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [e₀,div_eq_mul_inv,inv_pow] using (h.const_mul (30:ℝ)).add ((h.pow 2).const_mul (2:ℝ))
  refine ⟨e,?_,?_⟩
  · simpa [e] using (((ho.add hc).add hb.abs).add he₀).const_mul (N:ℝ)
  · filter_upwards [HB,Schedule.eventually_slice_parameters] with k KB K q ι J R hN hcover
    obtain ⟨hk,hr,hT⟩ := K
    let E := unanimousDates J (fun j => (R j).val.witness)
    let u := Real.exp (-((E.card:ℝ)/k))
    let t : ℝ := J.card
    have htN : t ≤ N := by
      change (J.card:ℝ) ≤ (N:ℝ)
      exact_mod_cast hN
    have ht₀ : 0 ≤ t := Nat.cast_nonneg _
    have Hp := (Rat.cast_le (K := ℝ)).mpr (one_rival_cover_price_ge hk hr hT J R hcover)
    push_cast at Hp
    push_cast
    have Hbase := KB E
    push_cast at Hbase
    rw [neg_div] at Hbase
    change baseBudget u-(U-c)-b k ≤ _ at Hbase
    have Hos := neg_abs_le ((Schedule.opening k:ℝ)-(U+b₂))
    have Hcs := le_abs_self ((Schedule.c k:ℝ)-c)
    have HbaseLower : baseBudget u+b₂-(eo k+ec k+|b k|+e₀ k) ≤
        (Schedule.opening k:ℝ)-(Schedule.c k:ℝ)+
          (∑ i ∈ univ \ E, ((Schedule.z i:ℝ)+(Schedule.j i:ℝ)))/(k:ℝ) - e₀ k := by
      unfold eo ec
      linarith only [Hbase,Hos,Hcs,le_abs_self (b k)]
    have HbMul := mul_le_mul_of_nonneg_left HbaseLower ht₀
    have Hcmp := mul_le_mul_of_nonneg_right htN (by unfold eo ec e₀; positivity :
      0 ≤ eo k+ec k+|b k|+e₀ k)
    unfold e₀ at HbMul Hcmp
    unfold e
    nlinarith only [Hp,HbMul,Hcmp]

end
end SubadditiveProphet.Budgets
