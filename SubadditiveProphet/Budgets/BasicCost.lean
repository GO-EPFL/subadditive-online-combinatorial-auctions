import SubadditiveProphet.Budgets.BasicChoices
import SubadditiveProphet.Budgets.BaseRebate
import SubadditiveProphet.Budgets.BaseUniform

/-! The base-cost comparison for arbitrary subfamilies, used by deletion. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

variable {ι : Type} {k q : ℕ}

theorem best_rebate_nonneg (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) :
    0 ≤ bestBasicRebate J R j i := by
  unfold bestBasicRebate
  apply le_max'
  unfold basicOptions
  exact mem_insert_self _ _

theorem best_rebate_ge_base {k q : ℕ} (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (J : Finset ι) (R : ι → RegularRecord k q)
    (j : ι) (i : Fin k)
    (hi : i ∉ unanimousDates J (fun j => (R j).val.witness)) :
    Schedule.z i+Schedule.j i-12/(k:ℚ) ≤ bestBasicRebate J R j i := by
  classical
  let W := fun j => (R j).val.witness
  have hExist : ∃ l ∈ J, W l i ≠ W j i := by
    by_contra h
    have he (l) (hl : l ∈ J) : W l i = W j i := by
      by_contra hn
      exact h ⟨l,hl,hn⟩
    apply hi
    exact mem_filter.mpr ⟨mem_univ _,fun a ha b hb => (he a ha).trans (he b hb).symm⟩
  obtain ⟨l,hl,hne⟩ := hExist
  let p := RivalPiece.one (W l)
  have hBase := one_rival_base_rebate hk hr hT (R j).val (W l) i hne
    (basicPiece (R j).val i p) (basicPiece_realizes (R j).val i p)
  apply hBase.trans
  unfold bestBasicRebate basicOptions
  apply le_max'
  exact mem_insert_of_mem <| mem_union_left _ (mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hne⟩,rfl⟩)

theorem average_basic_ge_nonunanimous {k q : ℕ} (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (J : Finset ι) (R : ι → RegularRecord k q)
    (j : ι) :
    let E := unanimousDates J (fun j => (R j).val.witness)
    (∑ i ∈ univ \ E, (Schedule.z i+Schedule.j i))/(k:ℚ)-12/(k:ℚ) ≤ averageBasicRebate J R j := by
  classical
  let E := unanimousDates J (fun j => (R j).val.witness)
  have hk' : 0 < (k:ℚ) := by positivity
  have hSum : (∑ i : Fin k, if i ∈ univ \ E then Schedule.z i+Schedule.j i-12/(k:ℚ) else 0) ≤
      ∑ i, bestBasicRebate J R j i := by
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ E
    · rw [if_neg (fun h => (Finset.mem_sdiff.mp h).2 hi)]
      exact best_rebate_nonneg J R j i
    · rw [if_pos (Finset.mem_sdiff.mpr ⟨mem_univ _,hi⟩)]
      exact best_rebate_ge_base hk hr hT J R j i hi
  rw [← sum_filter] at hSum
  have hf : (univ.filter fun i => i ∈ univ \ E) = univ \ E := by
    ext i
    simp
  rw [hf,sum_sub_distrib,sum_const,nsmul_eq_mul] at hSum
  have hc : ((univ \ E).card : ℚ) ≤ (k:ℚ) := by
    exact_mod_cast (show (univ \ E).card ≤ k from by simpa using card_le_univ (univ \ E))
  have hErr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 12/(k:ℚ))) hk'.le
  have he : (k:ℚ)*(12/(k:ℚ))/(k:ℚ) = 12/(k:ℚ) := by field_simp
  rw [he] at hErr
  have hs := div_le_div_of_nonneg_right hSum hk'.le
  rw [sub_div] at hs
  change _ ≤ (∑ i, bestBasicRebate J R j i)/(k:ℚ)
  linarith only [hs,hErr]

/-- A base lower bound for the ordinary budget, valid for every subfamily
regardless of whether that subfamily covers the whole inventory. -/
theorem uniform_basic_base_budget (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) [DecidableEq ι]
        (ambient J : Finset ι) (R : ι → RegularRecord k q) (hk : 0 < k),
        J ⊆ ambient → J.card ≤ N →
        let W := fun j => (R j).val.witness
        let u := Real.exp (-((unanimousDates J W).card:ℝ)/(k:ℝ))
        (J.card:ℝ)*baseBudget u+(inventoryMass (jointHitGoods J W):ℝ)-e k ≤
          (basicBudget hk ambient R J : ℝ) := by
  obtain ⟨b,hb,HB⟩ := nonunanimous_base_budget_uniform
  let eo (k : ℕ) : ℝ := |(Schedule.opening k:ℝ)-(U+b₂)|
  let ec (k : ℕ) : ℝ := |(Schedule.c k:ℝ)-c|
  let e (k : ℕ) := (N:ℝ)*(eo k+ec k+|b k|+(12:ℝ)/k)
  have ho : Tendsto eo atTop (𝓝 0) := by
    simpa [eo,opening] using (Schedule.tendsto_opening.sub (tendsto_const_nhds (x := U+b₂))).abs
  have hc : Tendsto ec atTop (𝓝 0) := by
    simpa [ec,Schedule.c,c] using
      (((Schedule.tendsto_r.const_sub (1:ℝ)).sub (tendsto_const_nhds (x := 1-r))).abs)
  have he₀ : Tendsto (fun k : ℕ => (12:ℝ)/k) atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv] using h.const_mul (12:ℝ)
  refine ⟨e,?_,?_⟩
  · simpa [e] using (((ho.add hc).add hb.abs).add he₀).const_mul (N:ℝ)
  · filter_upwards [HB,Schedule.eventually_slice_parameters] with k KB K q ι hι ambient J R hk₀ hA hN
    obtain ⟨hk,hr,hT⟩ := K
    let W := fun j => (R j).val.witness
    let E := unanimousDates J W
    let u := Real.exp (-((E.card:ℝ)/k))
    let t : ℝ := J.card
    let csum : ℝ := (∑ i ∈ univ \ E, ((Schedule.z i:ℝ)+(Schedule.j i:ℝ)))/(k:ℝ)
    have htN : t ≤ N := by change (J.card:ℝ) ≤ (N:ℝ); exact_mod_cast hN
    have ht₀ : 0 ≤ t := Nat.cast_nonneg _
    have hAvg (j : ι) (_ : j ∈ J) : csum-(12:ℝ)/k ≤ (averageBasicRebate J R j:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr (average_basic_ge_nonunanimous hk hr hT J R j)
      push_cast at h
      exact h
    have hTotal := sum_le_sum hAvg
    rw [sum_const,nsmul_eq_mul] at hTotal
    have Hbase := KB E
    push_cast at Hbase
    rw [neg_div] at Hbase
    change baseBudget u-(U-c)-b k ≤ csum at Hbase
    have Hos := neg_abs_le ((Schedule.opening k:ℝ)-(U+b₂))
    have Hcs := le_abs_self ((Schedule.c k:ℝ)-c)
    have HbaseLower : baseBudget u-(eo k+ec k+|b k|+(12:ℝ)/k) ≤
        (Schedule.opening k:ℝ)-b₂-(Schedule.c k:ℝ)+csum-(12:ℝ)/k := by
      unfold eo ec
      linarith only [Hbase,Hos,Hcs,le_abs_self (b k)]
    have HbMul := mul_le_mul_of_nonneg_left HbaseLower ht₀
    have Hcmp := mul_le_mul_of_nonneg_right htN
      (by unfold eo ec; positivity : 0 ≤ eo k+ec k+|b k|+(12:ℝ)/k)
    unfold basicBudget deletionBudget
    rw [wholeHitProbability_inventory hk₀ ambient J W hA]
    push_cast
    rw [neg_div]
    change t*baseBudget u+_ - e k ≤ _
    unfold e
    unfold b₂ at HbMul
    nlinarith only [hTotal,HbMul,Hcmp]

end
end SubadditiveProphet.Budgets
