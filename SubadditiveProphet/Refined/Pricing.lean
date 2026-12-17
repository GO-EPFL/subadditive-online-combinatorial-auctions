import SubadditiveProphet.Construction.Capacity
import SubadditiveProphet.Refined.Market

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology

theorem openingOnGrid_tendsto :
    Tendsto (fun k : ℕ => (Schedule.openingOnGrid k : ℝ)) atTop (𝓝 opening) := by
  have hlo : Tendsto (fun k : ℕ => opening - 1/(k:ℝ)) atTop (𝓝 opening) := by
    simpa using (tendsto_const_nhds (x := opening)).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h := Int.lt_floor_add_one (opening * (k:ℝ))
    push_cast [Schedule.openingOnGrid]
    apply (le_div_iff₀ hk').2
    have h' : (1/(k:ℝ)) * k = 1 := one_div_mul_cancel hk'.ne'
    rw [sub_mul, h']
    linarith only [h]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    push_cast [Schedule.openingOnGrid]
    exact (div_le_iff₀ hk').2 (Int.floor_le _)

theorem recordCredit_le_capacity {k q : ℕ} (R : SalesRecord k q) (hk : 0 < k) :
    recordCredit R ≤ Fintype.card (Good k q) * SubadditiveProphet.Schedule.c k := by
  calc
    _ ≤ ∑ i, ((R.sold i).card : ℚ) := by
      apply sum_le_sum
      intro i _
      simpa only [inter_eq_left.mpr (R.inSlice i)] using sliceValue_le_card i (R.witness i) (R.sold i)
    _ ≤ ((Construction.opportunities R).card : ℚ) := by
      exact_mod_cast (Construction.sales_le_opportunities R)
    _ = _ := Construction.opportunities_card_eq R hk

theorem eventually_price_floor :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ SubadditiveProphet.Schedule.c k ≤ Schedule.openingOnGrid k := by
  have hc : Tendsto (fun k => (SubadditiveProphet.Schedule.c k : ℝ)) atTop (𝓝 c) := by
    simpa [SubadditiveProphet.Schedule.c, c] using
      (tendsto_const_nhds (x := (1:ℝ))).sub SubadditiveProphet.Schedule.tendsto_r
  filter_upwards [(openingOnGrid_tendsto.sub hc).eventually_const_lt (sub_pos.mpr opening_gt_capacity),
    eventually_ge_atTop 1] with k h hk
  exact ⟨by omega, Rat.cast_le.mp (sub_pos.mp h).le⟩

theorem regular_online_cap {k q : ℕ} (hk : 0 < k)
    (hP : SubadditiveProphet.Schedule.c k ≤ Schedule.openingOnGrid k)
    (R : RegularRecord k q) (S : Finset (Good k q)) (hS : S ⊆ R.val.leftover) :
    recordCredit R.val + online [rareBuyer (lastValue k q) k hk] S ≤ openingPrice k q := by
  classical
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  have hcredit := (recordCredit_le_capacity R.val hk).trans
    (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _))
  change recordCredit R.val ≤ openingPrice k q at hcredit
  have hv := (finalMenu k q).value_le_piece (some R) hS
  change (lastValue k q).value S ≤ max 0 (openingPrice k q - recordCredit R.val) at hv
  rw [max_eq_right (sub_nonneg.mpr hcredit)] at hv
  rw [online_rareBuyer]
  linarith only [hv]

end SubadditiveProphet.Refined
