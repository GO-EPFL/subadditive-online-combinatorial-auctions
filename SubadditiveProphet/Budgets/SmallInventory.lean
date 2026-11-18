import SubadditiveProphet.Budgets.ManyRecords
import SubadditiveProphet.Construction.InventoryCharges

/-! The whole-inventory piece and a cover by a single record. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction Interval
noncomputable section

theorem opening_gt_final_budget : G+3*b₂ < opening := by
  have h := (u_in.sub (g_in.add (Box.contains_pt (2*8703/10^8)))).pos (by decide +kernel)
  unfold opening b₂
  push_cast at h
  linarith

theorem eventual_single_piece_budget :
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (p : Option (RegularRecord k q)),
      (univ : Finset (Good k q)) ⊆ (finalMenu k q).piece p →
      G+3*b₂ ≤ (((finalMenu k q).price p / Fintype.card (Good k q) : ℚ) : ℝ) := by
  have h := Schedule.tendsto_opening.eventually_const_lt opening_gt_final_budget
  filter_upwards [h,eventually_ge_atTop 1] with k hk hk' q p hC
  have hM : (0:ℚ) < Fintype.card (Good k q) := by exact_mod_cast inventoryGoods_pos (q := q) hk'
  have he : openingPrice k q / Fintype.card (Good k q) = Schedule.opening k := by
    unfold openingPrice
    rw [mul_comm,mul_div_cancel_right₀ _ hM.ne']
  have hp : Schedule.opening k ≤ (finalMenu k q).price p / Fintype.card (Good k q) := by
    rw [full_inventory_single_piece_price p hC,← he]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hM.le
  exact hk.le.trans (Rat.cast_le.2 hp)

end
end SubadditiveProphet.Budgets
