import SubadditiveProphet.Construction.OneDateMass
import SubadditiveProphet.Construction.MaskedCounts

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset CommonPartition Construction
noncomputable section

/-- The nominal prefix survival, multiplied by one plus the chosen row
mass, lower-bounds the enlarged piece up to its single comparison error. -/
theorem oneDate_mass_lower_nominal {k q : ℕ} (hk : 1 < k) (R : SalesRecord k q)
    (r : Construction.Path k q) (i : Fin k) (D : Finset (Fin k))
    (hcol : r i ≠ R.witness i)
    (hlegal : ∀ j ∈ D, r j ≠ R.witness i ∧ (j < i → r j ≠ R.witness j))
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.oneDate r D) B) :
    (Schedule.w k)^(prefixOneRivalCount R.witness r i)*(1+(D.card:ℚ)/k)-9/(k:ℚ) ≤
      sliceMass i (R.witness i) B := by
  classical
  let m := Fintype.card (Σ l, oneDateLabels R.witness r i l)
  let W : Fin 3 → Construction.Path k q := ![R.witness,r,r]
  let dates : Fin 3 → Finset (Fin k) := ![Iio i,univ,∅]
  have hCount : m ≤ prefixOneRivalCount R.witness r i := by
    unfold m
    simp only [Fintype.card_sigma,Fintype.card_coe]
    change (∑ l, (maskedSliceLabels (univ : Finset (Fin 3)) W dates (R.witness i) l).card) ≤
      maskedTestCount (univ : Finset (Fin 3)) W dates
    rw [← sum_maskedLabels_card]
    exact sum_le_sum fun l _ => card_le_card (maskedSliceLabels_subset _ W dates _ l)
  have hw := Schedule.w_pos hk
  have hw' : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0<k)).le
  have hSurv := pow_le_pow_of_le_one hw.le hw' hCount
  have hPrev := pow_le_pow_of_le_one hw.le hw' (Nat.sub_le m 1)
  have hd : 0 ≤ (D.card:ℚ)/k := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hSurv (show 0 ≤ 1+(D.card:ℚ)/k by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hPrev hd
  have hMass := (abs_le.mp (oneDate_mass_approx R r i D hcol hlegal B hB)).1
  change -(9/(k:ℚ)) ≤ sliceMass i (R.witness i) B -
    ((Schedule.w k)^m+(D.card:ℚ)*(1/(k:ℚ))*(Schedule.w k)^(m-1)) at hMass
  rw [mul_one_div] at hMass
  linarith only [h₁,h₂,hMass]

end
end SubadditiveProphet.Budgets.TwoRecords
