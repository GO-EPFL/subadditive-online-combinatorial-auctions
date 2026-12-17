import SubadditiveProphet.Refined.TwoFiniteCover
import SubadditiveProphet.Refined.CoverExtra
import SubadditiveProphet.Refined.GrantAccounting
import SubadditiveProphet.Refined.OutsidePairAccounting

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition
open Construction (inventoryMass allHitGoods)
noncomputable section
variable {k q : ℕ}

def averageComplementaryGain (R : Fin 2 → RegularRecord k q) : ℚ :=
  ∑ j : Fin 2, ∑ i : Fin k, complementaryGain i (twoPaths R j i)
    ((baselinePieces R (chosenSharedDates R) j).piece i) ((R j).val.sold i)/(k:ℚ)

private theorem exactTwoBudgetArith {o a b e rem extra gain paid sync async err rebates : ℚ}
    (price : o + a + b - e - rem + extra + gain ≤ paid)
    (credit : b - sync = rebates)
    (returned : rem ≤ async + sync + err) :
    o + a + rebates - async - (e + err) + gain + extra ≤ paid := by
  linarith only [price,credit,returned]

set_option maxHeartbeats 600000 in
/-- The ordinary chosen two-record rebates and their returns leave room
for both the proportional gain and the wholly unused joint-credit goods. -/
theorem exactTwoBase_add_complementary_le_price (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (B : Fin 2 → Fin k → Finset (Good k q))
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover)) :
    exactTwoBase R + (averageComplementaryGain R:ℝ) + (inventoryMass (unsoldJoint R B):ℝ) ≤
      ((∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q):ℚ):ℝ) := by
  classical
  let S := chosenSharedDates R
  let P := baselinePieces R S
  let gain (j : Fin 2) (i : Fin k) := complementaryGain i (twoPaths R j i) ((P j).piece i) ((R j).val.sold i)/(k:ℚ)
  have hk₀ : 0 < k := by omega
  have h := full_inventory_price_ge_extra_budget hk₀ univ (by simp) R P (unsoldJoint R B) gain hcover
    (fun _ hx j _ => unsoldJoint_unused R S B hx j)
    (fun j _ i => slot_credit_with_complementary_gain hk₀ (R j).val (R j).property (P j) i)
  have hR := returned_mass_upper R S (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2) hk₀
  have hReturn : inventoryMass (chargedReturn univ R P) ≤ asynchronousPrice R + (S.card:ℚ)*(1/(k:ℚ))*synchronousPrice R + 8/k := by
    simp only [chargedReturn,asynchronousPrice,synchronousPrice,div_eq_mul_inv] at hR ⊢
    convert hR using 1
    exact congrArg inventoryMass (Finset.filter_congr_decidable _ _ _)
  have hI := chosen_rebate_identity hk hr R
  have hPiece (j : Fin 2) (i : Fin k) :
      (baselinePieces R (chosenSharedDates R) j).piece i = (P j).piece i := rfl
  simp only [twoPaths,hPiece] at hI
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  have hQ : 2*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods univ (fun j => (R j).val)) +
      ((∑ i ∈ univ \ synchronousDates (twoPaths R), stagePairRebate R ∅ i) +
        ∑ i ∈ synchronousDates (twoPaths R), max 0 (synchronousGain R i))/(k:ℚ) -
      asynchronousPrice R - (72/(k:ℚ)+4/(k:ℚ)^2) + averageComplementaryGain R + inventoryMass (unsoldJoint R B) ≤
      ∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
    change _ - (S.card:ℚ)*(1/(k:ℚ))*synchronousPrice R = _ at hI
    have hResult := exactTwoBudgetArith h hI hReturn
    have hErr : (2:ℚ)*(32/(k:ℚ)+2/(k:ℚ)^2)+8/k = (72/(k:ℚ)+4/(k:ℚ)^2) := by ring
    rw [hErr] at hResult
    exact hResult
  have hReal := (Rat.cast_le (K := ℝ)).mpr hQ
  unfold exactTwoBase
  push_cast at hReal ⊢
  exact hReal

end
end SubadditiveProphet.Refined.TwoBaseline
