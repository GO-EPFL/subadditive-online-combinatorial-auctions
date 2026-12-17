import SubadditiveProphet.Refined.CoverCharges

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (inventoryMass opportunities allHitGoods)

noncomputable section

def chargedReturn {ι : Type} {k q : ℕ} (J : Finset ι) (R : ι → RegularRecord k q)
    (B : ∀ j, SelectedPieces (R j).val) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => x ∈ allHitGoods J (fun j => (R j).val) ∧ ∃ j ∈ J, x ∈ (B j).charged

/-- Local additional savings and wholly unallocated all-hit goods both
increase the two-record price. The latter must avoid the ordinary charges. -/
theorem full_inventory_price_ge_extra_budget {ι : Type} {k q : ℕ} [DecidableEq ι]
    (hk : 0 < k) (J : Finset ι) (hTwo : 2 ≤ J.card)
    (R : ι → RegularRecord k q) (B : ∀ j, SelectedPieces (R j).val)
    (extra : Finset (Good k q)) (gain : ι → Fin k → ℚ)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover))
    (hExtra : ∀ x ∈ extra, ∀ j ∈ J, x ∈ opportunities (R j).val ∧
      x ∉ univ.biUnion (R j).val.sold ∧ x ∉ (B j).charged)
    (hSlot : ∀ j ∈ J, ∀ i,
      (sliceValue i ((R j).val.witness i)).value ((R j).val.sold i) / Fintype.card (Good k q) ≤
        inventoryMass ((R j).val.sold i) -
          effectiveRebate i ((R j).val.witness i) ((B j).piece i)/(k:ℚ) +
          inventoryMass ((B j).chargeAt i) + SelectedPieces.slotError k - gain j i) :
    (J.card:ℚ)*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods J (fun j => (R j).val)) +
      (∑ j ∈ J, ∑ i, effectiveRebate i ((R j).val.witness i) ((B j).piece i)/(k:ℚ)) -
      (J.card:ℚ)*(32/(k:ℚ)+2/(k:ℚ)^2) -
      inventoryMass (chargedReturn J R B) +
      inventoryMass extra + (∑ j ∈ J, ∑ i, gain j i) ≤
      ∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  let m : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk)
  let sold (j : ι) := univ.biUnion (R j).val.sold
  let possible (j : ι) := opportunities (R j).val
  let charge (j : ι) := (B j).charged
  let common := allHitGoods J (fun j => (R j).val)
  let returned := chargedReturn J R B
  let paid (j : ι) := (finalMenu k q).price (some (R j)) / m
  let rebate (j : ι) := ∑ i, effectiveRebate i ((R j).val.witness i) ((B j).piece i)/(k:ℚ)
  have hSold (j : ι) : sold j ⊆ possible j := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,(R j).val.inSlice i hi⟩
  have hCap := total_capacity_with_charges_and_extra univ extra (subset_univ extra) J hTwo possible sold charge
    (fun _ _ => subset_univ _) (fun j _ => hSold j) (fun j _ => (B j).charged_subset)
    (by
      intro x hx
      obtain ⟨j,hj,hr⟩ := mem_biUnion.mp (hcover hx)
      exact ⟨j,hj,(mem_sdiff.mp hr).2⟩) hExtra
  have hReturn : (univ.filter fun x => (∀ j ∈ J, x ∈ possible j) ∧ ∃ j ∈ J, x ∈ charge j) = returned := by
    ext x
    simp [returned,chargedReturn,allHitGoods,possible,charge]
  rw [hReturn] at hCap
  have hCapQ : (∑ j ∈ J, ((sold j).card:ℚ)) + (∑ j ∈ J, ((charge j).card:ℚ)) + (common.card:ℚ) + extra.card ≤
      (∑ j ∈ J, ((possible j).card:ℚ)) + returned.card := by exact_mod_cast hCap
  have hCapM := div_le_div_of_nonneg_right hCapQ hm.le
  simp only [add_div,sum_div] at hCapM
  change (∑ j ∈ J, inventoryMass (sold j)) + (∑ j ∈ J, inventoryMass (charge j)) +
    inventoryMass common + inventoryMass extra ≤ (∑ j ∈ J, inventoryMass (possible j)) + inventoryMass returned at hCapM
  simp only [possible, Construction.opportunities_inventoryMass _ hk, sum_const,nsmul_eq_mul] at hCapM
  have hPaid (j : ι) (hj : j ∈ J) : Schedule.openingOnGrid k + rebate j -
      (32/(k:ℚ)+2/(k:ℚ)^2) + (∑ i, gain j i) ≤
      paid j + inventoryMass (sold j) + inventoryMass (charge j) := by
    have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hSlot j hj i)
    simp only [sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
    have hSoldMass : (∑ i, inventoryMass ((R j).val.sold i)) = inventoryMass (sold j) := by
      unfold sold inventoryMass
      rw [← sum_div, ← Nat.cast_sum, card_biUnion (fun i _ l _ hil => (R j).val.disjoint i l hil)]
    rw [hSoldMass, ← (B j).mass_charged] at h
    change recordCredit (R j).val / m ≤ _ at h
    have hPrice := div_le_div_of_nonneg_right (le_max_right 0 (openingPrice k q-recordCredit (R j).val)) hm.le
    change (m*Schedule.openingOnGrid k-recordCredit (R j).val)/m ≤ paid j at hPrice
    rw [sub_div,mul_comm m,mul_div_cancel_right₀ _ hm.ne'] at hPrice
    have hErr : (k:ℚ)*SelectedPieces.slotError k = 32/(k:ℚ)+2/(k:ℚ)^2 := by
      have hkNe : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      unfold SelectedPieces.slotError
      field_simp
    unfold rebate
    rw [sum_div,hErr] at h
    change _ ≤ paid j + inventoryMass (sold j) + inventoryMass (B j).charged
    linarith only [h,hPrice]
  have hSum := sum_le_sum hPaid
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hSum
  change _ + inventoryMass common + (∑ j ∈ J, rebate j) - _ - inventoryMass returned +
    inventoryMass extra + (∑ j ∈ J, ∑ i, gain j i) ≤ ∑ j ∈ J, paid j
  linarith only [hSum,hCapM]

end
end SubadditiveProphet.Refined
