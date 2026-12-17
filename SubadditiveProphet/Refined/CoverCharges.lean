import SubadditiveProphet.Construction.InventoryFiber
import SubadditiveProphet.Refined.HitEvents
import SubadditiveProphet.Refined.Rebates

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (inventoryMass opportunities allHitGoods futureMissGoods predecessors sole)
noncomputable section

/-- A choice of one offered piece, or no piece, at each allocation stage. -/
structure SelectedPieces {k q : ℕ} (R : SalesRecord k q) where
  rival : Fin k → Option (RivalPiece k q)
  admissible : ∀ i p, rival i = some p → p.admissible i (R.witness i)

namespace SelectedPieces
variable {k q : ℕ} {R : SalesRecord k q} (B : SelectedPieces R)

def piece (i : Fin k) : Finset (Good k q) := by
  classical
  exact match B.rival i with
    | none => ∅
    | some p => univ.filter fun x => x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x

theorem realizes {i : Fin k} {p : RivalPiece k q} (h : B.rival i = some p) (x : Good k q) :
    x ∈ B.piece i ↔ x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x := by simp [piece,h]

def chargeAt (i : Fin k) : Finset (Good k q) := (B.piece i \ R.sold i) ∩ futureMissGoods R i

def charged : Finset (Good k q) := univ.biUnion B.chargeAt

theorem unique_hit {i : Fin k} {x : Good k q} (hx : x ∈ B.chargeAt i) : sole R.witness i x := by
  classical
  have hp := (mem_sdiff.mp (mem_inter.mp hx).1).1
  generalize he : B.rival i = opt
  cases opt with
  | none => simp [piece,he] at hp
  | some r =>
    obtain ⟨hcur,hprev,_⟩ := (B.realizes he x).mp hp
    have hfuture := (mem_filter.mp (mem_inter.mp hx).2).2
    intro j
    constructor
    · intro hHit
      rcases lt_trichotomy j i with hl | heq | hh
      · exact (hprev j hl hHit).elim
      · exact heq
      · exact (hfuture j hh hHit).elim
    · rintro rfl
      exact hcur

theorem charged_subset : B.charged ⊆ opportunities R \ univ.biUnion R.sold := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have hhit := B.unique_hit hi
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_slice.mpr ((hhit i).mpr rfl)⟩,?_⟩
  intro h
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  have hji := (hhit j).mp (mem_slice.mp (R.inSlice j hj))
  subst j
  exact (mem_sdiff.mp (mem_inter.mp hi).1).2 hj

theorem mass_charged : inventoryMass B.charged = ∑ i, inventoryMass (B.chargeAt i) := by
  have hdis : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ univ, i ≠ j →
      Disjoint (B.chargeAt i) (B.chargeAt j) := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro x hi hj
    exact hne (((B.unique_hit hj) i).mp (((B.unique_hit hi) i).mpr rfl))
  unfold charged inventoryMass
  rw [card_biUnion hdis,Nat.cast_sum,sum_div]

def slotError (k : ℕ) : ℚ := 32/(k:ℚ)^2 + 2*(1/(k:ℚ)^3)

theorem mass_charged_slot (hR : R.regularFor 4) (i : Fin k) :
    SubadditiveProphet.Schedule.lam i * inventoryMass (B.piece i \ R.sold i) ≤
      inventoryMass (B.chargeAt i) + slotError k := by
  classical
  generalize he : B.rival i = opt
  cases opt with
  | none =>
    simp [piece,he,inventoryMass,chargeAt,slotError]
    positivity
  | some p =>
    obtain ⟨d,hP,hd⟩ := rival_test R.witness p (B.admissible i p he) (B.realizes he)
    have h := Construction.slot_charge_of_slice_test R hR i d hP hd
    norm_num only [Nat.cast_ofNat] at h
    simpa only [chargeAt,slotError] using h

theorem slotCredit_le_charged (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (hR : R.regularFor 4) (i : Fin k) :
    (sliceValue i (R.witness i)).value (R.sold i) / Fintype.card (Good k q) ≤
      inventoryMass (R.sold i) - effectiveRebate i (R.witness i) (B.piece i)/(k:ℚ) +
        inventoryMass (B.chargeAt i) + slotError k := by
  have hm : (0:ℚ) < Fintype.card (Good k q) :=
    Nat.cast_pos.mpr (Construction.inventoryGoods_pos (by omega))
  have hs := Construction.slice_inventoryMass i (R.witness i)
  unfold inventoryMass at hs
  have hl :
      (sliceValue i (R.witness i)).value (R.sold i) ≤
        (R.sold i).card - ((slice (R.witness i) i).card:ℚ) * effectiveRebate i (R.witness i) (B.piece i) +
          SubadditiveProphet.Schedule.lam i * ((B.piece i \ R.sold i).card : ℚ) := by
    generalize h : B.rival i = opt
    cases opt with
    | none =>
      have he : B.piece i = ∅ := by simp [piece,h]
      simp only [he,effectiveRebate_empty i (R.witness i) (Schedule.breakpoint_bounds hk hr i),
        mul_zero,sub_zero,empty_sdiff,card_empty,Nat.cast_zero,add_zero]
      simpa only [inter_eq_left.mpr (R.inSlice i)] using sliceValue_le_card i (R.witness i) (R.sold i)
    | some p =>
      exact sliceValue_le_offered_rebate i (R.witness i)
        ⟨R.witness,p,rfl,B.admissible i p h,B.realizes h⟩ (R.inSlice i)
  have hval := div_le_div_of_nonneg_right hl hm.le
  rw [add_div,sub_div,mul_comm ((slice (R.witness i) i).card:ℚ),mul_div_assoc,hs,mul_one_div,mul_div_assoc] at hval
  have hcharge := B.mass_charged_slot hR i
  unfold inventoryMass at hcharge ⊢
  linarith only [hval,hcharge]

end SelectedPieces

theorem full_inventory_price_ge_charged_budget {ι : Type} {k q : ℕ}
    (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (J : Finset ι) (R : ι → RegularRecord k q) (B : ∀ j, SelectedPieces (R j).val)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover)) :
    (J.card:ℚ)*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods J (fun j => (R j).val)) +
      (∑ j ∈ J, ∑ i, effectiveRebate i ((R j).val.witness i) ((B j).piece i)/(k:ℚ)) -
      (J.card:ℚ)*(32/(k:ℚ)+2/(k:ℚ)^2) -
      inventoryMass (univ.filter fun x => x ∈ allHitGoods J (fun j => (R j).val) ∧ ∃ j ∈ J, x ∈ (B j).charged) ≤
      ∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  have hk₀ : 0 < k := by omega
  let m : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk₀)
  let rebates (j : ι) := ∑ i, effectiveRebate i ((R j).val.witness i) ((B j).piece i)/(k:ℚ)
  let paid (j : ι) := (finalMenu k q).price (some (R j)) / m
  have hPaid (j : ι) (_hj : j ∈ J) : Schedule.openingOnGrid k + rebates j -
      (32/(k:ℚ)+2/(k:ℚ)^2) ≤ paid j +
        inventoryMass (univ.biUnion (R j).val.sold) + inventoryMass ((B j).charged) := by
    have hSlots := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => (B j).slotCredit_le_charged hk hr (R j).property i)
    simp only [sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hSlots
    have hSold : (∑ i, inventoryMass ((R j).val.sold i)) = inventoryMass (univ.biUnion (R j).val.sold) := by
      unfold inventoryMass
      rw [← sum_div, ← Nat.cast_sum, card_biUnion (fun i _ l _ hil => (R j).val.disjoint i l hil)]
    rw [hSold, ← (B j).mass_charged] at hSlots
    change recordCredit (R j).val / m ≤ _ at hSlots
    have hPrice := div_le_div_of_nonneg_right
      (le_max_right 0 (openingPrice k q-recordCredit (R j).val)) hm.le
    change (m*Schedule.openingOnGrid k-recordCredit (R j).val)/m ≤ paid j at hPrice
    rw [sub_div,mul_comm m,mul_div_cancel_right₀ _ hm.ne'] at hPrice
    unfold rebates
    rw [sum_div] at hSlots
    have hErr : (k:ℚ)*SelectedPieces.slotError k = 32/(k:ℚ)+2/(k:ℚ)^2 := by
      have hkNe : (k:ℚ) ≠ 0 := by exact_mod_cast hk₀.ne'
      unfold SelectedPieces.slotError
      field_simp
    rw [hErr] at hSlots
    linarith only [hSlots,hPrice]
  have h := Construction.cover_cost_ge_charged_budget hk₀ J (fun j => (R j).val)
    (fun j => (B j).charged) paid rebates (fun _ => 32/(k:ℚ)+2/(k:ℚ)^2)
    (Schedule.openingOnGrid k) hcover (fun j _ => (B j).charged_subset) hPaid
  simpa only [sum_const,nsmul_eq_mul,rebates,paid] using h

end
end SubadditiveProphet.Refined
