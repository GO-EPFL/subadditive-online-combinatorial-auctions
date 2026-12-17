import SubadditiveProphet.Budgets.BaseRebate
import SubadditiveProphet.Refined.Rebates

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (inventoryMass allHitGoods allHitReturned InventoryPieces RealizesInventoryPiece opportunities)
open Budgets (unanimousDates)

private theorem is_old_regular {k q : ℕ} (R : RegularRecord k q) : R.val.regular := by
  intro J hJ hW
  exact R.property J (by omega) hW

theorem one_rival_cover_price_ge {ι : Type} {k q : ℕ} (hk : 1 < k)
    (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (J : Finset ι) (R : ι → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover)) :
    let E := unanimousDates J (fun j => (R j).val.witness)
    ((J.card:ℚ) * (Schedule.openingOnGrid k - SubadditiveProphet.Schedule.c k)) +
        inventoryMass (allHitGoods J (fun j => (R j).val)) +
        (J.card:ℚ)*((∑ i ∈ univ \ E, Schedule.firstBasicRebate i)/(k:ℚ)) -
        (J.card:ℚ)*(30/(k:ℚ)+2/(k:ℚ)^2) ≤
      ∑ j ∈ J, ((finalMenu k q).price (some (R j)) / Fintype.card (Good k q)) := by
  classical
  let W (j : ι) := (R j).val.witness
  let E := unanimousDates J W
  let eligible (j : ι) (i : Fin k) := ∃ l ∈ J, W l i ≠ W j i
  let ps (j : ι) (i : Fin k) : Option (Construction.RivalPiece k q) :=
    if h : eligible j i then some (.one (W (Classical.choose h))) else none
  have hp (j : ι) (i : Fin k) (p : Construction.RivalPiece k q) (h : ps j i = some p) :
      p.admissible i ((R j).val.witness i) := by
    by_cases hj : eligible j i
    · have h' : .one (W (Classical.choose hj)) = p := Option.some.inj (by simpa only [ps,dif_pos hj] using h)
      rw [← h']
      exact (Classical.choose_spec hj).2
    · simp [ps,hj] at h
  let B (j : ι) := InventoryPieces.ofRivals (R j).val (ps j) (hp j)
  have hpiece (j : ι) (i : Fin k) :
      (B j).piece i = ∅ ∨ ∃ l ∈ J, W l i ≠ W j i ∧
        RealizesInventoryPiece (R j).val i (.one (W l)) ((B j).piece i) := by
    by_cases hj : eligible j i
    · exact Or.inr ⟨Classical.choose hj,(Classical.choose_spec hj).1,(Classical.choose_spec hj).2,
        fun _ => by simp [B,InventoryPieces.ofRivals,ps,hj]⟩
    · exact Or.inl (by simp [B,InventoryPieces.ofRivals,ps,hj])
  have hNo : allHitReturned J (fun j => (R j).val) B = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have h := (mem_filter.mp hx).2
    obtain ⟨j,_,hxj⟩ := h.2
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hxj
    have hm := (mem_sdiff.mp (mem_filter.mp hxi).1).1
    rcases hpiece j i with he | ⟨l,hl,_,hP⟩
    · simp [he] at hm
    · have hmiss := ((hP x).mp hm).2.2
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp (h.1 l hl)
      exact hmiss d (mem_slice.mp hd)
  have hE (j : ι) (hj : j ∈ J) (i : Fin k) : eligible j i ↔ i ∉ E := by
    constructor
    · rintro ⟨l,hl,hEq⟩ he
      exact hEq ((mem_filter.mp he).2 l hl j hj)
    · intro he
      by_contra h'
      have hSame (l : ι) (hl : l ∈ J) : W l i = W j i := by
        by_contra hn
        exact h' ⟨l,hl,hn⟩
      apply he
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro a ha b hb
      exact (hSame a ha).trans (hSame b hb).symm
  have hRate (j : ι) (hj : j ∈ J) :
      (∑ i ∈ univ \ E, Schedule.firstBasicRebate i)/(k:ℚ)-12/(k:ℚ) ≤
        (∑ i, (effectiveRebate i (W j i) ((B j).piece i)/(k:ℚ))) := by
    have hk' : 0 < (k:ℚ) := by positivity
    have hSum : (∑ i : Fin k, ((if i ∈ univ \ E then Schedule.firstBasicRebate i-12/(k:ℚ) else 0)/(k:ℚ))) ≤
        ∑ i, (effectiveRebate i (W j i) ((B j).piece i)/(k:ℚ)) := by
      apply sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ hk'.le
      by_cases hi : i ∈ E
      · have hn : ¬ eligible j i := fun hd => (hE j hj i).mp hd hi
        have he : (B j).piece i = ∅ := by simp [B,InventoryPieces.ofRivals,ps,hn]
        simp [he,effectiveRebate_empty i (W j i) (Schedule.breakpoint_bounds hk hr i),hi]
      · have hel := (hE j hj i).mpr hi
        rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,hi⟩)]
        have h := Budgets.one_rival_sliceMass_ge hk (R j).val (W (Classical.choose hel)) i
          (Classical.choose_spec hel).2 ((B j).piece i)
          (fun _ => by simp [B,InventoryPieces.ofRivals,ps,hel])
        exact firstBasicRebate_le_effective i (W j i) ((B j).piece i) (by positivity)
          (Schedule.breakpoint_bounds hk hr i) (Schedule.a_le_breakpoint hk i) h
    rw [← sum_div,← sum_filter] at hSum
    have hf : (univ.filter fun i => i ∈ univ \ E) = univ \ E := by ext i; simp
    rw [hf,sum_sub_distrib,sub_div,sum_const,nsmul_eq_mul] at hSum
    have hc : ((univ \ E).card : ℚ) ≤ (k:ℚ) := by
      exact_mod_cast (show (univ \ E).card ≤ k from by simpa using card_le_univ (univ \ E))
    have hErr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 12/(k:ℚ))) hk'.le
    have he : (k:ℚ)*(12/(k:ℚ))/(k:ℚ) = 12/(k:ℚ) := by field_simp
    rw [he] at hErr
    linarith only [hSum,hErr]
  let m : ℚ := Fintype.card (Good k q)
  have hk₀ : 0 < k := by omega
  have hm : 0 < m := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk₀)
  let rebates (j : ι) := ∑ i, effectiveRebate i (W j i) ((B j).piece i) / (k:ℚ)
  let oldError : ℚ := 18/(k:ℚ)^2 + 2*(1/(k:ℚ)^3)
  have hSlot (j : ι) (i : Fin k) :
      (sliceValue i (W j i)).value ((R j).val.sold i) / m ≤
        inventoryMass ((R j).val.sold i) - effectiveRebate i (W j i) ((B j).piece i)/(k:ℚ) +
        inventoryMass ((B j).chargeAt i) + oldError := by
    have hCharge := Construction.slot_charge_of_rival_piece
      (⟨(R j).val,is_old_regular (R j)⟩ : Construction.RegularRecord k q) (B j) i
      (InventoryPieces.ofRivals_spec (R j).val (ps j) (hp j) i)
    have hLocal : (sliceValue i (W j i)).value ((R j).val.sold i) ≤
        ((R j).val.sold i).card - ((slice (W j i) i).card : ℚ)*effectiveRebate i (W j i) ((B j).piece i) +
          SubadditiveProphet.Schedule.lam i * (((B j).piece i \ (R j).val.sold i).card : ℚ) := by
      rcases hpiece j i with he | ⟨l,_,hl,hR⟩
      · simp only [he,effectiveRebate_empty i (W j i) (Schedule.breakpoint_bounds hk hr i),
          mul_zero,sub_zero,empty_sdiff,card_empty,Nat.cast_zero,add_zero]
        have hsub : (R j).val.sold i ⊆ slice (W j i) i := (R j).val.inSlice i
        simpa only [inter_eq_left.mpr hsub] using sliceValue_le_card i (W j i) ((R j).val.sold i)
      · exact sliceValue_le_offered_rebate i (W j i)
          ⟨W j, .one (W l), rfl, hl, hR⟩ ((R j).val.inSlice i)
    have h := div_le_div_of_nonneg_right hLocal hm.le
    have hs := Construction.slice_inventoryMass i (W j i)
    unfold inventoryMass at hs
    rw [add_div,sub_div,mul_comm ((slice (W j i) i).card : ℚ),mul_div_assoc,hs,mul_one_div,mul_div_assoc] at h
    change SubadditiveProphet.Schedule.lam i * inventoryMass ((B j).piece i \ (R j).val.sold i) ≤
      inventoryMass ((B j).chargeAt i) + oldError at hCharge
    unfold inventoryMass at hCharge ⊢
    linarith only [h,hCharge]
  let paid (j : ι) := (finalMenu k q).price (some (R j)) / m
  have hPaid (j : ι) (hj : j ∈ J) : Schedule.openingOnGrid k + rebates j -
      k*oldError ≤ paid j + inventoryMass (univ.biUnion (R j).val.sold) + inventoryMass ((B j).charged) := by
    have hSlots := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hSlot j i)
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
    linarith only [hSlots,hPrice]
  have hBudget := Construction.cover_cost_ge_charged_budget hk₀ J (fun j => (R j).val)
    (fun j => (B j).charged) paid rebates (fun _ => k*oldError) (Schedule.openingOnGrid k) hcover
    (fun j _ => (B j).charged_subset) hPaid
  have hReturn : (univ.filter fun x => x ∈ allHitGoods J (fun j => (R j).val) ∧
      ∃ j ∈ J, x ∈ (B j).charged) = allHitReturned J (fun j => (R j).val) B := by
    ext x
    simp [Construction.allHitGoods, Construction.allHitReturned]
  rw [hReturn,hNo] at hBudget
  have hErr : (k:ℚ)*oldError = 18/(k:ℚ)+2/(k:ℚ)^2 := by
    have hkNe : (k:ℚ) ≠ 0 := by exact_mod_cast hk₀.ne'
    unfold oldError
    field_simp
  have hTotal := sum_le_sum hRate
  rw [sum_const,nsmul_eq_mul,mul_sub] at hTotal
  change _ + _ + (J.card:ℚ) * ((∑ i ∈ univ \ E, Schedule.firstBasicRebate i)/(k:ℚ)) - _ ≤ _
  unfold rebates at hBudget
  simp only [sum_const,nsmul_eq_mul,hErr] at hBudget
  rw [show inventoryMass (∅ : Finset (Good k q)) = 0 by simp [inventoryMass],sub_zero] at hBudget
  rw [show (J.card:ℚ)*(30/(k:ℚ)+2/(k:ℚ)^2) =
    (J.card:ℚ)*(18/(k:ℚ)+2/(k:ℚ)^2)+(J.card:ℚ)*(12/(k:ℚ)) by ring]
  linarith only [hBudget,hTotal]

end SubadditiveProphet.Refined
