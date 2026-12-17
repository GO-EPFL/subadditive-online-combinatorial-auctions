import SubadditiveProphet.Refined.TwoReturns

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset CommonPartition
open Construction (inventoryMass overlapTestCount allHitGoods)
open SubadditiveProphet.Schedule (w)

noncomputable section

variable {k q : ℕ}

def stagePairRebate (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (i : Fin k) : ℚ :=
  ∑ j, effectiveRebate i (twoPaths R j i) ((baselinePieces R S j).piece i)

def synchronousPrice (R : Fin 2 → RegularRecord k q) : ℚ :=
  (w k)^(overlapTestCount univ (twoPaths R)-1)

def asynchronousPrice (R : Fin 2 → RegularRecord k q) : ℚ :=
  ((cleanEarlyDates (twoPaths R)).card:ℚ)^2*(1/(k:ℚ))^2*(w k)^(overlapTestCount univ (twoPaths R)-2)

def synchronousGain (R : Fin 2 → RegularRecord k q) (i : Fin k) : ℚ :=
  stagePairRebate R (synchronousDates (twoPaths R)) i-synchronousPrice R

def chosenSharedDates (R : Fin 2 → RegularRecord k q) : Finset (Fin k) :=
  (synchronousDates (twoPaths R)).filter fun i => 0 ≤ synchronousGain R i

private theorem subtract_return {base price async sync returned t s : ℚ}
    (h : base - 2*(32*t+2*s) - returned ≤ price)
    (hReturn : returned ≤ async + sync + 8*t) :
    base - async - sync - (72*t+4*s) ≤ price := by linarith only [h,hReturn]

set_option maxHeartbeats 1200000 in
theorem finite_cover_lower_of_choices (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (hS : S ⊆ synchronousDates (twoPaths R))
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover)) :
    2*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods univ (fun j => (R j).val)) +
      (∑ j : Fin 2, ∑ i, effectiveRebate i (twoPaths R j i) ((baselinePieces R S j).piece i)/(k:ℚ)) -
      asynchronousPrice R - (S.card:ℚ)*(1/(k:ℚ))*synchronousPrice R -
      (72/(k:ℚ)+4/(k:ℚ)^2) ≤
      ∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  have hReturn := returned_mass_upper R S (fun i hi => (mem_filter.mp (hS hi)).2) (by omega)
  have h := full_inventory_price_ge_charged_budget hk hr univ R (baselinePieces R S) hcover
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  simp only [twoPaths] at h ⊢
  simp only [asynchronousPrice,synchronousPrice] at ⊢
  simp only [div_eq_mul_inv] at h hReturn ⊢
  refine subtract_return h ?_
  convert hReturn using 1
  exact congrArg inventoryMass (Finset.filter_congr_decidable _ _ _)

theorem stagePairRebate_of_distinct (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (i : Fin k) (hi : i ∉ synchronousDates (twoPaths R)) :
    stagePairRebate R S i = stagePairRebate R ∅ i := by
  unfold stagePairRebate
  apply sum_congr rfl
  intro j _
  have hj : twoPaths R j.rev i ≠ twoPaths R j i := fun h => hi ((reverse_eq_iff j i).mp h)
  simp [SelectedPieces.piece,baselinePieces,baselineRival,hj]

theorem stagePairRebate_of_selected (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (i : Fin k) (hi : i ∈ synchronousDates (twoPaths R)) (hSel : i ∈ S) :
    stagePairRebate R S i = stagePairRebate R (synchronousDates (twoPaths R)) i := by
  unfold stagePairRebate
  apply sum_congr rfl
  intro j _
  have hj : twoPaths R j.rev i = twoPaths R j i := (reverse_eq_iff j i).mpr hi
  simp [SelectedPieces.piece,baselinePieces,baselineRival,hj,hi,hSel]

theorem stagePairRebate_of_omitted (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (i : Fin k) (hi : i ∈ synchronousDates (twoPaths R)) (hSel : i ∉ S) :
    stagePairRebate R S i = 0 := by
  unfold stagePairRebate
  apply sum_eq_zero
  intro j _
  have hj : twoPaths R j.rev i = twoPaths R j i := (reverse_eq_iff j i).mpr hi
  have hEmpty : (baselinePieces R S j).piece i = ∅ := by
    simp [SelectedPieces.piece,baselinePieces,baselineRival,hj,hSel]
  rw [hEmpty]
  exact effectiveRebate_empty i _ (Schedule.breakpoint_bounds hk hr i)

theorem stagePairRebate_net (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) :
    (∑ i, stagePairRebate R (chosenSharedDates R) i) -
      ((chosenSharedDates R).card:ℚ)*synchronousPrice R =
      (∑ i ∈ univ \ synchronousDates (twoPaths R), stagePairRebate R ∅ i) +
      ∑ i ∈ synchronousDates (twoPaths R), max 0 (synchronousGain R i) := by
  classical
  let E := synchronousDates (twoPaths R)
  let S := chosenSharedDates R
  have hSum : (∑ i : Fin k, if i ∈ S then synchronousPrice R else 0) =
      (S.card:ℚ)*synchronousPrice R := by simp [sum_ite_mem,nsmul_eq_mul]
  rw [← hSum, ← sum_sub_distrib]
  rw [← Finset.sum_sdiff (f := fun i => stagePairRebate R S i -
    (if i ∈ S then synchronousPrice R else 0)) (subset_univ E)]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    have hnS : i ∉ S := fun h => hn (mem_filter.mp h).1
    rw [if_neg hnS, sub_zero]
    exact stagePairRebate_of_distinct R S i hn
  · apply sum_congr rfl
    intro i hi
    by_cases h : 0 ≤ synchronousGain R i
    · have hiS : i ∈ S := mem_filter.mpr ⟨hi,h⟩
      rw [if_pos hiS,stagePairRebate_of_selected R S i hi hiS,max_eq_right h]
      rfl
    · have hiS : i ∉ S := fun hh => h (mem_filter.mp hh).2
      rw [if_neg hiS,sub_zero,stagePairRebate_of_omitted hk hr R S i hi hiS,max_eq_left (le_of_not_ge h)]


/-- Normalize the selected shared-date rebates to their positive-part gains.
This identity also preserves any extra credit added to the cover calculation. -/
theorem chosen_rebate_identity (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) :
    (∑ j : Fin 2, ∑ i, effectiveRebate i (twoPaths R j i)
      ((baselinePieces R (chosenSharedDates R) j).piece i)/(k:ℚ)) -
      ((chosenSharedDates R).card:ℚ)*(1/(k:ℚ))*synchronousPrice R =
    ((∑ i ∈ univ \ synchronousDates (twoPaths R), stagePairRebate R ∅ i) +
      ∑ i ∈ synchronousDates (twoPaths R), max 0 (synchronousGain R i))/(k:ℚ) := by
  let S := chosenSharedDates R
  have hSwap : (∑ j : Fin 2, ∑ i, effectiveRebate i (twoPaths R j i)
        ((baselinePieces R S j).piece i)/(k:ℚ)) = (∑ i, stagePairRebate R S i)/(k:ℚ) := by
    rw [sum_comm]
    simp only [stagePairRebate, sum_div]
  rw [hSwap,← stagePairRebate_net hk hr R,sub_div]
  congr 1
  ring

/-- The two-record baseline with deterministic optimal choices of which
coincident-date rebates to charge. The common return is paid only once. -/
theorem finite_cover_lower (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover)) :
    2*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods univ (fun j => (R j).val)) +
      ((∑ i ∈ univ \ synchronousDates (twoPaths R), stagePairRebate R ∅ i) +
        (∑ i ∈ synchronousDates (twoPaths R), max 0 (synchronousGain R i)))/(k:ℚ) -
      asynchronousPrice R - (72/(k:ℚ)+4/(k:ℚ)^2) ≤
      ∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  let S := chosenSharedDates R
  have h := finite_cover_lower_of_choices hk hr R S (filter_subset _ _) hcover
  have hSwap : (∑ j : Fin 2, ∑ i, effectiveRebate i (twoPaths R j i)
        ((baselinePieces R S j).piece i)/(k:ℚ)) = (∑ i, stagePairRebate R S i)/(k:ℚ) := by
    rw [sum_comm]
    simp only [stagePairRebate, sum_div]
  rw [hSwap] at h
  have hn := congrArg (fun x : ℚ => x/k) (stagePairRebate_net hk hr R)
  rw [sub_div, show ((S.card:ℚ)*synchronousPrice R)/(k:ℚ) =
    (S.card:ℚ)*(1/(k:ℚ))*synchronousPrice R by ring] at hn
  linarith only [h,hn]

def exactTwoBase (R : Fin 2 → RegularRecord k q) : ℝ :=
  2*((Schedule.openingOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ)) +
  (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) +
  ((∑ i ∈ univ \ synchronousDates (twoPaths R), (stagePairRebate R ∅ i:ℝ)) +
    ∑ i ∈ synchronousDates (twoPaths R), max 0 (synchronousGain R i:ℝ))/(k:ℝ) -
  (asynchronousPrice R:ℝ) - (72/(k:ℝ)+4/(k:ℝ)^2)

theorem exactTwoBase_le_price (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover)) :
    exactTwoBase R ≤ ((∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q):ℚ):ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (finite_cover_lower hk hr R hcover)
  unfold exactTwoBase
  push_cast at h ⊢
  exact h

end

end SubadditiveProphet.Refined.TwoBaseline
