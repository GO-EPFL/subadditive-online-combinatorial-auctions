import SubadditiveProphet.Refined.ThreeCheckedClean
import SubadditiveProphet.Refined.ThreeCheckedSelector
import SubadditiveProphet.Refined.ThreeNominalLimit

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction ThreeScalarReplay
open SubadditiveProphet.Budgets.ThreeSelector (selectorSection)
open SubadditiveProphet.Budgets.ThreeInventory (rivals)
open scoped BigOperators

variable {n m q : ℕ}

theorem stageNominal_eq_nominalStageRebate (i : Fin (n*m)) :
    stageNominal i = nominalStageRebate i := rfl

theorem cleanStageBonus_eq_selectorCredit (plan : CoverPlan (n*m)) (i : Fin (n*m)) :
    cleanStageBonus plan i = stageSelectorCredit plan.triples i := by
  unfold cleanStageBonus stageSelectorCredit
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold stageB stageFactor stageBaseMass smoothBreakpoint
  ring

set_option maxRecDepth 6000 in
theorem planOfRectangle_cleanBonus_zero (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) {i : Fin (n*m)}
    (h : i∈overlapDates W) : cleanStageBonus (planOfRectangle B policy W F) i=0 := by
  classical
  unfold cleanStageBonus
  apply sum_eq_zero
  intro j _
  have hEmpty : selectorSection (planOfRectangle B policy W F).triples j (rivals j).1 (rivals j).2 i=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨t,ht,_⟩ := mem_image.mp hp
    obtain ⟨hT,hI⟩ := mem_filter.mp ht
    rw [planOfRectangle_triples] at hT
    split_ifs at hT
    · have h' : t j ∉ overlapDates W := (ThreeDateCertificate.chosenDates_clean (overlapDates W) (p := t) hT).1 j
      exact h' (hI ▸ h)
    · exact notMem_empty _ hT
  rw [hEmpty,card_empty,Nat.cast_zero,zero_div,mul_zero]

theorem clean_smoothFee_zero (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) {i : Fin (n*m)}
    (hi : i∉overlapDates W) : (planOfRectangle B policy W F).smoothFeeAt W i=0 := by
  classical
  have hClean := clean_of_not_mem_overlapDates W hi
  cases ht : dateShape W i with
  | clean h => simp [CoverPlan.smoothFeeAt,CoverPlan.sharedKind,ht]
  | paired s h => exact (((by decide : ∀ s : Fin 3, (rivals s).1≠(rivals s).2) s) (hClean h.shared)).elim
  | unanimous h => exact ((by decide : (0:Fin 3)≠1) (hClean (h 0 1))).elim

end SubadditiveProphet.Refined.ThreeRecords
