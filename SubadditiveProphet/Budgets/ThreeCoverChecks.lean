import SubadditiveProphet.Budgets.ThreeCertificateData

/-! Kernel replay of the proposed rectangles, split into independently
checked batches to bound the memory used by closed reductions. -/
namespace SubadditiveProphet.Budgets.ThreeRecords
open Interval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem passes_split {l r : Rectangle.Plan} {accept : Rectangle → Bool}
    {d : ℕ} {R : Rectangle}
    (hl : l.passes accept d R.firstHalf = true)
    (hr : r.passes accept d R.secondHalf = true) :
    (Rectangle.Plan.split l r).passes accept (d+1) R = true :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem cover01_ll :
    (.split (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 0 1).firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover01_lr :
    (.leaf : Rectangle.Plan).passes coverAccept 26 (tile 0 1).firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover01_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 27 (tile 0 1).secondHalf = true := by
  decide +kernel

private theorem cover01 :
    Rectangle.check coverAccept 28 (tile 0 1) = true :=
  (coverPlans 0 1).check_of_passes coverAccept 28 (tile 0 1) (passes_split (passes_split cover01_ll cover01_lr) cover01_r)

private theorem cover02_root :
    (.leaf : Rectangle.Plan).passes coverAccept 28 (tile 0 2) = true := by
  decide +kernel

private theorem cover02 :
    Rectangle.check coverAccept 28 (tile 0 2) = true :=
  (coverPlans 0 2).check_of_passes coverAccept 28 (tile 0 2) cover02_root

private theorem cover03_root :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 28 (tile 0 3) = true := by
  decide +kernel

private theorem cover03 :
    Rectangle.check coverAccept 28 (tile 0 3) = true :=
  (coverPlans 0 3).check_of_passes coverAccept 28 (tile 0 3) cover03_root

private theorem cover10_lllll :
    (.split (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 1 0).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover10_llllr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 1 0).firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover10_lllr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 24 (tile 1 0).firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover10_llr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 25 (tile 1 0).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover10_lr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 1 0).firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover10_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 27 (tile 1 0).secondHalf = true := by
  decide +kernel

private theorem cover10 :
    Rectangle.check coverAccept 28 (tile 1 0) = true :=
  (coverPlans 1 0).check_of_passes coverAccept 28 (tile 1 0) (passes_split (passes_split (passes_split (passes_split (passes_split cover10_lllll cover10_llllr) cover10_lllr) cover10_llr) cover10_lr) cover10_r)

private theorem cover11_lllllllll :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 19 (tile 1 1).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover11_llllllllr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 19 (tile 1 1).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_lllllllr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 20 (tile 1 1).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_llllllr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 21 (tile 1 1).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_lllllr :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 22 (tile 1 1).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_llllr :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 1 1).firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_lllrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 1 1).firstHalf.firstHalf.firstHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover11_lllrr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 1 1).firstHalf.firstHalf.firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_llrl :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 24 (tile 1 1).firstHalf.firstHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover11_llrr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 24 (tile 1 1).firstHalf.firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_lrll :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 24 (tile 1 1).firstHalf.secondHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover11_lrlr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 24 (tile 1 1).firstHalf.secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_lrr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 1).firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_rll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 1).secondHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover11_rlr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 25 (tile 1 1).secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover11_rrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 1).secondHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover11_rrr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 25 (tile 1 1).secondHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover11 :
    Rectangle.check coverAccept 28 (tile 1 1) = true :=
  (coverPlans 1 1).check_of_passes coverAccept 28 (tile 1 1) (passes_split (passes_split (passes_split (passes_split (passes_split (passes_split (passes_split (passes_split (passes_split cover11_lllllllll cover11_llllllllr) cover11_lllllllr) cover11_llllllr) cover11_lllllr) cover11_llllr) (passes_split cover11_lllrl cover11_lllrr)) (passes_split cover11_llrl cover11_llrr)) (passes_split (passes_split cover11_lrll cover11_lrlr) cover11_lrr)) (passes_split (passes_split cover11_rll cover11_rlr) (passes_split cover11_rrl cover11_rrr)))

private theorem cover12_ll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 26 (tile 1 2).firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover12_lr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 26 (tile 1 2).firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover12_rl :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 1 2).secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover12_rr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 26 (tile 1 2).secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover12 :
    Rectangle.check coverAccept 28 (tile 1 2) = true :=
  (coverPlans 1 2).check_of_passes coverAccept 28 (tile 1 2) (passes_split (passes_split cover12_ll cover12_lr) (passes_split cover12_rl cover12_rr))

private theorem cover13_lllll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 1 3).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover13_llllr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 1 3).firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover13_lllr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 24 (tile 1 3).firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover13_llrl :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 24 (tile 1 3).firstHalf.firstHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover13_llrr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 24 (tile 1 3).firstHalf.firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover13_lrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 3).firstHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover13_lrr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 3).firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover13_rll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 3).secondHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover13_rlr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 3).secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover13_rrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 1 3).secondHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover13_rrr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 25 (tile 1 3).secondHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover13 :
    Rectangle.check coverAccept 28 (tile 1 3) = true :=
  (coverPlans 1 3).check_of_passes coverAccept 28 (tile 1 3) (passes_split (passes_split (passes_split (passes_split (passes_split cover13_lllll cover13_llllr) cover13_lllr) (passes_split cover13_llrl cover13_llrr)) (passes_split cover13_lrl cover13_lrr)) (passes_split (passes_split cover13_rll cover13_rlr) (passes_split cover13_rrl cover13_rrr)))

private theorem cover20_ll :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 2 0).firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover20_lr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 2 0).firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover20_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 27 (tile 2 0).secondHalf = true := by
  decide +kernel

private theorem cover20 :
    Rectangle.check coverAccept 28 (tile 2 0) = true :=
  (coverPlans 2 0).check_of_passes coverAccept 28 (tile 2 0) (passes_split (passes_split cover20_ll cover20_lr) cover20_r)

private theorem cover21_lllll :
    (.split (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf))) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 2 1).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover21_llllr :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 2 1).firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover21_lllr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 24 (tile 2 1).firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover21_llr :
    (.split (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf))) (.leaf) : Rectangle.Plan).passes coverAccept 25 (tile 2 1).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover21_lr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 26 (tile 2 1).firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover21_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 27 (tile 2 1).secondHalf = true := by
  decide +kernel

private theorem cover21 :
    Rectangle.check coverAccept 28 (tile 2 1) = true :=
  (coverPlans 2 1).check_of_passes coverAccept 28 (tile 2 1) (passes_split (passes_split (passes_split (passes_split (passes_split cover21_lllll cover21_llllr) cover21_lllr) cover21_llr) cover21_lr) cover21_r)

private theorem cover22_ll :
    (.split (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf))) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 2 2).firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover22_lr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 26 (tile 2 2).firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover22_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 27 (tile 2 2).secondHalf = true := by
  decide +kernel

private theorem cover22 :
    Rectangle.check coverAccept 28 (tile 2 2) = true :=
  (coverPlans 2 2).check_of_passes coverAccept 28 (tile 2 2) (passes_split (passes_split cover22_ll cover22_lr) cover22_r)

private theorem cover23_lllll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 2 3).firstHalf.firstHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover23_llllr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 2 3).firstHalf.firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover23_lllrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 2 3).firstHalf.firstHalf.firstHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem cover23_lllrr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 2 3).firstHalf.firstHalf.firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover23_llr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 25 (tile 2 3).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover23_lrlll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes coverAccept 23 (tile 2 3).firstHalf.secondHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem cover23_lrllr :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes coverAccept 23 (tile 2 3).firstHalf.secondHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover23_lrlr :
    (.leaf : Rectangle.Plan).passes coverAccept 24 (tile 2 3).firstHalf.secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem cover23_lrr :
    (.leaf : Rectangle.Plan).passes coverAccept 25 (tile 2 3).firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem cover23_r :
    (.split (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes coverAccept 27 (tile 2 3).secondHalf = true := by
  decide +kernel

private theorem cover23 :
    Rectangle.check coverAccept 28 (tile 2 3) = true :=
  (coverPlans 2 3).check_of_passes coverAccept 28 (tile 2 3) (passes_split (passes_split (passes_split (passes_split (passes_split cover23_lllll cover23_llllr) (passes_split cover23_lllrl cover23_lllrr)) cover23_llr) (passes_split (passes_split (passes_split cover23_lrlll cover23_lrllr) cover23_lrlr) cover23_lrr)) cover23_r)

private theorem coverCertificate (i : Fin 3) (j : Fin 4) (h : i ≠ 0 ∨ j ≠ 0) :
    Rectangle.check coverAccept 28 (tile i j) = true := by
  fin_cases i <;> fin_cases j
  · exact (h.elim (fun hf => hf rfl) (fun hf => hf rfl)).elim
  · exact cover01
  · exact cover02
  · exact cover03
  · exact cover10
  · exact cover11
  · exact cover12
  · exact cover13
  · exact cover20
  · exact cover21
  · exact cover22
  · exact cover23

theorem cover_shortfall {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1)
    (ho : 1/500 < x ∨ 1/500 < y) :
    ∃ synchronous recover, AdmissibleFlags synchronous recover x y ∧ shortfall synchronous recover x y ≤ -beta :=
  cover_shortfall_of_check 28 coverCertificate hx hy hs ho

end SubadditiveProphet.Budgets.ThreeRecords
