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

private theorem arbitrary00_root :
    (.leaf : Rectangle.Plan).passes arbitraryAccept 28 (tile 0 0) = true := by
  decide +kernel

private theorem arbitrary00 :
    Rectangle.check arbitraryAccept 28 (tile 0 0) = true :=
  (arbitraryPlans 0 0).check_of_passes arbitraryAccept 28 (tile 0 0) arbitrary00_root

private theorem arbitrary01_root :
    (.leaf : Rectangle.Plan).passes arbitraryAccept 28 (tile 0 1) = true := by
  decide +kernel

private theorem arbitrary01 :
    Rectangle.check arbitraryAccept 28 (tile 0 1) = true :=
  (arbitraryPlans 0 1).check_of_passes arbitraryAccept 28 (tile 0 1) arbitrary01_root

private theorem arbitrary02_root :
    (.leaf : Rectangle.Plan).passes arbitraryAccept 28 (tile 0 2) = true := by
  decide +kernel

private theorem arbitrary02 :
    Rectangle.check arbitraryAccept 28 (tile 0 2) = true :=
  (arbitraryPlans 0 2).check_of_passes arbitraryAccept 28 (tile 0 2) arbitrary02_root

private theorem arbitrary03_root :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 28 (tile 0 3) = true := by
  decide +kernel

private theorem arbitrary03 :
    Rectangle.check arbitraryAccept 28 (tile 0 3) = true :=
  (arbitraryPlans 0 3).check_of_passes arbitraryAccept 28 (tile 0 3) arbitrary03_root

private theorem arbitrary10_l :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 27 (tile 1 0).firstHalf = true := by
  decide +kernel

private theorem arbitrary10_r :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 27 (tile 1 0).secondHalf = true := by
  decide +kernel

private theorem arbitrary10 :
    Rectangle.check arbitraryAccept 28 (tile 1 0) = true :=
  (arbitraryPlans 1 0).check_of_passes arbitraryAccept 28 (tile 1 0) (passes_split arbitrary10_l arbitrary10_r)

private theorem arbitrary11_lll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 1).firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary11_llr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 1).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary11_lr :
    (.split (.split (.leaf) (.leaf)) (.split (.split (.leaf) (.leaf)) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 26 (tile 1 1).firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary11_rll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 1).secondHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary11_rlr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 1).secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary11_rr :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 26 (tile 1 1).secondHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary11 :
    Rectangle.check arbitraryAccept 28 (tile 1 1) = true :=
  (arbitraryPlans 1 1).check_of_passes arbitraryAccept 28 (tile 1 1) (passes_split (passes_split (passes_split arbitrary11_lll arbitrary11_llr) arbitrary11_lr) (passes_split (passes_split arbitrary11_rll arbitrary11_rlr) arbitrary11_rr))

private theorem arbitrary12_root :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 28 (tile 1 2) = true := by
  decide +kernel

private theorem arbitrary12 :
    Rectangle.check arbitraryAccept 28 (tile 1 2) = true :=
  (arbitraryPlans 1 2).check_of_passes arbitraryAccept 28 (tile 1 2) arbitrary12_root

private theorem arbitrary13_lll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary13_llr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary13_lrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).firstHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary13_lrr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary13_rll :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).secondHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary13_rlr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary13_rrl :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).secondHalf.secondHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary13_rrr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 25 (tile 1 3).secondHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary13 :
    Rectangle.check arbitraryAccept 28 (tile 1 3) = true :=
  (arbitraryPlans 1 3).check_of_passes arbitraryAccept 28 (tile 1 3) (passes_split (passes_split (passes_split arbitrary13_lll arbitrary13_llr) (passes_split arbitrary13_lrl arbitrary13_lrr)) (passes_split (passes_split arbitrary13_rll arbitrary13_rlr) (passes_split arbitrary13_rrl arbitrary13_rrr)))

private theorem arbitrary20_l :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 27 (tile 2 0).firstHalf = true := by
  decide +kernel

private theorem arbitrary20_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes arbitraryAccept 27 (tile 2 0).secondHalf = true := by
  decide +kernel

private theorem arbitrary20 :
    Rectangle.check arbitraryAccept 28 (tile 2 0) = true :=
  (arbitraryPlans 2 0).check_of_passes arbitraryAccept 28 (tile 2 0) (passes_split arbitrary20_l arbitrary20_r)

private theorem arbitrary21_lll :
    (.split (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf))) (.leaf) : Rectangle.Plan).passes arbitraryAccept 25 (tile 2 1).firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary21_llr :
    (.split (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf))) (.leaf) : Rectangle.Plan).passes arbitraryAccept 25 (tile 2 1).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary21_lr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 26 (tile 2 1).firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary21_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes arbitraryAccept 27 (tile 2 1).secondHalf = true := by
  decide +kernel

private theorem arbitrary21 :
    Rectangle.check arbitraryAccept 28 (tile 2 1) = true :=
  (arbitraryPlans 2 1).check_of_passes arbitraryAccept 28 (tile 2 1) (passes_split (passes_split (passes_split arbitrary21_lll arbitrary21_llr) arbitrary21_lr) arbitrary21_r)

private theorem arbitrary22_l :
    (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 27 (tile 2 2).firstHalf = true := by
  decide +kernel

private theorem arbitrary22_r :
    (.split (.leaf) (.leaf) : Rectangle.Plan).passes arbitraryAccept 27 (tile 2 2).secondHalf = true := by
  decide +kernel

private theorem arbitrary22 :
    Rectangle.check arbitraryAccept 28 (tile 2 2) = true :=
  (arbitraryPlans 2 2).check_of_passes arbitraryAccept 28 (tile 2 2) (passes_split arbitrary22_l arbitrary22_r)

private theorem arbitrary23_llll :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 24 (tile 2 3).firstHalf.firstHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary23_lllr :
    (.split (.split (.leaf) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 24 (tile 2 3).firstHalf.firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary23_llr :
    (.split (.split (.leaf) (.leaf)) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 25 (tile 2 3).firstHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary23_lrll :
    (.split (.split (.leaf) (.split (.leaf) (.leaf))) (.split (.leaf) (.leaf)) : Rectangle.Plan).passes arbitraryAccept 24 (tile 2 3).firstHalf.secondHalf.firstHalf.firstHalf = true := by
  decide +kernel

private theorem arbitrary23_lrlr :
    (.leaf : Rectangle.Plan).passes arbitraryAccept 24 (tile 2 3).firstHalf.secondHalf.firstHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary23_lrr :
    (.leaf : Rectangle.Plan).passes arbitraryAccept 25 (tile 2 3).firstHalf.secondHalf.secondHalf = true := by
  decide +kernel

private theorem arbitrary23_r :
    (.split (.split (.split (.split (.leaf) (.leaf)) (.leaf)) (.leaf)) (.leaf) : Rectangle.Plan).passes arbitraryAccept 27 (tile 2 3).secondHalf = true := by
  decide +kernel

private theorem arbitrary23 :
    Rectangle.check arbitraryAccept 28 (tile 2 3) = true :=
  (arbitraryPlans 2 3).check_of_passes arbitraryAccept 28 (tile 2 3) (passes_split (passes_split (passes_split (passes_split arbitrary23_llll arbitrary23_lllr) arbitrary23_llr) (passes_split (passes_split arbitrary23_lrll arbitrary23_lrlr) arbitrary23_lrr)) arbitrary23_r)

private theorem arbitraryCertificate (i : Fin 3) (j : Fin 4) :
    Rectangle.check arbitraryAccept 28 (tile i j) = true := by
  fin_cases i <;> fin_cases j
  · exact arbitrary00
  · exact arbitrary01
  · exact arbitrary02
  · exact arbitrary03
  · exact arbitrary10
  · exact arbitrary11
  · exact arbitrary12
  · exact arbitrary13
  · exact arbitrary20
  · exact arbitrary21
  · exact arbitrary22
  · exact arbitrary23

theorem arbitrary_shortfall {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    shortfall false false x y ≤ 27/10000 := arbitrary_shortfall_of_check 28 arbitraryCertificate hx hy hs

end SubadditiveProphet.Budgets.ThreeRecords
