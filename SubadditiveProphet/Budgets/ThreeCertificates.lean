import SubadditiveProphet.Budgets.ThreeArbitraryChecks
import SubadditiveProphet.Budgets.ThreeCoverChecks

namespace SubadditiveProphet.Budgets.ThreeRecords
open Interval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem smallRow0 : (List.finRange 4).all (smallTilePass 0) = true := by
  decide +kernel

private theorem smallRow1 : (List.finRange 4).all (smallTilePass 1) = true := by
  decide +kernel

private theorem smallRow2 : (List.finRange 4).all (smallTilePass 2) = true := by
  decide +kernel

private theorem smallRow3 : (List.finRange 4).all (smallTilePass 3) = true := by
  decide +kernel

private theorem smallRows (i : Fin 4) : (List.finRange 4).all (smallTilePass i) = true := by
  fin_cases i
  · exact smallRow0
  · exact smallRow1
  · exact smallRow2
  · exact smallRow3


private theorem smallCertificate (i j : Fin 4) : smallTilePass i j = true :=
  List.all_eq_true.mp (smallRows i) j (List.mem_finRange j)

theorem small_shortfall {x y : ℝ} (hx : x ∈ Set.Icc 0 (1/500)) (hy : y ∈ Set.Icc 0 (1/500)) :
    shortfall true true x y ≤ -(11/10000)*(x+y) := small_shortfall_of_check smallCertificate hx hy

end SubadditiveProphet.Budgets.ThreeRecords
