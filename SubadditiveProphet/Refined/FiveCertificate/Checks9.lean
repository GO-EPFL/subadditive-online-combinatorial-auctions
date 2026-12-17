import SubadditiveProphet.Refined.FiveCertificate.Checks7

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval

set_option Elab.async false

private noncomputable def checkedFiveShard36Tree : BoxTree 4 GridAxes := (.split 2 (.split 0 (.split 1 (.leaf (gridStamp 130000000 195000000 500000000 750000000 0 500000000 0 1000000000)) (.leaf (gridStamp 130000000 195000000 750000000 1000000000 0 500000000 0 1000000000))) (.leaf (gridStamp 195000000 260000000 500000000 1000000000 0 500000000 0 1000000000))) (.split 0 (.split 1 (.leaf (gridStamp 130000000 195000000 500000000 750000000 500000000 1000000000 0 1000000000)) (.leaf (gridStamp 130000000 195000000 750000000 1000000000 500000000 1000000000 0 1000000000))) (.split 1 (.leaf (gridStamp 195000000 260000000 500000000 750000000 500000000 1000000000 0 1000000000)) (.leaf (gridStamp 195000000 260000000 750000000 1000000000 500000000 1000000000 0 1000000000)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checkedFiveShard36Check : algebraCheckTree checkedFiveShard36Tree (gridChild [(0,true), (1,true)]) = true := by decide +kernel

noncomputable def checkedFiveShard36 : AlgebraBranch [(0,true), (1,true)] :=
  ⟨checkedFiveShard36Tree, algebraCheckTree_sound _ _ checkedFiveShard36Check⟩


end SubadditiveProphet.Refined.Five
