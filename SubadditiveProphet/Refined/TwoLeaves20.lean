import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf240 : leafPasses false (subrect domain [true, false, true, true, true]) (2227083659/10000000000) (17969547/156250000) = true := by
  decide +kernel

theorem leaf241 : leafPasses false (subrect domain [true, true, false]) (283938149/1000000000) (219570509/2000000000) = true := by
  decide +kernel

theorem leaf242 : leafPasses false (subrect domain [true, true, true]) (312494207/1250000000) (553696671/5000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
