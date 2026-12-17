import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf192 : leafPasses false (subrect domain [false, false, true, true, false, false, false, true]) (410109859/2500000000) (1082390077/10000000000) = true := by
  decide +kernel

theorem leaf193 : leafPasses false (subrect domain [false, false, true, true, false, false, true, false, false]) (382328511/2500000000) (544916921/5000000000) = true := by
  decide +kernel

theorem leaf194 : leafPasses false (subrect domain [false, false, true, true, false, false, true, false, true]) (75717189/500000000) (275697263/2500000000) = true := by
  decide +kernel

theorem leaf195 : leafPasses false (subrect domain [false, false, true, true, false, false, true, true]) (200940351/1250000000) (1107898793/10000000000) = true := by
  decide +kernel

theorem leaf196 : leafPasses false (subrect domain [false, false, true, true, false, true, false]) (1722613379/10000000000) (1096799869/10000000000) = true := by
  decide +kernel

theorem leaf197 : leafPasses false (subrect domain [false, false, true, true, false, true, true, false]) (164978757/1000000000) (554006441/5000000000) = true := by
  decide +kernel

theorem leaf198 : leafPasses false (subrect domain [false, false, true, true, false, true, true, true]) (423242547/2500000000) (276910257/2500000000) = true := by
  decide +kernel

theorem leaf199 : leafPasses false (subrect domain [false, false, true, true, true, false, false, false, false]) (372617607/2500000000) (557872131/5000000000) = true := by
  decide +kernel

theorem leaf200 : leafPasses false (subrect domain [false, false, true, true, true, false, false, false, true]) (18430153/125000000) (70543717/625000000) = true := by
  decide +kernel

theorem leaf201 : leafPasses false (subrect domain [false, false, true, true, true, false, false, true, false]) (766326361/5000000000) (1120653151/10000000000) = true := by
  decide +kernel

theorem leaf202 : leafPasses false (subrect domain [false, false, true, true, true, false, false, true, true]) (303485301/2000000000) (1133407509/10000000000) = true := by
  decide +kernel

theorem leaf203 : leafPasses false (subrect domain [false, false, true, true, true, false, true, false, false]) (1448672783/10000000000) (570827341/5000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
