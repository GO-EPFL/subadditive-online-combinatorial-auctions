import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf156 : leafPasses false (subrect domain [false, false, true, false, false, false, true, false, false, false, true]) (1331405017/10000000000) (42754409/400000000) = true := by
  decide +kernel

theorem leaf157 : leafPasses false (subrect domain [false, false, true, false, false, false, true, false, false, true]) (1375489911/10000000000) (1072600171/10000000000) = true := by
  decide +kernel

theorem leaf158 : leafPasses false (subrect domain [false, false, true, false, false, false, true, false, true, false]) (20918897/156250000) (270744503/2500000000) = true := by
  decide +kernel

theorem leaf159 : leafPasses false (subrect domain [false, false, true, false, false, false, true, false, true, true]) (678742869/5000000000) (1086608093/10000000000) = true := by
  decide +kernel

theorem leaf160 : leafPasses false (subrect domain [false, false, true, false, false, false, true, true, false]) (282543131/2000000000) (1083871989/10000000000) = true := by
  decide +kernel

theorem leaf161 : leafPasses false (subrect domain [false, false, true, false, false, false, true, true, true]) (697722847/5000000000) (10977709/100000000) = true := by
  decide +kernel

theorem leaf162 : leafPasses false (subrect domain [false, false, true, false, false, true, false, false, false]) (148967233/1000000000) (1059297697/10000000000) = true := by
  decide +kernel

theorem leaf163 : leafPasses false (subrect domain [false, false, true, false, false, true, false, false, true]) (1474298101/10000000000) (13410933/125000000) = true := by
  decide +kernel

theorem leaf164 : leafPasses false (subrect domain [false, false, true, false, false, true, false, true, false]) (381760943/2500000000) (132737959/1250000000) = true := by
  decide +kernel

theorem leaf165 : leafPasses false (subrect domain [false, false, true, false, false, true, false, true, true]) (378101657/2500000000) (537583053/5000000000) = true := by
  decide +kernel

theorem leaf166 : leafPasses false (subrect domain [false, false, true, false, false, true, true, false, false]) (11333983/78125000) (8487903/78125000) = true := by
  decide +kernel

theorem leaf167 : leafPasses false (subrect domain [false, false, true, false, false, true, true, false, true]) (71711501/500000000) (1100028527/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
