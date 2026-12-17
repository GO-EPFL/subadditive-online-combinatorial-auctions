import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf216 : leafPasses false (subrect domain [false, true, false, true, false]) (2175747083/10000000000) (8226147/78125000) = true := by
  decide +kernel

theorem leaf217 : leafPasses false (subrect domain [false, true, false, true, true]) (214495341/1000000000) (548292169/5000000000) = true := by
  decide +kernel

theorem leaf218 : leafPasses false (subrect domain [false, true, true, false, false, false, false]) (1808395191/10000000000) (548054953/5000000000) = true := by
  decide +kernel

theorem leaf219 : leafPasses false (subrect domain [false, true, true, false, false, false, true]) (1782169159/10000000000) (1119886643/10000000000) = true := by
  decide +kernel

theorem leaf220 : leafPasses false (subrect domain [false, true, true, false, false, true, false]) (1897943277/10000000000) (1098371879/10000000000) = true := by
  decide +kernel

theorem leaf221 : leafPasses false (subrect domain [false, true, true, false, false, true, true]) (468821109/2500000000) (70077359/625000000) = true := by
  decide +kernel

theorem leaf222 : leafPasses false (subrect domain [false, true, true, false, true, false, false]) (876699073/5000000000) (1143663381/10000000000) = true := by
  decide +kernel

theorem leaf223 : leafPasses false (subrect domain [false, true, true, false, true, false, true, false]) (1673332803/10000000000) (1154362913/10000000000) = true := by
  decide +kernel

theorem leaf224 : leafPasses false (subrect domain [false, true, true, false, true, false, true, true]) (1722074351/10000000000) (1157119779/10000000000) = true := by
  decide +kernel

theorem leaf225 : leafPasses false (subrect domain [false, true, true, false, true, true, false]) (1850222713/10000000000) (114410361/1000000000) = true := by
  decide +kernel

theorem leaf226 : leafPasses false (subrect domain [false, true, true, false, true, true, true]) (1822755971/10000000000) (46678779/400000000) = true := by
  decide +kernel

theorem leaf227 : leafPasses false (subrect domain [false, true, true, true, false, false]) (20310279/100000000) (1116221223/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
