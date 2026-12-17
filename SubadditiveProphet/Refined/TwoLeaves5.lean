import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf60 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, true, true, false]) (747709717/5000000000) (478342309/5000000000) = true := by
  decide +kernel

theorem leaf61 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, true, true, true]) (300654667/2000000000) (191478379/2000000000) = true := by
  decide +kernel

theorem leaf62 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false]) (721330939/5000000000) (945867273/10000000000) = true := by
  decide +kernel

theorem leaf63 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true]) (1444597389/10000000000) (37873743/400000000) = true := by
  decide +kernel

theorem leaf64 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false]) (1439043473/10000000000) (47337741/500000000) = true := by
  decide +kernel

theorem leaf65 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true]) (1438790391/10000000000) (947642367/10000000000) = true := by
  decide +kernel

theorem leaf66 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true]) (721372657/5000000000) (948618669/10000000000) = true := by
  decide +kernel

theorem leaf67 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, true, false]) (724238109/5000000000) (474020381/5000000000) = true := by
  decide +kernel

theorem leaf68 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, false, true, true]) (180829203/1250000000) (949812393/10000000000) = true := by
  decide +kernel

theorem leaf69 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, true, false, false]) (288177271/2000000000) (950393763/10000000000) = true := by
  decide +kernel

theorem leaf70 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, true, false, true]) (287804103/2000000000) (119021107/1250000000) = true := by
  decide +kernel

theorem leaf71 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, true, true, false]) (144478417/1000000000) (951584023/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
