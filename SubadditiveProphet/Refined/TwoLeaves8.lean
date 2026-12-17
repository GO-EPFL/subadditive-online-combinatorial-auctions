import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf96 : leafPasses true (subrect domain [false, false, false, false, true, false, false, false, false, false, false, false, false, false, true]) (178101113/1250000000) (48140971/500000000) = true := by
  decide +kernel

theorem leaf97 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, false, false, false, true]) (1445427959/10000000000) (60605173/625000000) = true := by
  decide +kernel

theorem leaf98 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, false, false, true, false]) (180063993/1250000000) (971271019/10000000000) = true := by
  decide +kernel

theorem leaf99 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, false, false, true, true]) (45140511/312500000) (194642443/2000000000) = true := by
  decide +kernel

theorem leaf100 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, false, true, false]) (58135599/400000000) (24339129/250000000) = true := by
  decide +kernel

theorem leaf101 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, false, true, true]) (1452497341/10000000000) (977094607/10000000000) = true := by
  decide +kernel

theorem leaf102 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, true, false, false]) (1437807389/10000000000) (488370831/5000000000) = true := by
  decide +kernel

theorem leaf103 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, true, false, true]) (179612247/1250000000) (980271109/10000000000) = true := by
  decide +kernel

theorem leaf104 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, false, true, true]) (726597169/5000000000) (1968307/20000000) = true := by
  decide +kernel

theorem leaf105 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, true, false]) (738398427/5000000000) (981548679/10000000000) = true := by
  decide +kernel

theorem leaf106 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, false, true, true]) (734742061/5000000000) (3089227/31250000) = true := by
  decide +kernel

theorem leaf107 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, false, false, false, false]) (71503807/500000000) (245950139/2500000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
