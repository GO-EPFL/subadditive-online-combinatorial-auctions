import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf0 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]) (744650051/5000000000) (22547233/250000000) = true := by
  decide +kernel

theorem leaf1 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]) (23284543/156250000) (902377471/10000000000) = true := by
  decide +kernel

theorem leaf2 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]) (744972997/5000000000) (451632509/5000000000) = true := by
  decide +kernel

theorem leaf3 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]) (1493693407/10000000000) (22606033/250000000) = true := by
  decide +kernel

theorem leaf4 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false]) (744283937/5000000000) (180830513/2000000000) = true := by
  decide +kernel

theorem leaf5 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true]) (186038027/1250000000) (56565007/625000000) = true := by
  decide +kernel

theorem leaf6 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true]) (746029521/5000000000) (453008207/5000000000) = true := by
  decide +kernel

theorem leaf7 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, false, true]) (755638517/5000000000) (913211619/10000000000) = true := by
  decide +kernel

theorem leaf8 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false]) (1486918299/10000000000) (905927659/10000000000) = true := by
  decide +kernel

theorem leaf9 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true]) (185690687/1250000000) (453407603/5000000000) = true := by
  decide +kernel

theorem leaf10 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true]) (745209/5000000) (226947877/2500000000) = true := by
  decide +kernel

theorem leaf11 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false]) (743465751/5000000000) (9085903/100000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
