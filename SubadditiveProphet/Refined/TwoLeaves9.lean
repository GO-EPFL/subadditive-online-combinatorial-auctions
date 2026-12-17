import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf108 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, false, false, false, true]) (284626753/2000000000) (987330003/10000000000) = true := by
  decide +kernel

theorem leaf109 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, false, false, true]) (180701761/1250000000) (495606197/5000000000) = true := by
  decide +kernel

theorem leaf110 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, false, true, false]) (357421421/2500000000) (31074653/312500000) = true := by
  decide +kernel

theorem leaf111 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, false, true, true]) (22467571/156250000) (124783911/1250000000) = true := by
  decide +kernel

theorem leaf112 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, true, false]) (365515933/2500000000) (995556601/10000000000) = true := by
  decide +kernel

theorem leaf113 : leafPasses false (subrect domain [false, false, false, false, true, false, false, false, true, true, true]) (22727119/156250000) (501280281/5000000000) = true := by
  decide +kernel

theorem leaf114 : leafPasses false (subrect domain [false, false, false, false, true, false, false, true, false, false]) (301615737/2000000000) (992834119/10000000000) = true := by
  decide +kernel

theorem leaf115 : leafPasses false (subrect domain [false, false, false, false, true, false, false, true, false, true]) (1524722231/10000000000) (993525161/10000000000) = true := by
  decide +kernel

theorem leaf116 : leafPasses false (subrect domain [false, false, false, false, true, false, false, true, true, false]) (1493962541/10000000000) (100673303/1000000000) = true := by
  decide +kernel

theorem leaf117 : leafPasses false (subrect domain [false, false, false, false, true, false, false, true, true, true]) (94433397/625000000) (100720859/1000000000) = true := by
  decide +kernel

theorem leaf118 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, false, false, false, false]) (707741537/5000000000) (100144779/1000000000) = true := by
  decide +kernel

theorem leaf119 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, false, false, false, true]) (711901393/5000000000) (502665091/5000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
