import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf84 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, false, true, true, true]) (45622123/312500000) (970035713/10000000000) = true := by
  decide +kernel

theorem leaf85 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, true, false]) (748216753/5000000000) (967540757/10000000000) = true := by
  decide +kernel

theorem leaf86 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, true, true]) (744743791/5000000000) (487272359/5000000000) = true := by
  decide +kernel

theorem leaf87 : leafPasses false (subrect domain [false, false, false, false, false, false, true, true, false, false]) (385022671/2500000000) (120629537/1250000000) = true := by
  decide +kernel

theorem leaf88 : leafPasses false (subrect domain [false, false, false, false, false, false, true, true, false, true]) (778048313/5000000000) (30192447/312500000) = true := by
  decide +kernel

theorem leaf89 : leafPasses false (subrect domain [false, false, false, false, false, false, true, true, true, false]) (1527110291/10000000000) (122366901/1250000000) = true := by
  decide +kernel

theorem leaf90 : leafPasses false (subrect domain [false, false, false, false, false, false, true, true, true, true]) (1543431923/10000000000) (979841733/10000000000) = true := by
  decide +kernel

theorem leaf91 : leafPasses false (subrect domain [false, false, false, false, false, true, false]) (67101013/400000000) (97919373/1000000000) = true := by
  decide +kernel

theorem leaf92 : leafPasses false (subrect domain [false, false, false, false, false, true, true, false, false]) (63545159/400000000) (244459009/2500000000) = true := by
  decide +kernel

theorem leaf93 : leafPasses false (subrect domain [false, false, false, false, false, true, true, false, true]) (788302957/5000000000) (49570649/500000000) = true := by
  decide +kernel

theorem leaf94 : leafPasses false (subrect domain [false, false, false, false, false, true, true, true]) (82635547/500000000) (995591503/10000000000) = true := by
  decide +kernel

theorem leaf95 : leafPasses true (subrect domain [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false]) (1426735301/10000000000) (480522163/5000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
