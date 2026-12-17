import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf12 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true]) (744385141/5000000000) (454783301/5000000000) = true := by
  decide +kernel

theorem leaf13 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, false, false, false, true, true]) (60411257/400000000) (458370533/5000000000) = true := by
  decide +kernel

theorem leaf14 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, false, false, true]) (1525369341/10000000000) (920623457/10000000000) = true := by
  decide +kernel

theorem leaf15 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false]) (1484127419/10000000000) (455182697/5000000000) = true := by
  decide +kernel

theorem leaf16 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true]) (1485970693/10000000000) (7119857/78125000) = true := by
  decide +kernel

theorem leaf17 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, false, false, true]) (2374881/16000000) (91311679/1000000000) = true := by
  decide +kernel

theorem leaf18 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, false, true]) (376205837/2500000000) (920270513/10000000000) = true := by
  decide +kernel

theorem leaf19 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false]) (185327981/1250000000) (914891883/10000000000) = true := by
  decide +kernel

theorem leaf20 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, true, false, true]) (740470177/5000000000) (916666977/10000000000) = true := by
  decide +kernel

theorem leaf21 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, false, true, false, true, true]) (751923077/5000000000) (923799959/10000000000) = true := by
  decide +kernel

theorem leaf22 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, false, true, true]) (1519053949/10000000000) (927682351/10000000000) = true := by
  decide +kernel

theorem leaf23 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, false, true]) (776995593/5000000000) (116565119/1250000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
