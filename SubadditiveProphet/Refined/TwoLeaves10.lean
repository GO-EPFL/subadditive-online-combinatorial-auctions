import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf120 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, false, false, true]) (1415734629/10000000000) (40495563/400000000) = true := by
  decide +kernel

theorem leaf121 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, false, true, false]) (144057687/1000000000) (1009564523/10000000000) = true := by
  decide +kernel

theorem leaf122 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, false, true, true]) (57306933/400000000) (254142121/2500000000) = true := by
  decide +kernel

theorem leaf123 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, true, false, false]) (1407555951/10000000000) (1019447969/10000000000) = true := by
  decide +kernel

theorem leaf124 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, true, false, true]) (3498167/25000000) (1026506863/10000000000) = true := by
  decide +kernel

theorem leaf125 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, true, true, false]) (712330437/5000000000) (204714489/2000000000) = true := by
  decide +kernel

theorem leaf126 : leafPasses false (subrect domain [false, false, false, false, true, false, true, false, true, true, true]) (1416539581/10000000000) (515288203/5000000000) = true := by
  decide +kernel

theorem leaf127 : leafPasses false (subrect domain [false, false, false, false, true, false, true, true, false, false]) (1473104827/10000000000) (510315971/5000000000) = true := by
  decide +kernel

theorem leaf128 : leafPasses false (subrect domain [false, false, false, false, true, false, true, true, false, true]) (1490411377/10000000000) (1020892019/10000000000) = true := by
  decide +kernel

theorem leaf129 : leafPasses false (subrect domain [false, false, false, false, true, false, true, true, true, false]) (1457830387/10000000000) (1034530853/10000000000) = true := by
  decide +kernel

theorem leaf130 : leafPasses false (subrect domain [false, false, false, false, true, false, true, true, true, true]) (1475478279/10000000000) (1034575447/10000000000) = true := by
  decide +kernel

theorem leaf131 : leafPasses false (subrect domain [false, false, false, false, true, true, false, false, false]) (779275261/5000000000) (1004989923/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
