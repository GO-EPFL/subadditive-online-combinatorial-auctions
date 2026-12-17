import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf228 : leafPasses false (subrect domain [false, true, true, true, false, true]) (526710743/2500000000) (557416289/5000000000) = true := by
  decide +kernel

theorem leaf229 : leafPasses false (subrect domain [false, true, true, true, true, false, false]) (15003999/78125000) (227607997/2000000000) = true := by
  decide +kernel

theorem leaf230 : leafPasses false (subrect domain [false, true, true, true, true, false, true]) (379220699/2000000000) (579929373/5000000000) = true := by
  decide +kernel

theorem leaf231 : leafPasses false (subrect domain [false, true, true, true, true, true, false]) (249168779/1250000000) (283953869/2500000000) = true := by
  decide +kernel

theorem leaf232 : leafPasses false (subrect domain [false, true, true, true, true, true, true]) (194575827/1000000000) (1156798373/10000000000) = true := by
  decide +kernel

theorem leaf233 : leafPasses false (subrect domain [true, false, false, false, false]) (1163262453/5000000000) (209836359/2000000000) = true := by
  decide +kernel

theorem leaf234 : leafPasses false (subrect domain [true, false, false, false, true]) (2300057601/10000000000) (272306459/2500000000) = true := by
  decide +kernel

theorem leaf235 : leafPasses false (subrect domain [true, false, false, true]) (1325000513/5000000000) (134681103/1250000000) = true := by
  decide +kernel

theorem leaf236 : leafPasses false (subrect domain [true, false, true, false, false]) (1129749713/5000000000) (1129269877/10000000000) = true := by
  decide +kernel

theorem leaf237 : leafPasses false (subrect domain [true, false, true, false, true, false]) (261618647/1250000000) (35852803/312500000) = true := by
  decide +kernel

theorem leaf238 : leafPasses false (subrect domain [true, false, true, false, true, true]) (1068609783/5000000000) (45685159/400000000) = true := by
  decide +kernel

theorem leaf239 : leafPasses false (subrect domain [true, false, true, true, false]) (2372122233/10000000000) (1114195301/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
