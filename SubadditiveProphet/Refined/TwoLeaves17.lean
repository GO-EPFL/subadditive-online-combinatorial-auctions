import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf204 : leafPasses false (subrect domain [false, false, true, true, true, false, true, false, true]) (1431532709/10000000000) (288652473/2500000000) = true := by
  decide +kernel

theorem leaf205 : leafPasses false (subrect domain [false, false, true, true, true, false, true, true, false]) (1492535429/10000000000) (1146161867/10000000000) = true := by
  decide +kernel

theorem leaf206 : leafPasses false (subrect domain [false, false, true, true, true, false, true, true, true]) (369065117/2500000000) (46356649/400000000) = true := by
  decide +kernel

theorem leaf207 : leafPasses false (subrect domain [false, false, true, true, true, true, false, false]) (807871537/5000000000) (1132930689/10000000000) = true := by
  decide +kernel

theorem leaf208 : leafPasses false (subrect domain [false, false, true, true, true, true, false, true]) (415161473/2500000000) (226396323/2000000000) = true := by
  decide +kernel

theorem leaf209 : leafPasses false (subrect domain [false, false, true, true, true, true, true, false, false]) (192168829/1250000000) (1145389593/10000000000) = true := by
  decide +kernel

theorem leaf210 : leafPasses false (subrect domain [false, false, true, true, true, true, true, false, true]) (380489893/2500000000) (1157848497/10000000000) = true := by
  decide +kernel

theorem leaf211 : leafPasses false (subrect domain [false, false, true, true, true, true, true, true]) (1625627267/10000000000) (578161101/5000000000) = true := by
  decide +kernel

theorem leaf212 : leafPasses false (subrect domain [false, true, false, false, false]) (2037656731/10000000000) (131366763/1250000000) = true := by
  decide +kernel

theorem leaf213 : leafPasses false (subrect domain [false, true, false, false, true, false, false]) (1853320981/10000000000) (104855643/1000000000) = true := by
  decide +kernel

theorem leaf214 : leafPasses false (subrect domain [false, true, false, false, true, false, true]) (458025003/2500000000) (67020823/625000000) = true := by
  decide +kernel

theorem leaf215 : leafPasses false (subrect domain [false, true, false, false, true, true]) (2003132647/10000000000) (537753007/5000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
