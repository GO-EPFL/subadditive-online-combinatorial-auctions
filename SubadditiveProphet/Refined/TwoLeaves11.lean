import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf132 : leafPasses false (subrect domain [false, false, false, false, true, true, false, false, true]) (772714923/5000000000) (509283433/5000000000) = true := by
  decide +kernel

theorem leaf133 : leafPasses false (subrect domain [false, false, false, false, true, true, false, true]) (812592611/5000000000) (1022116371/10000000000) = true := by
  decide +kernel

theorem leaf134 : leafPasses false (subrect domain [false, false, false, false, true, true, true, false, false]) (1525587233/10000000000) (103214381/1000000000) = true := by
  decide +kernel

theorem leaf135 : leafPasses false (subrect domain [false, false, false, false, true, true, true, false, true]) (377836979/2500000000) (1045720753/10000000000) = true := by
  decide +kernel

theorem leaf136 : leafPasses false (subrect domain [false, false, false, false, true, true, true, true, false]) (1561526997/10000000000) (207075761/2000000000) = true := by
  decide +kernel

theorem leaf137 : leafPasses false (subrect domain [false, false, false, false, true, true, true, true, true]) (1547996529/10000000000) (524320619/5000000000) = true := by
  decide +kernel

theorem leaf138 : leafPasses false (subrect domain [false, false, false, true, false, false, false]) (1744856241/10000000000) (246871921/2500000000) = true := by
  decide +kernel

theorem leaf139 : leafPasses false (subrect domain [false, false, false, true, false, false, true]) (344544803/2000000000) (126674763/1250000000) = true := by
  decide +kernel

theorem leaf140 : leafPasses false (subrect domain [false, false, false, true, false, true]) (1881715091/10000000000) (1022046447/10000000000) = true := by
  decide +kernel

theorem leaf141 : leafPasses false (subrect domain [false, false, false, true, true, false, false]) (16979873/100000000) (259827131/2500000000) = true := by
  decide +kernel

theorem leaf142 : leafPasses false (subrect domain [false, false, false, true, true, false, true, false]) (816160431/5000000000) (262742053/2500000000) = true := by
  decide +kernel

theorem leaf143 : leafPasses false (subrect domain [false, false, false, true, true, false, true, true]) (1670578541/10000000000) (1056881361/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
