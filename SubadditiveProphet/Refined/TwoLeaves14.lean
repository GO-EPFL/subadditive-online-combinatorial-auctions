import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf168 : leafPasses false (subrect domain [false, false, true, false, false, true, true, true, false]) (744804987/5000000000) (54421427/500000000) = true := by
  decide +kernel

theorem leaf169 : leafPasses false (subrect domain [false, false, true, false, false, true, true, true, true]) (736928309/5000000000) (550845487/5000000000) = true := by
  decide +kernel

theorem leaf170 : leafPasses false (subrect domain [false, false, true, false, true, false, false, false, false, false]) (1311473951/10000000000) (5485479/50000000) = true := by
  decide +kernel

theorem leaf171 : leafPasses false (subrect domain [false, false, true, false, true, false, false, false, false, true]) (665259319/5000000000) (220123203/2000000000) = true := by
  decide +kernel

theorem leaf172 : leafPasses false (subrect domain [false, false, true, false, true, false, false, false, true, false]) (1291885373/10000000000) (1111213587/10000000000) = true := by
  decide +kernel

theorem leaf173 : leafPasses false (subrect domain [false, false, true, false, true, false, false, false, true, true]) (1311305683/10000000000) (1114623937/10000000000) = true := by
  decide +kernel

theorem leaf174 : leafPasses false (subrect domain [false, false, true, false, true, false, false, true, false]) (1369227287/10000000000) (1111669811/10000000000) = true := by
  decide +kernel

theorem leaf175 : leafPasses false (subrect domain [false, false, true, false, true, false, false, true, true]) (21105903/156250000) (1125568723/10000000000) = true := by
  decide +kernel

theorem leaf176 : leafPasses false (subrect domain [false, false, true, false, true, false, true, false, false, false]) (1262545897/10000000000) (562665687/5000000000) = true := by
  decide +kernel

theorem leaf177 : leafPasses false (subrect domain [false, false, true, false, true, false, true, false, false, true]) (641174619/5000000000) (1128631859/10000000000) = true := by
  decide +kernel

theorem leaf178 : leafPasses false (subrect domain [false, false, true, false, true, false, true, false, true, false]) (1241734799/10000000000) (569724581/5000000000) = true := by
  decide +kernel

theorem leaf179 : leafPasses false (subrect domain [false, false, true, false, true, false, true, false, true, true]) (630964363/5000000000) (1142639781/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
