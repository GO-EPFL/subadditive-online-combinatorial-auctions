import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf180 : leafPasses false (subrect domain [false, false, true, false, true, false, true, true, false]) (264519973/2000000000) (569733817/5000000000) = true := by
  decide +kernel

theorem leaf181 : leafPasses false (subrect domain [false, false, true, false, true, false, true, true, true, false]) (5129363/40000000) (35803817/312500000) = true := by
  decide +kernel

theorem leaf182 : leafPasses false (subrect domain [false, false, true, false, true, false, true, true, true, true]) (52118929/400000000) (1144042877/10000000000) = true := by
  decide +kernel

theorem leaf183 : leafPasses false (subrect domain [false, false, true, false, true, true, false, false, false]) (281755313/2000000000) (1113605471/10000000000) = true := by
  decide +kernel

theorem leaf184 : leafPasses false (subrect domain [false, false, true, false, true, true, false, false, true]) (139110711/1000000000) (563591207/5000000000) = true := by
  decide +kernel

theorem leaf185 : leafPasses false (subrect domain [false, false, true, false, true, true, false, true, false]) (181148091/1250000000) (17421147/156250000) = true := by
  decide +kernel

theorem leaf186 : leafPasses false (subrect domain [false, false, true, false, true, true, false, true, true]) (358078063/2500000000) (564107921/5000000000) = true := by
  decide +kernel

theorem leaf187 : leafPasses false (subrect domain [false, false, true, false, true, true, true, false, false]) (1363724607/10000000000) (1140759357/10000000000) = true := by
  decide +kernel

theorem leaf188 : leafPasses false (subrect domain [false, false, true, false, true, true, true, false, true]) (33622727/250000000) (1154336301/10000000000) = true := by
  decide +kernel

theorem leaf189 : leafPasses false (subrect domain [false, false, true, false, true, true, true, true, false]) (87858903/625000000) (285369569/2500000000) = true := by
  decide +kernel

theorem leaf190 : leafPasses false (subrect domain [false, false, true, false, true, true, true, true, true]) (1387755649/10000000000) (1154740709/10000000000) = true := by
  decide +kernel

theorem leaf191 : leafPasses false (subrect domain [false, false, true, true, false, false, false, false]) (100041109/625000000) (134609829/1250000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
