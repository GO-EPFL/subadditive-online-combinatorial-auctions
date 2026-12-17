import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf144 : leafPasses false (subrect domain [false, false, false, true, true, true, false]) (886992887/5000000000) (523482127/5000000000) = true := by
  decide +kernel

theorem leaf145 : leafPasses false (subrect domain [false, false, false, true, true, true, true]) (34992089/200000000) (535941031/5000000000) = true := by
  decide +kernel

theorem leaf146 : leafPasses false (subrect domain [false, false, true, false, false, false, false, false, false, false, false]) (345958313/2500000000) (258391439/2500000000) = true := by
  decide +kernel

theorem leaf147 : leafPasses false (subrect domain [false, false, true, false, false, false, false, false, false, false, true]) (5371711/39062500) (20812493/200000000) = true := by
  decide +kernel

theorem leaf148 : leafPasses false (subrect domain [false, false, true, false, false, false, false, false, false, true]) (1417295579/10000000000) (1044584327/10000000000) = true := by
  decide +kernel

theorem leaf149 : leafPasses false (subrect domain [false, false, true, false, false, false, false, false, true, false, false]) (683185767/5000000000) (130960443/1250000000) = true := by
  decide +kernel

theorem leaf150 : leafPasses false (subrect domain [false, false, true, false, false, false, false, false, true, false, true]) (678737/5000000) (1054742437/10000000000) = true := by
  decide +kernel

theorem leaf151 : leafPasses false (subrect domain [false, false, true, false, false, false, false, false, true, true]) (1400493847/10000000000) (1058592249/10000000000) = true := by
  decide +kernel

theorem leaf152 : leafPasses false (subrect domain [false, false, true, false, false, false, false, true, false, false]) (1435099263/10000000000) (209685953/2000000000) = true := by
  decide +kernel

theorem leaf153 : leafPasses false (subrect domain [false, false, true, false, false, false, false, true, false, true]) (363273807/2500000000) (262064719/2500000000) = true := by
  decide +kernel

theorem leaf154 : leafPasses false (subrect domain [false, false, true, false, false, false, false, true, true]) (71849979/500000000) (1069973077/10000000000) = true := by
  decide +kernel

theorem leaf155 : leafPasses false (subrect domain [false, false, true, false, false, false, true, false, false, false, false]) (335173649/2500000000) (1061801331/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
