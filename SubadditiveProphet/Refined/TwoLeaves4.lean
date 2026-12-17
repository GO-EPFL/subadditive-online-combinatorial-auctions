import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf48 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, true, false, false, false]) (293791919/2000000000) (236641223/2500000000) = true := by
  decide +kernel

theorem leaf49 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, true, false, false, true]) (1472810119/10000000000) (948506087/10000000000) = true := by
  decide +kernel

theorem leaf50 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, true, false, true, false]) (1467994017/10000000000) (475047169/5000000000) = true := by
  decide +kernel

theorem leaf51 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, true, false, true, true, false]) (726733579/5000000000) (944497501/10000000000) = true := by
  decide +kernel

theorem leaf52 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, true, false, true, true, true]) (725823831/5000000000) (236567283/2500000000) = true := by
  decide +kernel

theorem leaf53 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, true, true, false, false]) (369167749/2500000000) (950447283/10000000000) = true := by
  decide +kernel

theorem leaf54 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, true, true, false, true]) (1480542257/10000000000) (949330459/10000000000) = true := by
  decide +kernel

theorem leaf55 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, true, true, true, false, false]) (1457337473/10000000000) (118211747/1250000000) = true := by
  decide +kernel

theorem leaf56 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, true, true, true, false, true]) (727763719/5000000000) (947462149/10000000000) = true := by
  decide +kernel

theorem leaf57 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, true, true, true, true]) (1479633373/10000000000) (952832439/10000000000) = true := by
  decide +kernel

theorem leaf58 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, true, false, false]) (300445933/2000000000) (949680657/10000000000) = true := by
  decide +kernel

theorem leaf59 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, true, false, true]) (755003621/5000000000) (950442439/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
