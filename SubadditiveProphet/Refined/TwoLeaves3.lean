import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf36 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, false, true, false, true, true]) (74288737/500000000) (937917747/10000000000) = true := by
  decide +kernel

theorem leaf37 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, false, true, true]) (753053643/5000000000) (470900069/5000000000) = true := by
  decide +kernel

theorem leaf38 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, true]) (770909859/5000000000) (473264437/5000000000) = true := by
  decide +kernel

theorem leaf39 : leafPasses false (subrect domain [false, false, false, false, false, false, false, true, false]) (198076531/1250000000) (7559063/80000000) = true := by
  decide +kernel

theorem leaf40 : leafPasses false (subrect domain [false, false, false, false, false, false, false, true, true]) (786522363/5000000000) (479390893/5000000000) = true := by
  decide +kernel

theorem leaf41 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false]) (1461704101/10000000000) (932642823/10000000000) = true := by
  decide +kernel

theorem leaf42 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, false, false, false, false, true]) (291985101/2000000000) (934417917/10000000000) = true := by
  decide +kernel

theorem leaf43 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, false, false, false, true]) (1479840069/10000000000) (470723597/5000000000) = true := by
  decide +kernel

theorem leaf44 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, false, false, true, false, false]) (1458140091/10000000000) (936193011/10000000000) = true := by
  decide +kernel

theorem leaf45 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, false, false, false, false, true, false, true]) (91021741/625000000) (187593621/2000000000) = true := by
  decide +kernel

theorem leaf46 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, false, false, true, true]) (295774623/2000000000) (738263/7812500) = true := by
  decide +kernel

theorem leaf47 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, false, false, false, true]) (239119/1600000) (118607379/1250000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
