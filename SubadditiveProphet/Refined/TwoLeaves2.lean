import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf24 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false]) (369516457/2500000000) (918442071/10000000000) = true := by
  decide +kernel

theorem leaf25 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true]) (73817991/500000000) (184043433/2000000000) = true := by
  decide +kernel

theorem leaf26 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, false, false, false, false, true]) (299652621/2000000000) (463664703/5000000000) = true := by
  decide +kernel

theorem leaf27 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, false, false, true, false, false]) (737323531/5000000000) (921992259/10000000000) = true := by
  decide +kernel

theorem leaf28 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, false, false, true, false, true]) (29458551/200000000) (923767353/10000000000) = true := by
  decide +kernel

theorem leaf29 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, false, false, false, true, true]) (746284249/5000000000) (930858853/10000000000) = true := by
  decide +kernel

theorem leaf30 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, false, false, true]) (756316679/5000000000) (186948249/2000000000) = true := by
  decide +kernel

theorem leaf31 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, true, false, false, false, false]) (1469977421/10000000000) (925542447/10000000000) = true := by
  decide +kernel

theorem leaf32 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, true, false, false, false, true]) (1468235233/10000000000) (927317541/10000000000) = true := by
  decide +kernel

theorem leaf33 : leafPasses false (subrect domain [false, false, false, false, false, false, false, false, true, false, true, false, false, true]) (1491596011/10000000000) (9343883/100000000) = true := by
  decide +kernel

theorem leaf34 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, true, false, true, false, false]) (733243131/5000000000) (185818527/2000000000) = true := by
  decide +kernel

theorem leaf35 : leafPasses true (subrect domain [false, false, false, false, false, false, false, false, true, false, true, false, true, false, true]) (732365251/5000000000) (930867729/10000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
