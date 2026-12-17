import SubadditiveProphet.Refined.TwoSubdivision

namespace SubadditiveProphet.Refined.TwoBaseline

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem leaf72 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, false, false, true, true, true]) (1442927857/10000000000) (953355653/10000000000) = true := by
  decide +kernel

theorem leaf73 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, false, false, true, false, false]) (734785053/5000000000) (957506177/10000000000) = true := by
  decide +kernel

theorem leaf74 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, false, false, true, false, true]) (1473479357/10000000000) (47816721/500000000) = true := by
  decide +kernel

theorem leaf75 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, false, false, true, true]) (1467209401/10000000000) (962976819/10000000000) = true := by
  decide +kernel

theorem leaf76 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, false, false, false]) (717880699/5000000000) (19078879/200000000) = true := by
  decide +kernel

theorem leaf77 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, false, false, true]) (1433872261/10000000000) (238929761/2500000000) = true := by
  decide +kernel

theorem leaf78 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, false, true, false]) (359919573/2500000000) (238781821/2500000000) = true := by
  decide +kernel

theorem leaf79 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, false, true, true]) (1437798729/10000000000) (478449457/5000000000) = true := by
  decide +kernel

theorem leaf80 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, true, false, false]) (178997027/1250000000) (478747069/5000000000) = true := by
  decide +kernel

theorem leaf81 : leafPasses true (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, true, false, true]) (71503663/500000000) (59954327/625000000) = true := by
  decide +kernel

theorem leaf82 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, false, true, false, true, true]) (725992351/5000000000) (483076661/5000000000) = true := by
  decide +kernel

theorem leaf83 : leafPasses false (subrect domain [false, false, false, false, false, false, true, false, true, false, true, true, false]) (1466308173/10000000000) (483253133/5000000000) = true := by
  decide +kernel

end SubadditiveProphet.Refined.TwoBaseline
