import SubadditiveProphet.Refined.FourReplay

namespace SubadditiveProphet.Refined.FourData

open Verification Budgets.FourRecords Budgets.Interval

def shard008Tree : BoxTree 11 RefinedCertificate :=
  .leaf [⟨25000000000, [-1000000, -1000001000000, -1000000, -1000001000000, -1000001000000, -1000000, 999999000000, -1000000, -1000000, 999999000000, -1000000, -1000000, 999999000000, -1000000, -1000000], .pairOrder 4 0⟩,
⟨50000000000, [-500001000000, 499999000000, -500001000000, 499999000000, 499999000000, 499999000000, -500001000000, 499999000000, 499999000000, -500001000000, 499999000000, 499999000000, -500001000000, 499999000000, 499999000000], .boxLower 4⟩,
⟨25000000000, [1499999000000, 499999000000, 1499999000000, 499999000000, 499999000000, 499999000000, 499999000000, -500001000000, 499999000000, 499999000000, -500001000000, 499999000000, 499999000000, -500001000000, -500001000000], .boxUpper 7⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def shard008 : VerifiedSubtree (boxAlong fourRecordRoot [(7, false), (6, false), (8, false), (9, false), (9, false), (7, false), (6, false), (8, false), (0, false), (0, false), (9, true), (8, true), (7, true), (6, true), (2, false), (3, false), (4, true)]) where
  tree := shard008Tree
  pass := by decide +kernel

end SubadditiveProphet.Refined.FourData
