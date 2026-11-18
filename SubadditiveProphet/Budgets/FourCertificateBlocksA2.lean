import SubadditiveProphet.Budgets.FourCertificateBlocksA1

namespace SubadditiveProphet.Budgets.FourRecords

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fourRowBlock8 : fourRowBlockPass 8 = true := by
  decide +kernel

theorem fourRowBlock9 : fourRowBlockPass 9 = true := by
  decide +kernel

theorem fourRowBlock10 : fourRowBlockPass 10 = true := by
  decide +kernel

theorem fourRowBlock11 : fourRowBlockPass 11 = true := by
  decide +kernel

theorem fourRowBlock12 : fourRowBlockPass 12 = true := by
  decide +kernel

theorem fourRowBlock13 : fourRowBlockPass 13 = true := by
  decide +kernel

theorem fourRowBlock14 : fourRowBlockPass 14 = true := by
  decide +kernel

end SubadditiveProphet.Budgets.FourRecords
