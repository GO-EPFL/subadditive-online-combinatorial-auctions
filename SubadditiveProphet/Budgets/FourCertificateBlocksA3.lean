import SubadditiveProphet.Budgets.FourCertificateBlocksA2

namespace SubadditiveProphet.Budgets.FourRecords

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fourRowBlock15 : fourRowBlockPass 15 = true := by
  decide +kernel

theorem fourRowBlock16 : fourRowBlockPass 16 = true := by
  decide +kernel

theorem fourRowBlock17 : fourRowBlockPass 17 = true := by
  decide +kernel

theorem fourRowBlock18 : fourRowBlockPass 18 = true := by
  decide +kernel

theorem fourRowBlock19 : fourRowBlockPass 19 = true := by
  decide +kernel

theorem fourRowBlock20 : fourRowBlockPass 20 = true := by
  decide +kernel

theorem fourRowBlock21 : fourRowBlockPass 21 = true := by
  decide +kernel

end SubadditiveProphet.Budgets.FourRecords
