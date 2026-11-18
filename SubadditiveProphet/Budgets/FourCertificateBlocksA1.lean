import SubadditiveProphet.Budgets.FourCertificateAssembly

namespace SubadditiveProphet.Budgets.FourRecords

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fourRowBlock0 : fourRowBlockPass 0 = true := by
  decide +kernel

theorem fourRowBlock1 : fourRowBlockPass 1 = true := by
  decide +kernel

theorem fourRowBlock2 : fourRowBlockPass 2 = true := by
  decide +kernel

theorem fourRowBlock3 : fourRowBlockPass 3 = true := by
  decide +kernel

theorem fourRowBlock4 : fourRowBlockPass 4 = true := by
  decide +kernel

theorem fourRowBlock5 : fourRowBlockPass 5 = true := by
  decide +kernel

theorem fourRowBlock6 : fourRowBlockPass 6 = true := by
  decide +kernel

theorem fourRowBlock7 : fourRowBlockPass 7 = true := by
  decide +kernel

end SubadditiveProphet.Budgets.FourRecords
