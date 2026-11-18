import SubadditiveProphet.Budgets.FiveCertificate.Checks0

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf82 : checkFivePlanLeaf 32 [true, true, false, true, false, true, true, true] "ss12s12" = true := by decide +kernel
theorem leaf83 : checkFivePlanLeaf 32 [true, true, false, true, true, false, false] "s11" = true := by decide +kernel
theorem leaf84 : checkFivePlanLeaf 32 [true, true, false, true, true, false, true] "ss1s1s121" = true := by decide +kernel
theorem leaf85 : checkFivePlanLeaf 32 [true, true, false, true, true, true, false, false, false] "s11" = true := by decide +kernel
theorem leaf86 : checkFivePlanLeaf 32 [true, true, false, true, true, true, false, false, true] "s1s0s11" = true := by decide +kernel
theorem leaf87 : checkFivePlanLeaf 32 [true, true, false, true, true, true, false, true] "s1s11" = true := by decide +kernel
theorem leaf88 : checkFivePlanLeaf 32 [true, true, false, true, true, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf89 : checkFivePlanLeaf 32 [true, true, false, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf90 : checkFivePlanLeaf 32 [true, true, false, true, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf91 : checkFivePlanLeaf 32 [true, true, false, true, true, true, true, true, true] "sss112s22" = true := by decide +kernel
theorem leaf92 : checkFivePlanLeaf 32 [true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf93 : checkFivePlanLeaf 32 [true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf94 : checkFivePlanLeaf 33 [false, false] "ss112" = true := by decide +kernel
theorem leaf95 : checkFivePlanLeaf 33 [false, true, false, false, false] "s1s12" = true := by decide +kernel
theorem leaf96 : checkFivePlanLeaf 33 [false, true, false, false, true] "s1ss11s11" = true := by decide +kernel
theorem leaf97 : checkFivePlanLeaf 33 [false, true, false, true] "s1s1s1s11" = true := by decide +kernel
theorem leaf98 : checkFivePlanLeaf 33 [false, true, true] "s22" = true := by decide +kernel
theorem leaf99 : checkFivePlanLeaf 33 [true, false] "ss11s11" = true := by decide +kernel
theorem leaf100 : checkFivePlanLeaf 33 [true, true, false, false, false, false] "s1s11" = true := by decide +kernel
theorem leaf101 : checkFivePlanLeaf 33 [true, true, false, false, false, true, false] "s11" = true := by decide +kernel
theorem leaf102 : checkFivePlanLeaf 33 [true, true, false, false, false, true, true] "ss1s121" = true := by decide +kernel
theorem leaf103 : checkFivePlanLeaf 33 [true, true, false, false, true, false] "ss11s11" = true := by decide +kernel
theorem leaf104 : checkFivePlanLeaf 33 [true, true, false, false, true, true, false] "s11" = true := by decide +kernel
theorem leaf105 : checkFivePlanLeaf 33 [true, true, false, false, true, true, true, false, false] "s1s22" = true := by decide +kernel
theorem leaf106 : checkFivePlanLeaf 33 [true, true, false, false, true, true, true, false, true] "s1ss112" = true := by decide +kernel
theorem leaf107 : checkFivePlanLeaf 33 [true, true, false, false, true, true, true, true] "s1s1s12" = true := by decide +kernel
theorem leaf108 : checkFivePlanLeaf 33 [true, true, false, true, false] "s1s1s11" = true := by decide +kernel
theorem leaf109 : checkFivePlanLeaf 33 [true, true, false, true, true, false] "s0s11" = true := by decide +kernel
theorem leaf110 : checkFivePlanLeaf 33 [true, true, false, true, true, true] "s0s11" = true := by decide +kernel
theorem leaf111 : checkFivePlanLeaf 33 [true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf112 : checkFivePlanLeaf 33 [true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf113 : checkFivePlanLeaf 34 [] "2" = true := by decide +kernel
theorem leaf114 : checkFivePlanLeaf 35 [] "2" = true := by decide +kernel
theorem leaf115 : checkFivePlanLeaf 36 [false, false, false, false, false, false] "ss222" = true := by decide +kernel
theorem leaf116 : checkFivePlanLeaf 36 [false, false, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf117 : checkFivePlanLeaf 36 [false, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf118 : checkFivePlanLeaf 36 [false, false, false, false, false, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf119 : checkFivePlanLeaf 36 [false, false, false, false, false, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf120 : checkFivePlanLeaf 36 [false, false, false, false, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf121 : checkFivePlanLeaf 36 [false, false, false, false, true, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf122 : checkFivePlanLeaf 36 [false, false, false, false, true, false, true, false] "s2s22" = true := by decide +kernel
theorem leaf123 : checkFivePlanLeaf 36 [false, false, false, false, true, false, true, true] "s2s22" = true := by decide +kernel
theorem leaf124 : checkFivePlanLeaf 36 [false, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf125 : checkFivePlanLeaf 36 [false, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf126 : checkFivePlanLeaf 36 [false, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf127 : checkFivePlanLeaf 36 [false, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf128 : checkFivePlanLeaf 36 [false, false, false, true, false, false] "ss112" = true := by decide +kernel
theorem leaf129 : checkFivePlanLeaf 36 [false, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf130 : checkFivePlanLeaf 36 [false, false, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf131 : checkFivePlanLeaf 36 [false, false, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf132 : checkFivePlanLeaf 36 [false, false, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf133 : checkFivePlanLeaf 36 [false, false, false, true, true, false, false, false] "ss12s12" = true := by decide +kernel
theorem leaf134 : checkFivePlanLeaf 36 [false, false, false, true, true, false, false, true] "s1s12" = true := by decide +kernel
theorem leaf135 : checkFivePlanLeaf 36 [false, false, false, true, true, false, true, false] "s2s22" = true := by decide +kernel
theorem leaf136 : checkFivePlanLeaf 36 [false, false, false, true, true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf137 : checkFivePlanLeaf 36 [false, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf138 : checkFivePlanLeaf 36 [false, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf139 : checkFivePlanLeaf 36 [false, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf140 : checkFivePlanLeaf 36 [false, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf141 : checkFivePlanLeaf 36 [false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf142 : checkFivePlanLeaf 36 [false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf143 : checkFivePlanLeaf 36 [false, true, false, false, false, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf144 : checkFivePlanLeaf 36 [false, true, false, false, false, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf145 : checkFivePlanLeaf 36 [false, true, false, false, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf146 : checkFivePlanLeaf 36 [false, true, false, false, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf147 : checkFivePlanLeaf 36 [false, true, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf148 : checkFivePlanLeaf 36 [false, true, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
