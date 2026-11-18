import SubadditiveProphet.Budgets.FiveCertificate.Data

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf0 : checkFivePlanLeaf 0 [] "1" = true := by decide +kernel
theorem leaf1 : checkFivePlanLeaf 1 [] "1" = true := by decide +kernel
theorem leaf2 : checkFivePlanLeaf 2 [] "0" = true := by decide +kernel
theorem leaf3 : checkFivePlanLeaf 3 [] "0" = true := by decide +kernel
theorem leaf4 : checkFivePlanLeaf 4 [false] "s1ss112" = true := by decide +kernel
theorem leaf5 : checkFivePlanLeaf 4 [true, false] "ss11s11" = true := by decide +kernel
theorem leaf6 : checkFivePlanLeaf 4 [true, true] "ss11s11" = true := by decide +kernel
theorem leaf7 : checkFivePlanLeaf 5 [false] "1" = true := by decide +kernel
theorem leaf8 : checkFivePlanLeaf 5 [true, false] "s11" = true := by decide +kernel
theorem leaf9 : checkFivePlanLeaf 5 [true, true] "ss11s11" = true := by decide +kernel
theorem leaf10 : checkFivePlanLeaf 6 [] "2" = true := by decide +kernel
theorem leaf11 : checkFivePlanLeaf 7 [] "2" = true := by decide +kernel
theorem leaf12 : checkFivePlanLeaf 8 [false] "s0ss11s11" = true := by decide +kernel
theorem leaf13 : checkFivePlanLeaf 8 [true] "4" = true := by decide +kernel
theorem leaf14 : checkFivePlanLeaf 9 [false] "s0ss11s11" = true := by decide +kernel
theorem leaf15 : checkFivePlanLeaf 9 [true] "0" = true := by decide +kernel
theorem leaf16 : checkFivePlanLeaf 10 [] "0" = true := by decide +kernel
theorem leaf17 : checkFivePlanLeaf 11 [] "0" = true := by decide +kernel
theorem leaf18 : checkFivePlanLeaf 12 [false, false] "ss11s11" = true := by decide +kernel
theorem leaf19 : checkFivePlanLeaf 12 [false, true, false] "ss14s14" = true := by decide +kernel
theorem leaf20 : checkFivePlanLeaf 12 [false, true, true] "ss14s14" = true := by decide +kernel
theorem leaf21 : checkFivePlanLeaf 12 [true, false] "ss44s44" = true := by decide +kernel
theorem leaf22 : checkFivePlanLeaf 12 [true, true, false] "ss444" = true := by decide +kernel
theorem leaf23 : checkFivePlanLeaf 12 [true, true, true] "ss444" = true := by decide +kernel
theorem leaf24 : checkFivePlanLeaf 13 [false, false] "ss11s11" = true := by decide +kernel
theorem leaf25 : checkFivePlanLeaf 13 [false, true] "ss11s11" = true := by decide +kernel
theorem leaf26 : checkFivePlanLeaf 13 [true] "4" = true := by decide +kernel
theorem leaf27 : checkFivePlanLeaf 14 [false] "s02" = true := by decide +kernel
theorem leaf28 : checkFivePlanLeaf 14 [true] "s0ss240" = true := by decide +kernel
theorem leaf29 : checkFivePlanLeaf 15 [] "ss024" = true := by decide +kernel
theorem leaf30 : checkFivePlanLeaf 16 [] "1" = true := by decide +kernel
theorem leaf31 : checkFivePlanLeaf 17 [] "1" = true := by decide +kernel
theorem leaf32 : checkFivePlanLeaf 18 [] "0" = true := by decide +kernel
theorem leaf33 : checkFivePlanLeaf 19 [] "0" = true := by decide +kernel
theorem leaf34 : checkFivePlanLeaf 20 [] "s1s1s11" = true := by decide +kernel
theorem leaf35 : checkFivePlanLeaf 21 [] "1" = true := by decide +kernel
theorem leaf36 : checkFivePlanLeaf 22 [] "1" = true := by decide +kernel
theorem leaf37 : checkFivePlanLeaf 23 [] "1" = true := by decide +kernel
theorem leaf38 : checkFivePlanLeaf 24 [] "ss0s110" = true := by decide +kernel
theorem leaf39 : checkFivePlanLeaf 25 [] "0" = true := by decide +kernel
theorem leaf40 : checkFivePlanLeaf 26 [] "0" = true := by decide +kernel
theorem leaf41 : checkFivePlanLeaf 27 [] "0" = true := by decide +kernel
theorem leaf42 : checkFivePlanLeaf 28 [false, false] "ss11s11" = true := by decide +kernel
theorem leaf43 : checkFivePlanLeaf 28 [false, true] "ss11s11" = true := by decide +kernel
theorem leaf44 : checkFivePlanLeaf 28 [true] "4" = true := by decide +kernel
theorem leaf45 : checkFivePlanLeaf 29 [false] "s1ss10s11" = true := by decide +kernel
theorem leaf46 : checkFivePlanLeaf 29 [true] "4" = true := by decide +kernel
theorem leaf47 : checkFivePlanLeaf 30 [] "ss0ss1104" = true := by decide +kernel
theorem leaf48 : checkFivePlanLeaf 31 [] "ss0ss1104" = true := by decide +kernel
theorem leaf49 : checkFivePlanLeaf 32 [false, false] "ss112" = true := by decide +kernel
theorem leaf50 : checkFivePlanLeaf 32 [false, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf51 : checkFivePlanLeaf 32 [false, true, false, false, true, false] "ss112" = true := by decide +kernel
theorem leaf52 : checkFivePlanLeaf 32 [false, true, false, false, true, true] "ss112" = true := by decide +kernel
theorem leaf53 : checkFivePlanLeaf 32 [false, true, false, true, false] "s1s22" = true := by decide +kernel
theorem leaf54 : checkFivePlanLeaf 32 [false, true, false, true, true] "ss12ss112" = true := by decide +kernel
theorem leaf55 : checkFivePlanLeaf 32 [false, true, true] "2" = true := by decide +kernel
theorem leaf56 : checkFivePlanLeaf 32 [true, false, false, false, false] "s1ss112" = true := by decide +kernel
theorem leaf57 : checkFivePlanLeaf 32 [true, false, false, false, true, false] "s1s11" = true := by decide +kernel
theorem leaf58 : checkFivePlanLeaf 32 [true, false, false, false, true, true] "ss11s11" = true := by decide +kernel
theorem leaf59 : checkFivePlanLeaf 32 [true, false, false, true, false] "1" = true := by decide +kernel
theorem leaf60 : checkFivePlanLeaf 32 [true, false, false, true, true] "s1ss11s11" = true := by decide +kernel
theorem leaf61 : checkFivePlanLeaf 32 [true, false, true, false] "s2s22" = true := by decide +kernel
theorem leaf62 : checkFivePlanLeaf 32 [true, false, true, true] "s2s22" = true := by decide +kernel
theorem leaf63 : checkFivePlanLeaf 32 [true, true, false, false, false, false] "ss11s21" = true := by decide +kernel
theorem leaf64 : checkFivePlanLeaf 32 [true, true, false, false, false, true, false, false] "ss12s1s22" = true := by decide +kernel
theorem leaf65 : checkFivePlanLeaf 32 [true, true, false, false, false, true, false, true] "s1s1s02" = true := by decide +kernel
theorem leaf66 : checkFivePlanLeaf 32 [true, true, false, false, false, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf67 : checkFivePlanLeaf 32 [true, true, false, false, false, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf68 : checkFivePlanLeaf 32 [true, true, false, false, true, false, false] "ss1s111" = true := by decide +kernel
theorem leaf69 : checkFivePlanLeaf 32 [true, true, false, false, true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf70 : checkFivePlanLeaf 32 [true, true, false, false, true, false, true, true] "ss12s1s22" = true := by decide +kernel
theorem leaf71 : checkFivePlanLeaf 32 [true, true, false, false, true, true, false, false, false] "ss12s22" = true := by decide +kernel
theorem leaf72 : checkFivePlanLeaf 32 [true, true, false, false, true, true, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf73 : checkFivePlanLeaf 32 [true, true, false, false, true, true, false, true, false] "s1s02" = true := by decide +kernel
theorem leaf74 : checkFivePlanLeaf 32 [true, true, false, false, true, true, false, true, true] "ss0s11s02" = true := by decide +kernel
theorem leaf75 : checkFivePlanLeaf 32 [true, true, false, false, true, true, true, false, false] "s22" = true := by decide +kernel
theorem leaf76 : checkFivePlanLeaf 32 [true, true, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf77 : checkFivePlanLeaf 32 [true, true, false, false, true, true, true, true, false] "s22" = true := by decide +kernel
theorem leaf78 : checkFivePlanLeaf 32 [true, true, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf79 : checkFivePlanLeaf 32 [true, true, false, true, false, false] "ss11s11" = true := by decide +kernel
theorem leaf80 : checkFivePlanLeaf 32 [true, true, false, true, false, true, false] "s11" = true := by decide +kernel
theorem leaf81 : checkFivePlanLeaf 32 [true, true, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
