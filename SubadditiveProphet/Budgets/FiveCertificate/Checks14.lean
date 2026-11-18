import SubadditiveProphet.Budgets.FiveCertificate.Checks13

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf967 : checkFivePlanLeaf 53 [true, true, false, false, true, true, true] "sss22s222" = true := by decide +kernel
theorem leaf968 : checkFivePlanLeaf 53 [true, true, false, true, false] "s1s02" = true := by decide +kernel
theorem leaf969 : checkFivePlanLeaf 53 [true, true, false, true, true] "s1s02" = true := by decide +kernel
theorem leaf970 : checkFivePlanLeaf 53 [true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf971 : checkFivePlanLeaf 53 [true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf972 : checkFivePlanLeaf 54 [] "ss22s22" = true := by decide +kernel
theorem leaf973 : checkFivePlanLeaf 55 [] "2" = true := by decide +kernel
theorem leaf974 : checkFivePlanLeaf 56 [false, false] "ss11s11" = true := by decide +kernel
theorem leaf975 : checkFivePlanLeaf 56 [false, true, false, false, false, false] "s0s11" = true := by decide +kernel
theorem leaf976 : checkFivePlanLeaf 56 [false, true, false, false, false, true] "s0s11" = true := by decide +kernel
theorem leaf977 : checkFivePlanLeaf 56 [false, true, false, false, true] "4" = true := by decide +kernel
theorem leaf978 : checkFivePlanLeaf 56 [false, true, false, true] "ss1s0s114" = true := by decide +kernel
theorem leaf979 : checkFivePlanLeaf 56 [false, true, true, false, false, false] "ss112" = true := by decide +kernel
theorem leaf980 : checkFivePlanLeaf 56 [false, true, true, false, false, true] "ss112" = true := by decide +kernel
theorem leaf981 : checkFivePlanLeaf 56 [false, true, true, false, true] "4" = true := by decide +kernel
theorem leaf982 : checkFivePlanLeaf 56 [false, true, true, true] "ss1ss1124" = true := by decide +kernel
theorem leaf983 : checkFivePlanLeaf 56 [true] "4" = true := by decide +kernel
theorem leaf984 : checkFivePlanLeaf 57 [false, false] "ss10s11" = true := by decide +kernel
theorem leaf985 : checkFivePlanLeaf 57 [false, true] "ss10s11" = true := by decide +kernel
theorem leaf986 : checkFivePlanLeaf 57 [true] "4" = true := by decide +kernel
theorem leaf987 : checkFivePlanLeaf 58 [] "ss224" = true := by decide +kernel
theorem leaf988 : checkFivePlanLeaf 59 [] "ss224" = true := by decide +kernel
theorem leaf989 : checkFivePlanLeaf 60 [false, false, false, false, false, false, false] "0" = true := by decide +kernel
theorem leaf990 : checkFivePlanLeaf 60 [false, false, false, false, false, false, true, false] "ss4s424" = true := by decide +kernel
theorem leaf991 : checkFivePlanLeaf 60 [false, false, false, false, false, false, true, true] "s44" = true := by decide +kernel
theorem leaf992 : checkFivePlanLeaf 60 [false, false, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf993 : checkFivePlanLeaf 60 [false, false, false, false, false, true, true, false] "sss42s224" = true := by decide +kernel
theorem leaf994 : checkFivePlanLeaf 60 [false, false, false, false, false, true, true, true] "ss4s024" = true := by decide +kernel
theorem leaf995 : checkFivePlanLeaf 60 [false, false, false, false, true] "4" = true := by decide +kernel
theorem leaf996 : checkFivePlanLeaf 60 [false, false, false, true, false, false] "s0s11" = true := by decide +kernel
theorem leaf997 : checkFivePlanLeaf 60 [false, false, false, true, false, true] "s0ss441" = true := by decide +kernel
theorem leaf998 : checkFivePlanLeaf 60 [false, false, false, true, true] "4" = true := by decide +kernel
theorem leaf999 : checkFivePlanLeaf 60 [false, false, true, false, false, false] "ss222" = true := by decide +kernel
theorem leaf1000 : checkFivePlanLeaf 60 [false, false, true, false, false, true] "ss222" = true := by decide +kernel
theorem leaf1001 : checkFivePlanLeaf 60 [false, false, true, false, true] "4" = true := by decide +kernel
theorem leaf1002 : checkFivePlanLeaf 60 [false, false, true, true] "ss224" = true := by decide +kernel
theorem leaf1003 : checkFivePlanLeaf 60 [false, true, false, false, false, false, false] "0" = true := by decide +kernel
theorem leaf1004 : checkFivePlanLeaf 60 [false, true, false, false, false, false, true, false] "sss22s224" = true := by decide +kernel
theorem leaf1005 : checkFivePlanLeaf 60 [false, true, false, false, false, false, true, true] "sss02s024" = true := by decide +kernel
theorem leaf1006 : checkFivePlanLeaf 60 [false, true, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf1007 : checkFivePlanLeaf 60 [false, true, false, false, false, true, true, false] "sss222s44" = true := by decide +kernel
theorem leaf1008 : checkFivePlanLeaf 60 [false, true, false, false, false, true, true, true] "sss0224" = true := by decide +kernel
theorem leaf1009 : checkFivePlanLeaf 60 [false, true, false, false, true] "s4s0ss444" = true := by decide +kernel
theorem leaf1010 : checkFivePlanLeaf 60 [false, true, false, true, false, false, false] "0" = true := by decide +kernel
theorem leaf1011 : checkFivePlanLeaf 60 [false, true, false, true, false, false, true] "sss444s44" = true := by decide +kernel
theorem leaf1012 : checkFivePlanLeaf 60 [false, true, false, true, false, true, false] "0" = true := by decide +kernel
theorem leaf1013 : checkFivePlanLeaf 60 [false, true, false, true, false, true, true] "sss224s44" = true := by decide +kernel
theorem leaf1014 : checkFivePlanLeaf 60 [false, true, false, true, true] "4" = true := by decide +kernel
theorem leaf1015 : checkFivePlanLeaf 60 [false, true, true, false, false] "s22" = true := by decide +kernel
theorem leaf1016 : checkFivePlanLeaf 60 [false, true, true, false, true] "sss2422" = true := by decide +kernel
theorem leaf1017 : checkFivePlanLeaf 60 [false, true, true, true] "ss224" = true := by decide +kernel
theorem leaf1018 : checkFivePlanLeaf 60 [true, false, false] "ss444" = true := by decide +kernel
theorem leaf1019 : checkFivePlanLeaf 60 [true, false, true] "ss444" = true := by decide +kernel
theorem leaf1020 : checkFivePlanLeaf 60 [true, true, false] "ss444" = true := by decide +kernel
theorem leaf1021 : checkFivePlanLeaf 60 [true, true, true] "ss44s44" = true := by decide +kernel
theorem leaf1022 : checkFivePlanLeaf 61 [false, false, false, false] "ss1s0s110" = true := by decide +kernel
theorem leaf1023 : checkFivePlanLeaf 61 [false, false, false, true] "0" = true := by decide +kernel
theorem leaf1024 : checkFivePlanLeaf 61 [false, false, true] "sss2241" = true := by decide +kernel
theorem leaf1025 : checkFivePlanLeaf 61 [false, true, false, false, false, false] "s0ss441" = true := by decide +kernel
theorem leaf1026 : checkFivePlanLeaf 61 [false, true, false, false, false, true] "s0ss442" = true := by decide +kernel
theorem leaf1027 : checkFivePlanLeaf 61 [false, true, false, false, true] "0" = true := by decide +kernel
theorem leaf1028 : checkFivePlanLeaf 61 [false, true, false, true] "0" = true := by decide +kernel
theorem leaf1029 : checkFivePlanLeaf 61 [false, true, true, false] "ss224" = true := by decide +kernel
theorem leaf1030 : checkFivePlanLeaf 61 [false, true, true, true] "ss224" = true := by decide +kernel
theorem leaf1031 : checkFivePlanLeaf 61 [true] "4" = true := by decide +kernel
theorem leaf1032 : checkFivePlanLeaf 62 [] "ss22s22" = true := by decide +kernel
theorem leaf1033 : checkFivePlanLeaf 63 [] "2" = true := by decide +kernel
theorem leaf1034 : checkFivePlanLeaf 64 [] "0" = true := by decide +kernel
theorem leaf1035 : checkFivePlanLeaf 65 [] "0" = true := by decide +kernel
theorem leaf1036 : checkFivePlanLeaf 66 [] "0" = true := by decide +kernel
theorem leaf1037 : checkFivePlanLeaf 67 [] "0" = true := by decide +kernel
theorem leaf1038 : checkFivePlanLeaf 68 [] "s44" = true := by decide +kernel
theorem leaf1039 : checkFivePlanLeaf 69 [] "s44" = true := by decide +kernel
theorem leaf1040 : checkFivePlanLeaf 70 [] "s44" = true := by decide +kernel
theorem leaf1041 : checkFivePlanLeaf 71 [] "s44" = true := by decide +kernel
theorem leaf1042 : checkFivePlanLeaf 72 [] "0" = true := by decide +kernel
theorem leaf1043 : checkFivePlanLeaf 73 [] "0" = true := by decide +kernel
theorem leaf1044 : checkFivePlanLeaf 74 [] "0" = true := by decide +kernel
theorem leaf1045 : checkFivePlanLeaf 75 [] "0" = true := by decide +kernel
theorem leaf1046 : checkFivePlanLeaf 76 [] "4" = true := by decide +kernel
theorem leaf1047 : checkFivePlanLeaf 77 [] "4" = true := by decide +kernel
theorem leaf1048 : checkFivePlanLeaf 78 [] "4" = true := by decide +kernel
theorem leaf1049 : checkFivePlanLeaf 79 [] "4" = true := by decide +kernel
theorem leaf1050 : checkFivePlanLeaf 80 [] "0" = true := by decide +kernel
theorem leaf1051 : checkFivePlanLeaf 81 [] "0" = true := by decide +kernel
theorem leaf1052 : checkFivePlanLeaf 82 [] "0" = true := by decide +kernel
theorem leaf1053 : checkFivePlanLeaf 83 [] "0" = true := by decide +kernel
theorem leaf1054 : checkFivePlanLeaf 84 [] "s44" = true := by decide +kernel
theorem leaf1055 : checkFivePlanLeaf 85 [] "s40" = true := by decide +kernel
theorem leaf1056 : checkFivePlanLeaf 86 [] "s44" = true := by decide +kernel
theorem leaf1057 : checkFivePlanLeaf 87 [] "4" = true := by decide +kernel
theorem leaf1058 : checkFivePlanLeaf 88 [] "0" = true := by decide +kernel
theorem leaf1059 : checkFivePlanLeaf 89 [] "0" = true := by decide +kernel
theorem leaf1060 : checkFivePlanLeaf 90 [] "0" = true := by decide +kernel
theorem leaf1061 : checkFivePlanLeaf 91 [] "0" = true := by decide +kernel
theorem leaf1062 : checkFivePlanLeaf 92 [] "0" = true := by decide +kernel
theorem leaf1063 : checkFivePlanLeaf 93 [] "0" = true := by decide +kernel
theorem leaf1064 : checkFivePlanLeaf 94 [] "0" = true := by decide +kernel
theorem leaf1065 : checkFivePlanLeaf 95 [] "0" = true := by decide +kernel
theorem leaf1066 : checkFivePlanLeaf 96 [] "s44" = true := by decide +kernel
theorem leaf1067 : checkFivePlanLeaf 97 [] "s44" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
