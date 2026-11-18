import SubadditiveProphet.Budgets.FiveCertificate.Checks11

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf821 : checkFivePlanLeaf 45 [false, true, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf822 : checkFivePlanLeaf 45 [false, true, false, false, true, false, false] "0" = true := by decide +kernel
theorem leaf823 : checkFivePlanLeaf 45 [false, true, false, false, true, false, true] "sss444s44" = true := by decide +kernel
theorem leaf824 : checkFivePlanLeaf 45 [false, true, false, false, true, true, false] "0" = true := by decide +kernel
theorem leaf825 : checkFivePlanLeaf 45 [false, true, false, false, true, true, true, false] "sss42s224" = true := by decide +kernel
theorem leaf826 : checkFivePlanLeaf 45 [false, true, false, false, true, true, true, true] "ss444" = true := by decide +kernel
theorem leaf827 : checkFivePlanLeaf 45 [false, true, false, true, false, false, false] "0" = true := by decide +kernel
theorem leaf828 : checkFivePlanLeaf 45 [false, true, false, true, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf829 : checkFivePlanLeaf 45 [false, true, false, true, false, false, true, false, true] "ss42s22" = true := by decide +kernel
theorem leaf830 : checkFivePlanLeaf 45 [false, true, false, true, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf831 : checkFivePlanLeaf 45 [false, true, false, true, false, false, true, true, true] "s4s42" = true := by decide +kernel
theorem leaf832 : checkFivePlanLeaf 45 [false, true, false, true, false, true, false] "0" = true := by decide +kernel
theorem leaf833 : checkFivePlanLeaf 45 [false, true, false, true, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf834 : checkFivePlanLeaf 45 [false, true, false, true, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf835 : checkFivePlanLeaf 45 [false, true, false, true, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf836 : checkFivePlanLeaf 45 [false, true, false, true, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf837 : checkFivePlanLeaf 45 [false, true, false, true, true, false] "s0ss44s44" = true := by decide +kernel
theorem leaf838 : checkFivePlanLeaf 45 [false, true, false, true, true, true] "s0ss44s44" = true := by decide +kernel
theorem leaf839 : checkFivePlanLeaf 45 [false, true, true, false, false, false] "ss222" = true := by decide +kernel
theorem leaf840 : checkFivePlanLeaf 45 [false, true, true, false, false, true, false] "sss22s222" = true := by decide +kernel
theorem leaf841 : checkFivePlanLeaf 45 [false, true, true, false, false, true, true] "2" = true := by decide +kernel
theorem leaf842 : checkFivePlanLeaf 45 [false, true, true, false, true, false, false] "sss224s44" = true := by decide +kernel
theorem leaf843 : checkFivePlanLeaf 45 [false, true, true, false, true, false, true] "2" = true := by decide +kernel
theorem leaf844 : checkFivePlanLeaf 45 [false, true, true, false, true, true] "ssss22422" = true := by decide +kernel
theorem leaf845 : checkFivePlanLeaf 45 [false, true, true, true, false, false] "ss222" = true := by decide +kernel
theorem leaf846 : checkFivePlanLeaf 45 [false, true, true, true, false, true] "ss222" = true := by decide +kernel
theorem leaf847 : checkFivePlanLeaf 45 [false, true, true, true, true, false] "sss44s442" = true := by decide +kernel
theorem leaf848 : checkFivePlanLeaf 45 [false, true, true, true, true, true] "ss222" = true := by decide +kernel
theorem leaf849 : checkFivePlanLeaf 45 [true, false, false] "ss44s44" = true := by decide +kernel
theorem leaf850 : checkFivePlanLeaf 45 [true, false, true] "ss44s44" = true := by decide +kernel
theorem leaf851 : checkFivePlanLeaf 45 [true, true, false] "ss44s44" = true := by decide +kernel
theorem leaf852 : checkFivePlanLeaf 45 [true, true, true] "ss44s44" = true := by decide +kernel
theorem leaf853 : checkFivePlanLeaf 46 [] "ss22s22" = true := by decide +kernel
theorem leaf854 : checkFivePlanLeaf 47 [] "ss22s22" = true := by decide +kernel
theorem leaf855 : checkFivePlanLeaf 48 [false] "s1ss11s11" = true := by decide +kernel
theorem leaf856 : checkFivePlanLeaf 48 [true, false] "ss11s11" = true := by decide +kernel
theorem leaf857 : checkFivePlanLeaf 48 [true, true, false, false] "s1s1s0s11" = true := by decide +kernel
theorem leaf858 : checkFivePlanLeaf 48 [true, true, false, true] "1" = true := by decide +kernel
theorem leaf859 : checkFivePlanLeaf 48 [true, true, true] "ss1s121" = true := by decide +kernel
theorem leaf860 : checkFivePlanLeaf 49 [false] "1" = true := by decide +kernel
theorem leaf861 : checkFivePlanLeaf 49 [true] "s1ss11s11" = true := by decide +kernel
theorem leaf862 : checkFivePlanLeaf 50 [] "s2s22" = true := by decide +kernel
theorem leaf863 : checkFivePlanLeaf 51 [] "2" = true := by decide +kernel
theorem leaf864 : checkFivePlanLeaf 52 [false, false, false, false, false, false] "s12" = true := by decide +kernel
theorem leaf865 : checkFivePlanLeaf 52 [false, false, false, false, false, true] "s1ss2s221" = true := by decide +kernel
theorem leaf866 : checkFivePlanLeaf 52 [false, false, false, false, true, false] "s1s11" = true := by decide +kernel
theorem leaf867 : checkFivePlanLeaf 52 [false, false, false, false, true, true, false] "s10" = true := by decide +kernel
theorem leaf868 : checkFivePlanLeaf 52 [false, false, false, false, true, true, true] "sss22s221" = true := by decide +kernel
theorem leaf869 : checkFivePlanLeaf 52 [false, false, false, true, false] "s1s12" = true := by decide +kernel
theorem leaf870 : checkFivePlanLeaf 52 [false, false, false, true, true] "s1s0s11" = true := by decide +kernel
theorem leaf871 : checkFivePlanLeaf 52 [false, false, true, false] "s2s22" = true := by decide +kernel
theorem leaf872 : checkFivePlanLeaf 52 [false, false, true, true] "s2s22" = true := by decide +kernel
theorem leaf873 : checkFivePlanLeaf 52 [false, true, false, false, false, false, false] "s11" = true := by decide +kernel
theorem leaf874 : checkFivePlanLeaf 52 [false, true, false, false, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf875 : checkFivePlanLeaf 52 [false, true, false, false, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf876 : checkFivePlanLeaf 52 [false, true, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf877 : checkFivePlanLeaf 52 [false, true, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf878 : checkFivePlanLeaf 52 [false, true, false, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf879 : checkFivePlanLeaf 52 [false, true, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf880 : checkFivePlanLeaf 52 [false, true, false, false, true, false, false] "ss100" = true := by decide +kernel
theorem leaf881 : checkFivePlanLeaf 52 [false, true, false, false, true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf882 : checkFivePlanLeaf 52 [false, true, false, false, true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf883 : checkFivePlanLeaf 52 [false, true, false, false, true, true, false] "sss2200" = true := by decide +kernel
theorem leaf884 : checkFivePlanLeaf 52 [false, true, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf885 : checkFivePlanLeaf 52 [false, true, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf886 : checkFivePlanLeaf 52 [false, true, false, true, false, false, false] "1" = true := by decide +kernel
theorem leaf887 : checkFivePlanLeaf 52 [false, true, false, true, false, false, true] "sss22s221" = true := by decide +kernel
theorem leaf888 : checkFivePlanLeaf 52 [false, true, false, true, false, true, false] "s10" = true := by decide +kernel
theorem leaf889 : checkFivePlanLeaf 52 [false, true, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
