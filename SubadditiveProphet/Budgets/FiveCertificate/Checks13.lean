import SubadditiveProphet.Budgets.FiveCertificate.Checks12

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf890 : checkFivePlanLeaf 52 [false, true, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf891 : checkFivePlanLeaf 52 [false, true, false, true, true, false, false] "0" = true := by decide +kernel
theorem leaf892 : checkFivePlanLeaf 52 [false, true, false, true, true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf893 : checkFivePlanLeaf 52 [false, true, false, true, true, false, true, true] "ss12s12" = true := by decide +kernel
theorem leaf894 : checkFivePlanLeaf 52 [false, true, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf895 : checkFivePlanLeaf 52 [false, true, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf896 : checkFivePlanLeaf 52 [false, true, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf897 : checkFivePlanLeaf 52 [false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf898 : checkFivePlanLeaf 52 [false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf899 : checkFivePlanLeaf 52 [true, false, false, false, false, false] "s0s11" = true := by decide +kernel
theorem leaf900 : checkFivePlanLeaf 52 [true, false, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf901 : checkFivePlanLeaf 52 [true, false, false, false, false, true, true, false, false] "s22" = true := by decide +kernel
theorem leaf902 : checkFivePlanLeaf 52 [true, false, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf903 : checkFivePlanLeaf 52 [true, false, false, false, false, true, true, true] "ss12s12" = true := by decide +kernel
theorem leaf904 : checkFivePlanLeaf 52 [true, false, false, false, true, false, false] "0" = true := by decide +kernel
theorem leaf905 : checkFivePlanLeaf 52 [true, false, false, false, true, false, true] "ss1s1s121" = true := by decide +kernel
theorem leaf906 : checkFivePlanLeaf 52 [true, false, false, false, true, true, false] "0" = true := by decide +kernel
theorem leaf907 : checkFivePlanLeaf 52 [true, false, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf908 : checkFivePlanLeaf 52 [true, false, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf909 : checkFivePlanLeaf 52 [true, false, false, false, true, true, true, true, false] "s1s22" = true := by decide +kernel
theorem leaf910 : checkFivePlanLeaf 52 [true, false, false, false, true, true, true, true, true] "ss12s22" = true := by decide +kernel
theorem leaf911 : checkFivePlanLeaf 52 [true, false, false, true, false, false] "s0s11" = true := by decide +kernel
theorem leaf912 : checkFivePlanLeaf 52 [true, false, false, true, false, true] "s0s11" = true := by decide +kernel
theorem leaf913 : checkFivePlanLeaf 52 [true, false, false, true, true, false] "s0s11" = true := by decide +kernel
theorem leaf914 : checkFivePlanLeaf 52 [true, false, false, true, true, true] "s0ss1s111" = true := by decide +kernel
theorem leaf915 : checkFivePlanLeaf 52 [true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf916 : checkFivePlanLeaf 52 [true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf917 : checkFivePlanLeaf 52 [true, true, false, false, false, false, false] "0" = true := by decide +kernel
theorem leaf918 : checkFivePlanLeaf 52 [true, true, false, false, false, false, true, false, false] "s22" = true := by decide +kernel
theorem leaf919 : checkFivePlanLeaf 52 [true, true, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf920 : checkFivePlanLeaf 52 [true, true, false, false, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf921 : checkFivePlanLeaf 52 [true, true, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf922 : checkFivePlanLeaf 52 [true, true, false, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf923 : checkFivePlanLeaf 52 [true, true, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf924 : checkFivePlanLeaf 52 [true, true, false, false, true, false, false] "0" = true := by decide +kernel
theorem leaf925 : checkFivePlanLeaf 52 [true, true, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf926 : checkFivePlanLeaf 52 [true, true, false, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf927 : checkFivePlanLeaf 52 [true, true, false, false, true, false, true, true, false] "ss222" = true := by decide +kernel
theorem leaf928 : checkFivePlanLeaf 52 [true, true, false, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf929 : checkFivePlanLeaf 52 [true, true, false, false, true, true, false] "0" = true := by decide +kernel
theorem leaf930 : checkFivePlanLeaf 52 [true, true, false, false, true, true, true, false, false] "ss222" = true := by decide +kernel
theorem leaf931 : checkFivePlanLeaf 52 [true, true, false, false, true, true, true, false, true] "ss222" = true := by decide +kernel
theorem leaf932 : checkFivePlanLeaf 52 [true, true, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf933 : checkFivePlanLeaf 52 [true, true, false, true, false, false, false] "0" = true := by decide +kernel
theorem leaf934 : checkFivePlanLeaf 52 [true, true, false, true, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf935 : checkFivePlanLeaf 52 [true, true, false, true, false, false, true, true] "ss12s12" = true := by decide +kernel
theorem leaf936 : checkFivePlanLeaf 52 [true, true, false, true, false, true, false] "0" = true := by decide +kernel
theorem leaf937 : checkFivePlanLeaf 52 [true, true, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf938 : checkFivePlanLeaf 52 [true, true, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf939 : checkFivePlanLeaf 52 [true, true, false, true, true, false, false] "0" = true := by decide +kernel
theorem leaf940 : checkFivePlanLeaf 52 [true, true, false, true, true, false, true, false] "ss22ss022" = true := by decide +kernel
theorem leaf941 : checkFivePlanLeaf 52 [true, true, false, true, true, false, true, true] "ss12s12" = true := by decide +kernel
theorem leaf942 : checkFivePlanLeaf 52 [true, true, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf943 : checkFivePlanLeaf 52 [true, true, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf944 : checkFivePlanLeaf 52 [true, true, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf945 : checkFivePlanLeaf 52 [true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf946 : checkFivePlanLeaf 52 [true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf947 : checkFivePlanLeaf 53 [false, false] "ss11s21" = true := by decide +kernel
theorem leaf948 : checkFivePlanLeaf 53 [false, true, false, false, false, false] "s02" = true := by decide +kernel
theorem leaf949 : checkFivePlanLeaf 53 [false, true, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf950 : checkFivePlanLeaf 53 [false, true, false, false, false, true, true] "sss22s222" = true := by decide +kernel
theorem leaf951 : checkFivePlanLeaf 53 [false, true, false, false, true, false] "s0s11" = true := by decide +kernel
theorem leaf952 : checkFivePlanLeaf 53 [false, true, false, false, true, true, false] "0" = true := by decide +kernel
theorem leaf953 : checkFivePlanLeaf 53 [false, true, false, false, true, true, true] "sss22s222" = true := by decide +kernel
theorem leaf954 : checkFivePlanLeaf 53 [false, true, false, true, false] "s1s02" = true := by decide +kernel
theorem leaf955 : checkFivePlanLeaf 53 [false, true, false, true, true] "s1s02" = true := by decide +kernel
theorem leaf956 : checkFivePlanLeaf 53 [false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf957 : checkFivePlanLeaf 53 [false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf958 : checkFivePlanLeaf 53 [true, false, false, false, false] "s11" = true := by decide +kernel
theorem leaf959 : checkFivePlanLeaf 53 [true, false, false, false, true] "s1s0s11" = true := by decide +kernel
theorem leaf960 : checkFivePlanLeaf 53 [true, false, false, true] "1" = true := by decide +kernel
theorem leaf961 : checkFivePlanLeaf 53 [true, false, true] "sss22s221" = true := by decide +kernel
theorem leaf962 : checkFivePlanLeaf 53 [true, true, false, false, false, false] "s0s11" = true := by decide +kernel
theorem leaf963 : checkFivePlanLeaf 53 [true, true, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf964 : checkFivePlanLeaf 53 [true, true, false, false, false, true, true] "sss22s222" = true := by decide +kernel
theorem leaf965 : checkFivePlanLeaf 53 [true, true, false, false, true, false] "s0s11" = true := by decide +kernel
theorem leaf966 : checkFivePlanLeaf 53 [true, true, false, false, true, true, false] "0" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
