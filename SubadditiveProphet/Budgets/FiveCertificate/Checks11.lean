import SubadditiveProphet.Budgets.FiveCertificate.Checks10

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf750 : checkFivePlanLeaf 44 [false, true, true, false, false] "ss22ss222" = true := by decide +kernel
theorem leaf751 : checkFivePlanLeaf 44 [false, true, true, false, true, false] "ss2s2s222" = true := by decide +kernel
theorem leaf752 : checkFivePlanLeaf 44 [false, true, true, false, true, true] "ss222" = true := by decide +kernel
theorem leaf753 : checkFivePlanLeaf 44 [false, true, true, true, false, false] "ss222" = true := by decide +kernel
theorem leaf754 : checkFivePlanLeaf 44 [false, true, true, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf755 : checkFivePlanLeaf 44 [false, true, true, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf756 : checkFivePlanLeaf 44 [false, true, true, true, false, true, true] "2" = true := by decide +kernel
theorem leaf757 : checkFivePlanLeaf 44 [false, true, true, true, true, false, false] "ss24ss224" = true := by decide +kernel
theorem leaf758 : checkFivePlanLeaf 44 [false, true, true, true, true, false, true] "2" = true := by decide +kernel
theorem leaf759 : checkFivePlanLeaf 44 [false, true, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf760 : checkFivePlanLeaf 44 [false, true, true, true, true, true, false, true] "ss224" = true := by decide +kernel
theorem leaf761 : checkFivePlanLeaf 44 [false, true, true, true, true, true, true] "2" = true := by decide +kernel
theorem leaf762 : checkFivePlanLeaf 44 [true, false, false] "sss444s44" = true := by decide +kernel
theorem leaf763 : checkFivePlanLeaf 44 [true, false, true, false] "ss4ss4424" = true := by decide +kernel
theorem leaf764 : checkFivePlanLeaf 44 [true, false, true, true] "s44" = true := by decide +kernel
theorem leaf765 : checkFivePlanLeaf 44 [true, true, false, false, false, false] "s4ss444" = true := by decide +kernel
theorem leaf766 : checkFivePlanLeaf 44 [true, true, false, false, false, true] "s4ss44s44" = true := by decide +kernel
theorem leaf767 : checkFivePlanLeaf 44 [true, true, false, false, true] "4" = true := by decide +kernel
theorem leaf768 : checkFivePlanLeaf 44 [true, true, false, true] "ss4s0s444" = true := by decide +kernel
theorem leaf769 : checkFivePlanLeaf 44 [true, true, true, false, false, false] "sss44s442" = true := by decide +kernel
theorem leaf770 : checkFivePlanLeaf 44 [true, true, true, false, false, true] "ss222" = true := by decide +kernel
theorem leaf771 : checkFivePlanLeaf 44 [true, true, true, false, true] "4" = true := by decide +kernel
theorem leaf772 : checkFivePlanLeaf 44 [true, true, true, true, false, false] "4" = true := by decide +kernel
theorem leaf773 : checkFivePlanLeaf 44 [true, true, true, true, false, true] "sss44s442" = true := by decide +kernel
theorem leaf774 : checkFivePlanLeaf 44 [true, true, true, true, true] "4" = true := by decide +kernel
theorem leaf775 : checkFivePlanLeaf 45 [false, false, false, false, false, false, false] "0" = true := by decide +kernel
theorem leaf776 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, false, false, false] "sss1412" = true := by decide +kernel
theorem leaf777 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, false, false, true] "sss24s242" = true := by decide +kernel
theorem leaf778 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, false, true, false] "s4ss444" = true := by decide +kernel
theorem leaf779 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, false, true, true, false] "ss444" = true := by decide +kernel
theorem leaf780 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, false, true, true, true] "ss44s44" = true := by decide +kernel
theorem leaf781 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, true, false, false] "ss11s22" = true := by decide +kernel
theorem leaf782 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, true, false, true] "sss2412" = true := by decide +kernel
theorem leaf783 : checkFivePlanLeaf 45 [false, false, false, false, false, false, true, true, true] "s44" = true := by decide +kernel
theorem leaf784 : checkFivePlanLeaf 45 [false, false, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf785 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf786 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, false, true, false, false] "ss44s44" = true := by decide +kernel
theorem leaf787 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, false, true, false, true] "s22" = true := by decide +kernel
theorem leaf788 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, false, true, true] "ss222" = true := by decide +kernel
theorem leaf789 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf790 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, true, true, false] "s4s24" = true := by decide +kernel
theorem leaf791 : checkFivePlanLeaf 45 [false, false, false, false, false, true, true, true, true, true] "ss242" = true := by decide +kernel
theorem leaf792 : checkFivePlanLeaf 45 [false, false, false, false, true, false] "s0ss44s44" = true := by decide +kernel
theorem leaf793 : checkFivePlanLeaf 45 [false, false, false, false, true, true] "s0ss44s44" = true := by decide +kernel
theorem leaf794 : checkFivePlanLeaf 45 [false, false, false, true, false, false, false] "0" = true := by decide +kernel
theorem leaf795 : checkFivePlanLeaf 45 [false, false, false, true, false, false, true, false, false, false] "ss11s11" = true := by decide +kernel
theorem leaf796 : checkFivePlanLeaf 45 [false, false, false, true, false, false, true, false, false, true] "ss112" = true := by decide +kernel
theorem leaf797 : checkFivePlanLeaf 45 [false, false, false, true, false, false, true, false, true] "4" = true := by decide +kernel
theorem leaf798 : checkFivePlanLeaf 45 [false, false, false, true, false, false, true, true, false] "ss12ss112" = true := by decide +kernel
theorem leaf799 : checkFivePlanLeaf 45 [false, false, false, true, false, false, true, true, true] "4" = true := by decide +kernel
theorem leaf800 : checkFivePlanLeaf 45 [false, false, false, true, false, true, false] "0" = true := by decide +kernel
theorem leaf801 : checkFivePlanLeaf 45 [false, false, false, true, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf802 : checkFivePlanLeaf 45 [false, false, false, true, false, true, true, false, true] "s4s42" = true := by decide +kernel
theorem leaf803 : checkFivePlanLeaf 45 [false, false, false, true, false, true, true, true] "sss22s224" = true := by decide +kernel
theorem leaf804 : checkFivePlanLeaf 45 [false, false, false, true, true] "s4s0ss444" = true := by decide +kernel
theorem leaf805 : checkFivePlanLeaf 45 [false, false, true, false, false, false] "ss222" = true := by decide +kernel
theorem leaf806 : checkFivePlanLeaf 45 [false, false, true, false, false, true] "ss222" = true := by decide +kernel
theorem leaf807 : checkFivePlanLeaf 45 [false, false, true, false, true, false] "sss44s442" = true := by decide +kernel
theorem leaf808 : checkFivePlanLeaf 45 [false, false, true, false, true, true] "sss44s442" = true := by decide +kernel
theorem leaf809 : checkFivePlanLeaf 45 [false, false, true, true, false, false] "ss222" = true := by decide +kernel
theorem leaf810 : checkFivePlanLeaf 45 [false, false, true, true, false, true] "ss222" = true := by decide +kernel
theorem leaf811 : checkFivePlanLeaf 45 [false, false, true, true, true] "s4sss4442" = true := by decide +kernel
theorem leaf812 : checkFivePlanLeaf 45 [false, true, false, false, false, false, false] "0" = true := by decide +kernel
theorem leaf813 : checkFivePlanLeaf 45 [false, true, false, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf814 : checkFivePlanLeaf 45 [false, true, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf815 : checkFivePlanLeaf 45 [false, true, false, false, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf816 : checkFivePlanLeaf 45 [false, true, false, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf817 : checkFivePlanLeaf 45 [false, true, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf818 : checkFivePlanLeaf 45 [false, true, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf819 : checkFivePlanLeaf 45 [false, true, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf820 : checkFivePlanLeaf 45 [false, true, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
