import SubadditiveProphet.Budgets.FiveCertificate.Checks9

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf686 : checkFivePlanLeaf 44 [false, false, false, true, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf687 : checkFivePlanLeaf 44 [false, false, false, true, false, true, true, true, true, false] "sss44s442" = true := by decide +kernel
theorem leaf688 : checkFivePlanLeaf 44 [false, false, false, true, false, true, true, true, true, true] "s22" = true := by decide +kernel
theorem leaf689 : checkFivePlanLeaf 44 [false, false, false, true, true, false] "s0ss44s44" = true := by decide +kernel
theorem leaf690 : checkFivePlanLeaf 44 [false, false, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf691 : checkFivePlanLeaf 44 [false, false, false, true, true, true, true, false, false] "ss4s24s42" = true := by decide +kernel
theorem leaf692 : checkFivePlanLeaf 44 [false, false, false, true, true, true, true, false, true] "4" = true := by decide +kernel
theorem leaf693 : checkFivePlanLeaf 44 [false, false, false, true, true, true, true, true] "s44" = true := by decide +kernel
theorem leaf694 : checkFivePlanLeaf 44 [false, false, true, false, false] "s22" = true := by decide +kernel
theorem leaf695 : checkFivePlanLeaf 44 [false, false, true, false, true, false] "ss2s242" = true := by decide +kernel
theorem leaf696 : checkFivePlanLeaf 44 [false, false, true, false, true, true] "ss2s242" = true := by decide +kernel
theorem leaf697 : checkFivePlanLeaf 44 [false, false, true, true, false, false] "ss222" = true := by decide +kernel
theorem leaf698 : checkFivePlanLeaf 44 [false, false, true, true, false, true] "ss222" = true := by decide +kernel
theorem leaf699 : checkFivePlanLeaf 44 [false, false, true, true, true, false] "sss44s442" = true := by decide +kernel
theorem leaf700 : checkFivePlanLeaf 44 [false, false, true, true, true, true, false] "ss24ss224" = true := by decide +kernel
theorem leaf701 : checkFivePlanLeaf 44 [false, false, true, true, true, true, true] "2" = true := by decide +kernel
theorem leaf702 : checkFivePlanLeaf 44 [false, true, false, false, false, false, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf703 : checkFivePlanLeaf 44 [false, true, false, false, false, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf704 : checkFivePlanLeaf 44 [false, true, false, false, false, false, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf705 : checkFivePlanLeaf 44 [false, true, false, false, false, false, false, true, true] "ss02s02" = true := by decide +kernel
theorem leaf706 : checkFivePlanLeaf 44 [false, true, false, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf707 : checkFivePlanLeaf 44 [false, true, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf708 : checkFivePlanLeaf 44 [false, true, false, false, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf709 : checkFivePlanLeaf 44 [false, true, false, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf710 : checkFivePlanLeaf 44 [false, true, false, false, false, true, false, false, false] "ss022" = true := by decide +kernel
theorem leaf711 : checkFivePlanLeaf 44 [false, true, false, false, false, true, false, false, true] "ss022" = true := by decide +kernel
theorem leaf712 : checkFivePlanLeaf 44 [false, true, false, false, false, true, false, true, false] "ss022" = true := by decide +kernel
theorem leaf713 : checkFivePlanLeaf 44 [false, true, false, false, false, true, false, true, true] "ss022" = true := by decide +kernel
theorem leaf714 : checkFivePlanLeaf 44 [false, true, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf715 : checkFivePlanLeaf 44 [false, true, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf716 : checkFivePlanLeaf 44 [false, true, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf717 : checkFivePlanLeaf 44 [false, true, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf718 : checkFivePlanLeaf 44 [false, true, false, false, true, false, false, false] "sss02s024" = true := by decide +kernel
theorem leaf719 : checkFivePlanLeaf 44 [false, true, false, false, true, false, false, true] "sss02s020" = true := by decide +kernel
theorem leaf720 : checkFivePlanLeaf 44 [false, true, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf721 : checkFivePlanLeaf 44 [false, true, false, false, true, false, true, false, true] "ss42s22" = true := by decide +kernel
theorem leaf722 : checkFivePlanLeaf 44 [false, true, false, false, true, false, true, true] "sss22s224" = true := by decide +kernel
theorem leaf723 : checkFivePlanLeaf 44 [false, true, false, false, true, true, false, false] "sss0224" = true := by decide +kernel
theorem leaf724 : checkFivePlanLeaf 44 [false, true, false, false, true, true, false, true] "sss0220" = true := by decide +kernel
theorem leaf725 : checkFivePlanLeaf 44 [false, true, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf726 : checkFivePlanLeaf 44 [false, true, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf727 : checkFivePlanLeaf 44 [false, true, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf728 : checkFivePlanLeaf 44 [false, true, false, false, true, true, true, true, true] "ss42s22" = true := by decide +kernel
theorem leaf729 : checkFivePlanLeaf 44 [false, true, false, true, false, false, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf730 : checkFivePlanLeaf 44 [false, true, false, true, false, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf731 : checkFivePlanLeaf 44 [false, true, false, true, false, false, false, true] "sss02s020" = true := by decide +kernel
theorem leaf732 : checkFivePlanLeaf 44 [false, true, false, true, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf733 : checkFivePlanLeaf 44 [false, true, false, true, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf734 : checkFivePlanLeaf 44 [false, true, false, true, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf735 : checkFivePlanLeaf 44 [false, true, false, true, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf736 : checkFivePlanLeaf 44 [false, true, false, true, false, true, false, false, false] "ss022" = true := by decide +kernel
theorem leaf737 : checkFivePlanLeaf 44 [false, true, false, true, false, true, false, false, true] "ss022" = true := by decide +kernel
theorem leaf738 : checkFivePlanLeaf 44 [false, true, false, true, false, true, false, true] "sss0220" = true := by decide +kernel
theorem leaf739 : checkFivePlanLeaf 44 [false, true, false, true, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf740 : checkFivePlanLeaf 44 [false, true, false, true, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf741 : checkFivePlanLeaf 44 [false, true, false, true, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf742 : checkFivePlanLeaf 44 [false, true, false, true, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf743 : checkFivePlanLeaf 44 [false, true, false, true, true, false, false] "0" = true := by decide +kernel
theorem leaf744 : checkFivePlanLeaf 44 [false, true, false, true, true, false, true, false] "sss22s224" = true := by decide +kernel
theorem leaf745 : checkFivePlanLeaf 44 [false, true, false, true, true, false, true, true] "sss42s224" = true := by decide +kernel
theorem leaf746 : checkFivePlanLeaf 44 [false, true, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf747 : checkFivePlanLeaf 44 [false, true, false, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf748 : checkFivePlanLeaf 44 [false, true, false, true, true, true, true, false, true] "s44" = true := by decide +kernel
theorem leaf749 : checkFivePlanLeaf 44 [false, true, false, true, true, true, true, true] "sss22s224" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
