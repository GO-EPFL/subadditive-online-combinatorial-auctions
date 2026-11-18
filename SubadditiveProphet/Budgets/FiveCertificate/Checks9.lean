import SubadditiveProphet.Budgets.FiveCertificate.Checks8

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf615 : checkFivePlanLeaf 44 [false, false, false, false, false, false, false, true, false, true] "s0s22" = true := by decide +kernel
theorem leaf616 : checkFivePlanLeaf 44 [false, false, false, false, false, false, false, true, true, false] "s0ss44s44" = true := by decide +kernel
theorem leaf617 : checkFivePlanLeaf 44 [false, false, false, false, false, false, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf618 : checkFivePlanLeaf 44 [false, false, false, false, false, false, false, true, true, true, true] "sss224s44" = true := by decide +kernel
theorem leaf619 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf620 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, false, true, false, false] "ss2s22s24" = true := by decide +kernel
theorem leaf621 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, false, true, false, true] "2" = true := by decide +kernel
theorem leaf622 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, false, true, true] "ss2s2s222" = true := by decide +kernel
theorem leaf623 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, true, false] "sss222s22" = true := by decide +kernel
theorem leaf624 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, true, true, false, false, false] "ss224" = true := by decide +kernel
theorem leaf625 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, true, true, false, false, true] "ss224" = true := by decide +kernel
theorem leaf626 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, true, true, false, true] "2" = true := by decide +kernel
theorem leaf627 : checkFivePlanLeaf 44 [false, false, false, false, false, false, true, true, true, true] "sss24s242" = true := by decide +kernel
theorem leaf628 : checkFivePlanLeaf 44 [false, false, false, false, false, true, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf629 : checkFivePlanLeaf 44 [false, false, false, false, false, true, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf630 : checkFivePlanLeaf 44 [false, false, false, false, false, true, false, true, false] "ss02s02" = true := by decide +kernel
theorem leaf631 : checkFivePlanLeaf 44 [false, false, false, false, false, true, false, true, true, false] "s0s2s24" = true := by decide +kernel
theorem leaf632 : checkFivePlanLeaf 44 [false, false, false, false, false, true, false, true, true, true] "s02" = true := by decide +kernel
theorem leaf633 : checkFivePlanLeaf 44 [false, false, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf634 : checkFivePlanLeaf 44 [false, false, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf635 : checkFivePlanLeaf 44 [false, false, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf636 : checkFivePlanLeaf 44 [false, false, false, false, false, true, true, true, true] "sss222s22" = true := by decide +kernel
theorem leaf637 : checkFivePlanLeaf 44 [false, false, false, false, true, false, false] "sss444s40" = true := by decide +kernel
theorem leaf638 : checkFivePlanLeaf 44 [false, false, false, false, true, false, true, false, false, false, false] "ss444" = true := by decide +kernel
theorem leaf639 : checkFivePlanLeaf 44 [false, false, false, false, true, false, true, false, false, false, true] "s2s44" = true := by decide +kernel
theorem leaf640 : checkFivePlanLeaf 44 [false, false, false, false, true, false, true, false, false, true] "sss44s442" = true := by decide +kernel
theorem leaf641 : checkFivePlanLeaf 44 [false, false, false, false, true, false, true, false, true] "4" = true := by decide +kernel
theorem leaf642 : checkFivePlanLeaf 44 [false, false, false, false, true, false, true, true, false] "s4s4ss444" = true := by decide +kernel
theorem leaf643 : checkFivePlanLeaf 44 [false, false, false, false, true, false, true, true, true] "4" = true := by decide +kernel
theorem leaf644 : checkFivePlanLeaf 44 [false, false, false, false, true, true, false, false, false, false] "s0ss444" = true := by decide +kernel
theorem leaf645 : checkFivePlanLeaf 44 [false, false, false, false, true, true, false, false, false, true] "s02" = true := by decide +kernel
theorem leaf646 : checkFivePlanLeaf 44 [false, false, false, false, true, true, false, false, true] "4" = true := by decide +kernel
theorem leaf647 : checkFivePlanLeaf 44 [false, false, false, false, true, true, false, true] "ss440" = true := by decide +kernel
theorem leaf648 : checkFivePlanLeaf 44 [false, false, false, false, true, true, true, false, false, false] "sss44s442" = true := by decide +kernel
theorem leaf649 : checkFivePlanLeaf 44 [false, false, false, false, true, true, true, false, false, true] "s22" = true := by decide +kernel
theorem leaf650 : checkFivePlanLeaf 44 [false, false, false, false, true, true, true, false, true] "4" = true := by decide +kernel
theorem leaf651 : checkFivePlanLeaf 44 [false, false, false, false, true, true, true, true, false, false] "sss4442" = true := by decide +kernel
theorem leaf652 : checkFivePlanLeaf 44 [false, false, false, false, true, true, true, true, false, true] "ss222" = true := by decide +kernel
theorem leaf653 : checkFivePlanLeaf 44 [false, false, false, false, true, true, true, true, true] "4" = true := by decide +kernel
theorem leaf654 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, false, false, false] "0" = true := by decide +kernel
theorem leaf655 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, false, false, true] "sss22s221" = true := by decide +kernel
theorem leaf656 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf657 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, false, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf658 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, false, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf659 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, true, false] "s0ss44s40" = true := by decide +kernel
theorem leaf660 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, false, true, true] "s0ss44s40" = true := by decide +kernel
theorem leaf661 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, true, false, false] "s0s10" = true := by decide +kernel
theorem leaf662 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, true, false, true] "s0ss200" = true := by decide +kernel
theorem leaf663 : checkFivePlanLeaf 44 [false, false, false, true, false, false, false, true, true] "0" = true := by decide +kernel
theorem leaf664 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, false, false, false, false] "s2s22" = true := by decide +kernel
theorem leaf665 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, false, false, false, true] "s2s22" = true := by decide +kernel
theorem leaf666 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, false, false, true] "2" = true := by decide +kernel
theorem leaf667 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, false, true] "ss222" = true := by decide +kernel
theorem leaf668 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, true, false, false] "ss44s44" = true := by decide +kernel
theorem leaf669 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, true, false, true] "s2s24" = true := by decide +kernel
theorem leaf670 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, true, true, false] "sss224s44" = true := by decide +kernel
theorem leaf671 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, false, true, true, true] "2" = true := by decide +kernel
theorem leaf672 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, false, false, false] "ss2s22s24" = true := by decide +kernel
theorem leaf673 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, false, false, true] "2" = true := by decide +kernel
theorem leaf674 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, false, true] "ss2s2s222" = true := by decide +kernel
theorem leaf675 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, true, false, false] "ss44s44" = true := by decide +kernel
theorem leaf676 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, true, false, true] "ss44s44" = true := by decide +kernel
theorem leaf677 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, true, true, false] "ss44s44" = true := by decide +kernel
theorem leaf678 : checkFivePlanLeaf 44 [false, false, false, true, false, false, true, true, true, true, true] "s2s44" = true := by decide +kernel
theorem leaf679 : checkFivePlanLeaf 44 [false, false, false, true, false, true, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf680 : checkFivePlanLeaf 44 [false, false, false, true, false, true, false, false, true, false] "s0ss24s40" = true := by decide +kernel
theorem leaf681 : checkFivePlanLeaf 44 [false, false, false, true, false, true, false, false, true, true] "s02" = true := by decide +kernel
theorem leaf682 : checkFivePlanLeaf 44 [false, false, false, true, false, true, false, true] "sss02s020" = true := by decide +kernel
theorem leaf683 : checkFivePlanLeaf 44 [false, false, false, true, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf684 : checkFivePlanLeaf 44 [false, false, false, true, false, true, true, false, true, false] "sss24s242" = true := by decide +kernel
theorem leaf685 : checkFivePlanLeaf 44 [false, false, false, true, false, true, true, false, true, true] "s22" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
