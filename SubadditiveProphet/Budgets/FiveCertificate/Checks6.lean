import SubadditiveProphet.Budgets.FiveCertificate.Checks5

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf410 : checkFivePlanLeaf 37 [true, false, false, false, true, true, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf411 : checkFivePlanLeaf 37 [true, false, false, false, true, true, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf412 : checkFivePlanLeaf 37 [true, false, false, false, true, true, false, true] "sss02s020" = true := by decide +kernel
theorem leaf413 : checkFivePlanLeaf 37 [true, false, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf414 : checkFivePlanLeaf 37 [true, false, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf415 : checkFivePlanLeaf 37 [true, false, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf416 : checkFivePlanLeaf 37 [true, false, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf417 : checkFivePlanLeaf 37 [true, false, false, true, false, false, false] "s10" = true := by decide +kernel
theorem leaf418 : checkFivePlanLeaf 37 [true, false, false, true, false, false, true, false] "ss12s1s22" = true := by decide +kernel
theorem leaf419 : checkFivePlanLeaf 37 [true, false, false, true, false, false, true, true] "s1s1s12" = true := by decide +kernel
theorem leaf420 : checkFivePlanLeaf 37 [true, false, false, true, false, true, false] "sss1100" = true := by decide +kernel
theorem leaf421 : checkFivePlanLeaf 37 [true, false, false, true, false, true, true, false, false] "s22" = true := by decide +kernel
theorem leaf422 : checkFivePlanLeaf 37 [true, false, false, true, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf423 : checkFivePlanLeaf 37 [true, false, false, true, false, true, true, true, false] "s22" = true := by decide +kernel
theorem leaf424 : checkFivePlanLeaf 37 [true, false, false, true, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf425 : checkFivePlanLeaf 37 [true, false, false, true, true, false, false] "0" = true := by decide +kernel
theorem leaf426 : checkFivePlanLeaf 37 [true, false, false, true, true, false, true, false, false] "ss12s22" = true := by decide +kernel
theorem leaf427 : checkFivePlanLeaf 37 [true, false, false, true, true, false, true, false, true] "ss12s22" = true := by decide +kernel
theorem leaf428 : checkFivePlanLeaf 37 [true, false, false, true, true, false, true, true, false] "s1s12" = true := by decide +kernel
theorem leaf429 : checkFivePlanLeaf 37 [true, false, false, true, true, false, true, true, true] "s1s12" = true := by decide +kernel
theorem leaf430 : checkFivePlanLeaf 37 [true, false, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf431 : checkFivePlanLeaf 37 [true, false, false, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf432 : checkFivePlanLeaf 37 [true, false, false, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf433 : checkFivePlanLeaf 37 [true, false, false, true, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf434 : checkFivePlanLeaf 37 [true, false, false, true, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf435 : checkFivePlanLeaf 37 [true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf436 : checkFivePlanLeaf 37 [true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf437 : checkFivePlanLeaf 37 [true, true, false, false, false, false, false, false, false] "s22" = true := by decide +kernel
theorem leaf438 : checkFivePlanLeaf 37 [true, true, false, false, false, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf439 : checkFivePlanLeaf 37 [true, true, false, false, false, false, false, true] "ss22ss022" = true := by decide +kernel
theorem leaf440 : checkFivePlanLeaf 37 [true, true, false, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf441 : checkFivePlanLeaf 37 [true, true, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf442 : checkFivePlanLeaf 37 [true, true, false, false, false, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf443 : checkFivePlanLeaf 37 [true, true, false, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf444 : checkFivePlanLeaf 37 [true, true, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf445 : checkFivePlanLeaf 37 [true, true, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf446 : checkFivePlanLeaf 37 [true, true, false, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf447 : checkFivePlanLeaf 37 [true, true, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf448 : checkFivePlanLeaf 37 [true, true, false, false, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf449 : checkFivePlanLeaf 37 [true, true, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf450 : checkFivePlanLeaf 37 [true, true, false, false, true, false, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf451 : checkFivePlanLeaf 37 [true, true, false, false, true, false, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf452 : checkFivePlanLeaf 37 [true, true, false, false, true, false, false, true] "sss02s020" = true := by decide +kernel
theorem leaf453 : checkFivePlanLeaf 37 [true, true, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf454 : checkFivePlanLeaf 37 [true, true, false, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf455 : checkFivePlanLeaf 37 [true, true, false, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf456 : checkFivePlanLeaf 37 [true, true, false, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf457 : checkFivePlanLeaf 37 [true, true, false, false, true, true, false, false] "ss22ss022" = true := by decide +kernel
theorem leaf458 : checkFivePlanLeaf 37 [true, true, false, false, true, true, false, true] "ss220" = true := by decide +kernel
theorem leaf459 : checkFivePlanLeaf 37 [true, true, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf460 : checkFivePlanLeaf 37 [true, true, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf461 : checkFivePlanLeaf 37 [true, true, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf462 : checkFivePlanLeaf 37 [true, true, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf463 : checkFivePlanLeaf 37 [true, true, false, true, false, false, false] "sss2200" = true := by decide +kernel
theorem leaf464 : checkFivePlanLeaf 37 [true, true, false, true, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf465 : checkFivePlanLeaf 37 [true, true, false, true, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf466 : checkFivePlanLeaf 37 [true, true, false, true, false, false, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf467 : checkFivePlanLeaf 37 [true, true, false, true, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf468 : checkFivePlanLeaf 37 [true, true, false, true, false, true, false] "sss2200" = true := by decide +kernel
theorem leaf469 : checkFivePlanLeaf 37 [true, true, false, true, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf470 : checkFivePlanLeaf 37 [true, true, false, true, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf471 : checkFivePlanLeaf 37 [true, true, false, true, false, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf472 : checkFivePlanLeaf 37 [true, true, false, true, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf473 : checkFivePlanLeaf 37 [true, true, false, true, true, false, false] "0" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
