import SubadditiveProphet.Budgets.FiveCertificate.Checks4

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf344 : checkFivePlanLeaf 37 [false, true, false, false, false, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf345 : checkFivePlanLeaf 37 [false, true, false, false, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf346 : checkFivePlanLeaf 37 [false, true, false, false, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf347 : checkFivePlanLeaf 37 [false, true, false, false, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf348 : checkFivePlanLeaf 37 [false, true, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf349 : checkFivePlanLeaf 37 [false, true, false, false, false, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf350 : checkFivePlanLeaf 37 [false, true, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf351 : checkFivePlanLeaf 37 [false, true, false, false, false, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf352 : checkFivePlanLeaf 37 [false, true, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf353 : checkFivePlanLeaf 37 [false, true, false, false, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf354 : checkFivePlanLeaf 37 [false, true, false, false, true, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf355 : checkFivePlanLeaf 37 [false, true, false, false, true, false, true, false] "ss22s2s22" = true := by decide +kernel
theorem leaf356 : checkFivePlanLeaf 37 [false, true, false, false, true, false, true, true] "ss22s2s22" = true := by decide +kernel
theorem leaf357 : checkFivePlanLeaf 37 [false, true, false, false, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf358 : checkFivePlanLeaf 37 [false, true, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf359 : checkFivePlanLeaf 37 [false, true, false, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf360 : checkFivePlanLeaf 37 [false, true, false, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf361 : checkFivePlanLeaf 37 [false, true, false, false, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf362 : checkFivePlanLeaf 37 [false, true, false, false, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf363 : checkFivePlanLeaf 37 [false, true, false, true, false, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf364 : checkFivePlanLeaf 37 [false, true, false, true, false, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf365 : checkFivePlanLeaf 37 [false, true, false, true, false, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf366 : checkFivePlanLeaf 37 [false, true, false, true, false, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf367 : checkFivePlanLeaf 37 [false, true, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf368 : checkFivePlanLeaf 37 [false, true, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf369 : checkFivePlanLeaf 37 [false, true, false, true, false, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf370 : checkFivePlanLeaf 37 [false, true, false, true, false, true, true, false, true] "s2s22" = true := by decide +kernel
theorem leaf371 : checkFivePlanLeaf 37 [false, true, false, true, false, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf372 : checkFivePlanLeaf 37 [false, true, false, true, false, true, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf373 : checkFivePlanLeaf 37 [false, true, false, true, true, false, false, false] "ss22s22" = true := by decide +kernel
theorem leaf374 : checkFivePlanLeaf 37 [false, true, false, true, true, false, false, true] "ss22s22" = true := by decide +kernel
theorem leaf375 : checkFivePlanLeaf 37 [false, true, false, true, true, false, true, false] "ss22s22" = true := by decide +kernel
theorem leaf376 : checkFivePlanLeaf 37 [false, true, false, true, true, false, true, true] "ss22s22" = true := by decide +kernel
theorem leaf377 : checkFivePlanLeaf 37 [false, true, false, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf378 : checkFivePlanLeaf 37 [false, true, false, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf379 : checkFivePlanLeaf 37 [false, true, false, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf380 : checkFivePlanLeaf 37 [false, true, false, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf381 : checkFivePlanLeaf 37 [false, true, false, true, true, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf382 : checkFivePlanLeaf 37 [false, true, false, true, true, true, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf383 : checkFivePlanLeaf 37 [false, true, true, false, false, false] "2" = true := by decide +kernel
theorem leaf384 : checkFivePlanLeaf 37 [false, true, true, false, false, true, false] "sss22s222" = true := by decide +kernel
theorem leaf385 : checkFivePlanLeaf 37 [false, true, true, false, false, true, true] "2" = true := by decide +kernel
theorem leaf386 : checkFivePlanLeaf 37 [false, true, true, false, true, false] "2" = true := by decide +kernel
theorem leaf387 : checkFivePlanLeaf 37 [false, true, true, false, true, true, false] "sss22s222" = true := by decide +kernel
theorem leaf388 : checkFivePlanLeaf 37 [false, true, true, false, true, true, true] "2" = true := by decide +kernel
theorem leaf389 : checkFivePlanLeaf 37 [false, true, true, true, false] "s2ss222" = true := by decide +kernel
theorem leaf390 : checkFivePlanLeaf 37 [false, true, true, true, true] "s2ss222" = true := by decide +kernel
theorem leaf391 : checkFivePlanLeaf 37 [true, false, false, false, false, false, false] "ss1s111" = true := by decide +kernel
theorem leaf392 : checkFivePlanLeaf 37 [true, false, false, false, false, false, true, false, false] "s22" = true := by decide +kernel
theorem leaf393 : checkFivePlanLeaf 37 [true, false, false, false, false, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf394 : checkFivePlanLeaf 37 [true, false, false, false, false, false, true, true, false] "s22" = true := by decide +kernel
theorem leaf395 : checkFivePlanLeaf 37 [true, false, false, false, false, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf396 : checkFivePlanLeaf 37 [true, false, false, false, false, true, false, false, false] "ss02s02" = true := by decide +kernel
theorem leaf397 : checkFivePlanLeaf 37 [true, false, false, false, false, true, false, false, true] "ss02s02" = true := by decide +kernel
theorem leaf398 : checkFivePlanLeaf 37 [true, false, false, false, false, true, false, true] "ss12s1s02" = true := by decide +kernel
theorem leaf399 : checkFivePlanLeaf 37 [true, false, false, false, false, true, true, false, false] "s2s22" = true := by decide +kernel
theorem leaf400 : checkFivePlanLeaf 37 [true, false, false, false, false, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf401 : checkFivePlanLeaf 37 [true, false, false, false, false, true, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf402 : checkFivePlanLeaf 37 [true, false, false, false, false, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf403 : checkFivePlanLeaf 37 [true, false, false, false, true, false, false, false, false] "s1s02" = true := by decide +kernel
theorem leaf404 : checkFivePlanLeaf 37 [true, false, false, false, true, false, false, false, true] "s1s02" = true := by decide +kernel
theorem leaf405 : checkFivePlanLeaf 37 [true, false, false, false, true, false, false, true] "s10" = true := by decide +kernel
theorem leaf406 : checkFivePlanLeaf 37 [true, false, false, false, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf407 : checkFivePlanLeaf 37 [true, false, false, false, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf408 : checkFivePlanLeaf 37 [true, false, false, false, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf409 : checkFivePlanLeaf 37 [true, false, false, false, true, false, true, true, true] "ss22s22" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
