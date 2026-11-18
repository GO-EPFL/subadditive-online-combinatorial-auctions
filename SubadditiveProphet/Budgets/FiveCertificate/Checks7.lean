import SubadditiveProphet.Budgets.FiveCertificate.Checks6

namespace SubadditiveProphet.Budgets.FiveCertificate

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem leaf474 : checkFivePlanLeaf 37 [true, true, false, true, true, false, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf475 : checkFivePlanLeaf 37 [true, true, false, true, true, false, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf476 : checkFivePlanLeaf 37 [true, true, false, true, true, false, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf477 : checkFivePlanLeaf 37 [true, true, false, true, true, false, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf478 : checkFivePlanLeaf 37 [true, true, false, true, true, true, false] "0" = true := by decide +kernel
theorem leaf479 : checkFivePlanLeaf 37 [true, true, false, true, true, true, true, false, false] "ss22s22" = true := by decide +kernel
theorem leaf480 : checkFivePlanLeaf 37 [true, true, false, true, true, true, true, false, true] "ss22s22" = true := by decide +kernel
theorem leaf481 : checkFivePlanLeaf 37 [true, true, false, true, true, true, true, true, false] "ss22s22" = true := by decide +kernel
theorem leaf482 : checkFivePlanLeaf 37 [true, true, false, true, true, true, true, true, true] "ss22s22" = true := by decide +kernel
theorem leaf483 : checkFivePlanLeaf 37 [true, true, true, false, false, false] "2" = true := by decide +kernel
theorem leaf484 : checkFivePlanLeaf 37 [true, true, true, false, false, true, false] "sss22s222" = true := by decide +kernel
theorem leaf485 : checkFivePlanLeaf 37 [true, true, true, false, false, true, true] "2" = true := by decide +kernel
theorem leaf486 : checkFivePlanLeaf 37 [true, true, true, false, true, false] "2" = true := by decide +kernel
theorem leaf487 : checkFivePlanLeaf 37 [true, true, true, false, true, true, false] "sss22s222" = true := by decide +kernel
theorem leaf488 : checkFivePlanLeaf 37 [true, true, true, false, true, true, true] "2" = true := by decide +kernel
theorem leaf489 : checkFivePlanLeaf 37 [true, true, true, true, false] "s2ss222" = true := by decide +kernel
theorem leaf490 : checkFivePlanLeaf 37 [true, true, true, true, true] "s2ss222" = true := by decide +kernel
theorem leaf491 : checkFivePlanLeaf 38 [] "ss22s22" = true := by decide +kernel
theorem leaf492 : checkFivePlanLeaf 39 [] "ss22s22" = true := by decide +kernel
theorem leaf493 : checkFivePlanLeaf 40 [false, false, false, false, false, false] "ss11s11" = true := by decide +kernel
theorem leaf494 : checkFivePlanLeaf 40 [false, false, false, false, false, true, false] "s11" = true := by decide +kernel
theorem leaf495 : checkFivePlanLeaf 40 [false, false, false, false, false, true, true, false] "s1s1ss112" = true := by decide +kernel
theorem leaf496 : checkFivePlanLeaf 40 [false, false, false, false, false, true, true, true] "1" = true := by decide +kernel
theorem leaf497 : checkFivePlanLeaf 40 [false, false, false, false, true, false] "ss14s14" = true := by decide +kernel
theorem leaf498 : checkFivePlanLeaf 40 [false, false, false, false, true, true, false] "ss444" = true := by decide +kernel
theorem leaf499 : checkFivePlanLeaf 40 [false, false, false, false, true, true, true] "ss44s44" = true := by decide +kernel
theorem leaf500 : checkFivePlanLeaf 40 [false, false, false, true, false, false] "ss11s11" = true := by decide +kernel
theorem leaf501 : checkFivePlanLeaf 40 [false, false, false, true, false, true] "ss11s11" = true := by decide +kernel
theorem leaf502 : checkFivePlanLeaf 40 [false, false, false, true, true] "4" = true := by decide +kernel
theorem leaf503 : checkFivePlanLeaf 40 [false, false, true, false, false] "s22" = true := by decide +kernel
theorem leaf504 : checkFivePlanLeaf 40 [false, false, true, false, true, false] "ss142" = true := by decide +kernel
theorem leaf505 : checkFivePlanLeaf 40 [false, false, true, false, true, true] "sss44s442" = true := by decide +kernel
theorem leaf506 : checkFivePlanLeaf 40 [false, false, true, true] "sss22s224" = true := by decide +kernel
theorem leaf507 : checkFivePlanLeaf 40 [false, true, false, false, false, false, false, false, false] "s1s0s11" = true := by decide +kernel
theorem leaf508 : checkFivePlanLeaf 40 [false, true, false, false, false, false, false, false, true, false] "s0s11" = true := by decide +kernel
theorem leaf509 : checkFivePlanLeaf 40 [false, true, false, false, false, false, false, false, true, true] "s0s11" = true := by decide +kernel
theorem leaf510 : checkFivePlanLeaf 40 [false, true, false, false, false, false, false, true, false] "s11" = true := by decide +kernel
theorem leaf511 : checkFivePlanLeaf 40 [false, true, false, false, false, false, false, true, true] "s1s0s11" = true := by decide +kernel
theorem leaf512 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, false, false, false] "ss112" = true := by decide +kernel
theorem leaf513 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, false, false, true] "ss112" = true := by decide +kernel
theorem leaf514 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, false, true, false] "ss112" = true := by decide +kernel
theorem leaf515 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, false, true, true] "sss44s442" = true := by decide +kernel
theorem leaf516 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, true, false] "ss12ss112" = true := by decide +kernel
theorem leaf517 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, true, true, false] "ss112" = true := by decide +kernel
theorem leaf518 : checkFivePlanLeaf 40 [false, true, false, false, false, false, true, true, true, true] "ss112" = true := by decide +kernel
theorem leaf519 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, false, false] "s0s11" = true := by decide +kernel
theorem leaf520 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, false, true, false] "0" = true := by decide +kernel
theorem leaf521 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, false, true, true, false] "s2s22" = true := by decide +kernel
theorem leaf522 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, false, true, true, true] "s2s22" = true := by decide +kernel
theorem leaf523 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, true, false] "s0ss44s44" = true := by decide +kernel
theorem leaf524 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, true, true, false] "0" = true := by decide +kernel
theorem leaf525 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, false, true, true, true] "sss224s44" = true := by decide +kernel
theorem leaf526 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, true, false, false] "s0s11" = true := by decide +kernel
theorem leaf527 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, true, false, true] "s0ss1s121" = true := by decide +kernel
theorem leaf528 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, true, true, false] "s0s11" = true := by decide +kernel
theorem leaf529 : checkFivePlanLeaf 40 [false, true, false, false, false, true, false, true, true, true] "s0ss44s44" = true := by decide +kernel
theorem leaf530 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, false, false] "sss222s22" = true := by decide +kernel
theorem leaf531 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, false, true, false, false, false] "ss224" = true := by decide +kernel
theorem leaf532 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, false, true, false, false, true] "ss424" = true := by decide +kernel
theorem leaf533 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, false, true, false, true] "2" = true := by decide +kernel
theorem leaf534 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, false, true, true, false] "ss24ss224" = true := by decide +kernel
theorem leaf535 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, false, true, true, true] "2" = true := by decide +kernel
theorem leaf536 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, true, false, false] "sss2s2212" = true := by decide +kernel
theorem leaf537 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, true, false, true] "ss2s2s222" = true := by decide +kernel
theorem leaf538 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, true, true, false] "sss44s442" = true := by decide +kernel
theorem leaf539 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, true, true, true, false] "sss224s44" = true := by decide +kernel
theorem leaf540 : checkFivePlanLeaf 40 [false, true, false, false, false, true, true, true, true, true, true] "2" = true := by decide +kernel
theorem leaf541 : checkFivePlanLeaf 40 [false, true, false, false, true, false, false] "ss44s40" = true := by decide +kernel
theorem leaf542 : checkFivePlanLeaf 40 [false, true, false, false, true, false, true] "ss44s44" = true := by decide +kernel
theorem leaf543 : checkFivePlanLeaf 40 [false, true, false, false, true, true, false] "ss44s40" = true := by decide +kernel

end SubadditiveProphet.Budgets.FiveCertificate
