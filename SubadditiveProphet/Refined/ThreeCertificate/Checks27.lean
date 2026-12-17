import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree510 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216944721807) (33606957348))) (.leaf 1024 .earlyPair (.coupled (217092855602) (33545102628)))
theorem certifiedThreeSubtree510_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree510 ⟨236223201280, 240518168576, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree510_supported : certifiedThreeSubtree510.supported := by
  norm_num [certifiedThreeSubtree510, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree511 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216997139046) (33619031854))) (.leaf 512 .earlyPair (.coupled (217132058690) (33570523625)))) (.leaf 1024 .earlyPair (.coupled (217061515345) (33569936661)))
theorem certifiedThreeSubtree511_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree511 ⟨231928233984, 236223201280, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree511_supported : certifiedThreeSubtree511.supported := by
  norm_num [certifiedThreeSubtree511, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree512 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217176280958) (33532847919))) (.leaf 512 .earlyPair (.coupled (217615382770) (33490529582)))
theorem certifiedThreeSubtree512_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree512 ⟨231928233984, 236223201280, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree512_supported : certifiedThreeSubtree512.supported := by
  norm_num [certifiedThreeSubtree512, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree513 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217498766384) (33527137118))) (.leaf 512 .earlyPair (.coupled (217645136406) (33464548312)))) (.split (.leaf 512 .earlyPair (.coupled (217763748995) (33428397204))) (.leaf 512 .earlyPair (.coupled (217908418036) (33365259068))))
theorem certifiedThreeSubtree513_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree513 ⟨236223201280, 240518168576, 128849018880, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree513_supported : certifiedThreeSubtree513.supported := by
  norm_num [certifiedThreeSubtree513, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree514 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (286340986265) (70726539830))) (.leaf 512 .earlyPair (.separate (285893569925) (70611803818)))) (.leaf 1024 .earlyPair (.separate (286002712586) (70608195768)))
theorem certifiedThreeSubtree514_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree514 ⟨240518168576, 249108103168, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree514_supported : certifiedThreeSubtree514.supported := by
  norm_num [certifiedThreeSubtree514, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree515 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286236240514) (70701780018))) (.leaf 1024 .earlyPair (.separate (286180867153) (70689221613)))
theorem certifiedThreeSubtree515_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree515 ⟨240518168576, 244813135872, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree515_supported : certifiedThreeSubtree515.supported := by
  norm_num [certifiedThreeSubtree515, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree516 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286552741404) (70734718805))) (.leaf 1024 .earlyPair (.separate (286492231449) (70723400769)))
theorem certifiedThreeSubtree516_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree516 ⟨244813135872, 249108103168, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree516_supported : certifiedThreeSubtree516.supported := by
  norm_num [certifiedThreeSubtree516, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree517 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286303921606) (70635879070))) (.split (.leaf 512 .earlyPair (.separate (286463668745) (70607842100))) (.leaf 512 .earlyPair (.separate (286793653501) (70694905981))))
theorem certifiedThreeSubtree517_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree517 ⟨249108103168, 257698037760, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree517_supported : certifiedThreeSubtree517.supported := by
  norm_num [certifiedThreeSubtree517, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree518 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286452006728) (70657158275))) (.split (.leaf 512 .earlyPair (.separate (286472600927) (70699564424))) (.leaf 512 .earlyPair (.separate (286612838535) (70710185710))))
theorem certifiedThreeSubtree518_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree518 ⟨249108103168, 253403070464, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree518_supported : certifiedThreeSubtree518.supported := by
  norm_num [certifiedThreeSubtree518, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree519 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286725808559) (70680322950))) (.split (.leaf 512 .earlyPair (.separate (286747897198) (70720339127))) (.leaf 512 .earlyPair (.separate (286877869744) (70735421556))))
theorem certifiedThreeSubtree519_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree519 ⟨253403070464, 257698037760, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree519_supported : certifiedThreeSubtree519.supported := by
  norm_num [certifiedThreeSubtree519, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree520 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286197778403) (70722675329))) (.leaf 512 .earlyPair (.separate (286357054818) (70746219602)))
theorem certifiedThreeSubtree520_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree520 ⟨240518168576, 244813135872, 85899345920, 90194313216⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree520_supported : certifiedThreeSubtree520.supported := by
  norm_num [certifiedThreeSubtree520, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree521 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286534908800) (70817381714))) (.leaf 1024 .earlyPair (.separate (286296762224) (70731442523)))
theorem certifiedThreeSubtree521_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree521 ⟨240518168576, 244813135872, 90194313216, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree521_supported : certifiedThreeSubtree521.supported := by
  norm_num [certifiedThreeSubtree521, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree522 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286510832019) (70760475005))) (.leaf 512 .earlyPair (.separate (286659212859) (70773176466)))
theorem certifiedThreeSubtree522_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree522 ⟨244813135872, 249108103168, 85899345920, 90194313216⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree522_supported : certifiedThreeSubtree522.supported := by
  norm_num [certifiedThreeSubtree522, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree523 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286448063233) (70744725256))) (.leaf 1024 .earlyPair (.separate (286594042324) (70761886021)))
theorem certifiedThreeSubtree523_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree523 ⟨244813135872, 249108103168, 90194313216, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree523_supported : certifiedThreeSubtree523.supported := by
  norm_num [certifiedThreeSubtree523, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree524 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286474839493) (70807747776))) (.leaf 1024 .earlyPair (.separate (286629030070) (70823176142)))
theorem certifiedThreeSubtree524_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree524 ⟨240518168576, 244813135872, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree524_supported : certifiedThreeSubtree524.supported := by
  norm_num [certifiedThreeSubtree524, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree525 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286549588903) (70818327769))) (.leaf 1024 .earlyPair (.separate (286715279570) (70863638973)))
theorem certifiedThreeSubtree525_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree525 ⟨240518168576, 242665652224, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree525_supported : certifiedThreeSubtree525.supported := by
  norm_num [certifiedThreeSubtree525, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree526 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286702196010) (70834127792))) (.leaf 1024 .earlyPair (.separate (286866660502) (70884033616)))
theorem certifiedThreeSubtree526_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree526 ⟨242665652224, 244813135872, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree526_supported : certifiedThreeSubtree526.supported := by
  norm_num [certifiedThreeSubtree526, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree527 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286915612657) (70863341806))) (.leaf 1024 .earlyPair (.separate (286685595793) (70804902750)))
theorem certifiedThreeSubtree527_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree527 ⟨244813135872, 246960619520, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree527_supported : certifiedThreeSubtree527.supported := by
  norm_num [certifiedThreeSubtree527, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
