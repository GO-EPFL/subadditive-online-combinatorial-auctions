import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1455 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (215606496907) (33628843231))) (.leaf 512 .earlyPair (.coupled (215861524008) (33640256909)))) (.split (.leaf 512 .earlyPair (.coupled (215754818669) (33587821649))) (.leaf 512 .earlyPair (.coupled (216009143402) (33598889538))))
theorem certifiedThreeSubtree1455_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1455 ⟨182536110080, 184683593728, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1455_supported : certifiedThreeSubtree1455.supported := by
  norm_num [certifiedThreeSubtree1455, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1456 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215709524756) (33609149650))) (.leaf 1024 .earlyPair (.coupled (215857363422) (33568069453)))
theorem certifiedThreeSubtree1456_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1456 ⟨180388626432, 182536110080, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1456_supported : certifiedThreeSubtree1456.supported := by
  norm_num [certifiedThreeSubtree1456, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1457 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215943376453) (33570777867))) (.leaf 1024 .earlyPair (.coupled (216089856188) (33529191402)))
theorem certifiedThreeSubtree1457_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1457 ⟨182536110080, 184683593728, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1457_supported : certifiedThreeSubtree1457.supported := by
  norm_num [certifiedThreeSubtree1457, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1458 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (215839709678) (33590537392))) (.leaf 512 .earlyPair (.coupled (216092511957) (33601073053)))) (.leaf 1024 .earlyPair (.coupled (216026208191) (33572765973)))
theorem certifiedThreeSubtree1458_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1458 ⟨184683593728, 186831077376, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1458_supported : certifiedThreeSubtree1458.supported := by
  norm_num [certifiedThreeSubtree1458, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1459 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216105897792) (33574045084))) (.leaf 1024 .earlyPair (.coupled (216251021443) (33531731649)))
theorem certifiedThreeSubtree1459_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1459 ⟨186831077376, 188978561024, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1459_supported : certifiedThreeSubtree1459.supported := by
  norm_num [certifiedThreeSubtree1459, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1460 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216172003197) (33530812796))) (.leaf 1024 .earlyPair (.coupled (216317163956) (33488737580)))
theorem certifiedThreeSubtree1460_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1460 ⟨184683593728, 186831077376, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1460_supported : certifiedThreeSubtree1460.supported := by
  norm_num [certifiedThreeSubtree1460, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1461 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216395520838) (33489300226))) (.leaf 512 .earlyPair (.coupled (216824738589) (33467509436)))
theorem certifiedThreeSubtree1461_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1461 ⟨186831077376, 188978561024, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1461_supported : certifiedThreeSubtree1461.supported := by
  norm_num [certifiedThreeSubtree1461, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1462 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (214976201096) (33640867492))) (.leaf 512 .earlyPair (.coupled (215240124376) (33655478543)))) (.leaf 1024 .earlyPair (.coupled (215178327955) (33628644607)))
theorem certifiedThreeSubtree1462_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1462 ⟨171798691840, 173946175488, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1462_supported : certifiedThreeSubtree1462.supported := by
  norm_num [certifiedThreeSubtree1462, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1463 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (215231275074) (33608933023))) (.leaf 512 .earlyPair (.coupled (215492735551) (33622583401)))) (.leaf 1024 .earlyPair (.coupled (215429777450) (33595411687)))
theorem certifiedThreeSubtree1463_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1463 ⟨173946175488, 176093659136, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1463_supported : certifiedThreeSubtree1463.supported := by
  norm_num [certifiedThreeSubtree1463, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1464 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215329859068) (33589298184))) (.leaf 1024 .earlyPair (.coupled (215480679098) (33549798178)))
theorem certifiedThreeSubtree1464_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1464 ⟨171798691840, 173946175488, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1464_supported : certifiedThreeSubtree1464.supported := by
  norm_num [certifiedThreeSubtree1464, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1465 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215579829626) (33555505833))) (.leaf 1024 .earlyPair (.coupled (215729188401) (33515453817)))
theorem certifiedThreeSubtree1465_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1465 ⟨173946175488, 176093659136, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1465_supported : certifiedThreeSubtree1465.supported := by
  norm_num [certifiedThreeSubtree1465, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1466 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215526332217) (33600749776))) (.leaf 1024 .earlyPair (.coupled (215675631734) (33560445416)))
theorem certifiedThreeSubtree1466_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1466 ⟨176093659136, 178241142784, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1466_supported : certifiedThreeSubtree1466.supported := by
  norm_num [certifiedThreeSubtree1466, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1467 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215768128940) (33564629237))) (.leaf 1024 .earlyPair (.coupled (215916019489) (33523796232)))
theorem certifiedThreeSubtree1467_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1467 ⟨178241142784, 180388626432, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1467_supported : certifiedThreeSubtree1467.supported := by
  norm_num [certifiedThreeSubtree1467, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1468 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215824249069) (33519999378))) (.leaf 512 .earlyPair (.coupled (216257399591) (33500875059)))
theorem certifiedThreeSubtree1468_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1468 ⟨176093659136, 178241142784, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1468_supported : certifiedThreeSubtree1468.supported := by
  norm_num [certifiedThreeSubtree1468, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1469 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216063244600) (33482828543))) (.leaf 512 .earlyPair (.coupled (216494953996) (33462972140)))
theorem certifiedThreeSubtree1469_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1469 ⟨178241142784, 180388626432, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1469_supported : certifiedThreeSubtree1469.supported := by
  norm_num [certifiedThreeSubtree1469, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1470 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215630794429) (33510147308))) (.leaf 512 .earlyPair (.coupled (216065338954) (33492066433)))
theorem certifiedThreeSubtree1470_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1470 ⟨171798691840, 173946175488, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1470_supported : certifiedThreeSubtree1470.supported := by
  norm_num [certifiedThreeSubtree1470, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1471 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216163027600) (33496846880))) (.leaf 512 .earlyPair (.coupled (216310907316) (33456417834)))
theorem certifiedThreeSubtree1471_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1471 ⟨173946175488, 176093659136, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1471_supported : certifiedThreeSubtree1471.supported := by
  norm_num [certifiedThreeSubtree1471, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
