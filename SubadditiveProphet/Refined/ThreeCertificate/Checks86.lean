import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1544 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (214952490515) (33475570218))) (.leaf 512 .bestConstant (.coupled (215242073264) (33452335792)))
theorem certifiedThreeSubtree1544_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1544 ⟨150323855360, 154618822656, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1544_supported : certifiedThreeSubtree1544.supported := by
  norm_num [certifiedThreeSubtree1544, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1545 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213122271381) (33481801825))) (.leaf 1024 .bestConstant (.coupled (213449654525) (33470599111)))
theorem certifiedThreeSubtree1545_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1545 ⟨137438953472, 141733920768, 223338299392, 227633266688⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1545_supported : certifiedThreeSubtree1545.supported := by
  norm_num [certifiedThreeSubtree1545, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1546 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (213739384686) (33442172679))) (.leaf 512 .bestConstant (.coupled (214062658000) (33429130896)))
theorem certifiedThreeSubtree1546_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1546 ⟨137438953472, 141733920768, 227633266688, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1546_supported : certifiedThreeSubtree1546.supported := by
  norm_num [certifiedThreeSubtree1546, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1547 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214054804677) (33480979211))) (.leaf 512 .bestConstant (.coupled (214367661407) (33464876379)))) (.split (.leaf 512 .bestConstant (.coupled (214378764879) (33413793063))) (.leaf 512 .bestConstant (.coupled (214687890747) (33396229938))))
theorem certifiedThreeSubtree1547_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1547 ⟨141733920768, 146028888064, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1547_supported : certifiedThreeSubtree1547.supported := by
  norm_num [certifiedThreeSubtree1547, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1548 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214067486788) (33377111795))) (.leaf 512 .bestConstant (.coupled (214386880574) (33362544802)))) (.split (.leaf 512 .bestConstant (.coupled (214391970825) (33311128287))) (.leaf 256 .bestConstant (.coupled (215534002886) (33401097203))))
theorem certifiedThreeSubtree1548_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1548 ⟨137438953472, 141733920768, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1548_supported : certifiedThreeSubtree1548.supported := by
  norm_num [certifiedThreeSubtree1548, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1549 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214699230170) (33345734485))) (.leaf 512 .bestConstant (.coupled (215004716437) (33326749709)))) (.split (.leaf 256 .bestConstant (.coupled (215584934338) (33323354733))) (.leaf 256 .bestConstant (.coupled (216145727020) (33361271283))))
theorem certifiedThreeSubtree1549_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1549 ⟨141733920768, 146028888064, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1549_supported : certifiedThreeSubtree1549.supported := by
  norm_num [certifiedThreeSubtree1549, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1550 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214673599043) (33446565993))) (.leaf 512 .bestConstant (.coupled (214972793804) (33426115494)))) (.split (.leaf 512 .bestConstant (.coupled (214990214106) (33376509638))) (.leaf 512 .bestConstant (.coupled (215285906906) (33354697789))))
theorem certifiedThreeSubtree1550_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1550 ⟨146028888064, 150323855360, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1550_supported : certifiedThreeSubtree1550.supported := by
  norm_num [certifiedThreeSubtree1550, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1551 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (215265415400) (33403589882))) (.leaf 512 .bestConstant (.coupled (215551627384) (33379051739)))) (.split (.leaf 512 .bestConstant (.coupled (215575134806) (33330857620))) (.leaf 512 .bestConstant (.coupled (215858057406) (33305050087))))
theorem certifiedThreeSubtree1551_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1551 ⟨150323855360, 154618822656, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1551_supported : certifiedThreeSubtree1551.supported := by
  norm_num [certifiedThreeSubtree1551, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1552 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (215303513596) (33305656717))) (.leaf 256 .bestConstant (.coupled (216424994276) (33386868571)))) (.split (.leaf 256 .bestConstant (.coupled (216181804372) (33279551874))) (.leaf 256 .bestConstant (.coupled (216731182706) (33313226599))))
theorem certifiedThreeSubtree1552_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1552 ⟨146028888064, 150323855360, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1552_supported : certifiedThreeSubtree1552.supported := by
  norm_num [certifiedThreeSubtree1552, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1553 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.coupled (216450033278) (33302339003))) (.leaf 256 .bestConstant (.coupled (216991817558) (33333529559)))) (.leaf 512 .bestConstant (.coupled (216865257163) (33280294869)))
theorem certifiedThreeSubtree1553_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1553 ⟨150323855360, 154618822656, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1553_supported : certifiedThreeSubtree1553.supported := by
  norm_num [certifiedThreeSubtree1553, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1554 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214086213191) (33582219755))) (.leaf 512 .bestConstant (.coupled (214530768105) (33569860307)))
theorem certifiedThreeSubtree1554_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1554 ⟨154618822656, 156766306304, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1554_supported : certifiedThreeSubtree1554.supported := by
  norm_num [certifiedThreeSubtree1554, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1555 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214374870576) (33559923974))) (.leaf 512 .bestConstant (.coupled (214817586083) (33546642761)))
theorem certifiedThreeSubtree1555_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1555 ⟨156766306304, 158913789952, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1555_supported : certifiedThreeSubtree1555.supported := by
  norm_num [certifiedThreeSubtree1555, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1556 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214618229622) (33551012189))) (.leaf 1024 .bestConstant (.coupled (214901926372) (33526619488)))
theorem certifiedThreeSubtree1556_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1556 ⟨154618822656, 158913789952, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1556_supported : certifiedThreeSubtree1556.supported := by
  norm_num [certifiedThreeSubtree1556, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1557 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (214942398199) (33558418465))) (.leaf 512 .earlyPair (.coupled (215098048881) (33521415432)))) (.split (.leaf 512 .earlyPair (.coupled (215218292543) (33531868542))) (.leaf 512 .earlyPair (.coupled (215372312082) (33494238483))))
theorem certifiedThreeSubtree1557_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1557 ⟨158913789952, 163208757248, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1557_supported : certifiedThreeSubtree1557.supported := by
  norm_num [certifiedThreeSubtree1557, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1558 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (215179367865) (33500256303))) (.leaf 1024 .earlyPair (.coupled (215450706131) (33471981449)))
theorem certifiedThreeSubtree1558_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1558 ⟨158913789952, 163208757248, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1558_supported : certifiedThreeSubtree1558.supported := by
  norm_num [certifiedThreeSubtree1558, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1559 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214931012223) (33478113763))) (.leaf 1024 .bestConstant (.coupled (215211379552) (33452436056)))
theorem certifiedThreeSubtree1559_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1559 ⟨154618822656, 158913789952, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1559_supported : certifiedThreeSubtree1559.supported := by
  norm_num [certifiedThreeSubtree1559, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1560 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (215525300579) (33427104435))) (.leaf 512 .bestConstant (.coupled (215802328170) (33399935943)))
theorem certifiedThreeSubtree1560_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1560 ⟨154618822656, 158913789952, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1560_supported : certifiedThreeSubtree1560.supported := by
  norm_num [certifiedThreeSubtree1560, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1561 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (215770311739) (33447176020))) (.leaf 512 .earlyPair (.coupled (216038436125) (33417468524)))) (.split (.leaf 512 .bestConstant (.coupled (216073306092) (33370887962))) (.leaf 512 .earlyPair (.coupled (216338379042) (33340016160))))
theorem certifiedThreeSubtree1561_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1561 ⟨158913789952, 163208757248, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1561_supported : certifiedThreeSubtree1561.supported := by
  norm_num [certifiedThreeSubtree1561, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1562 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215413122124) (33519000706))) (.leaf 1024 .earlyPair (.coupled (215675703957) (33488218179)))
theorem certifiedThreeSubtree1562_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1562 ⟨163208757248, 167503724544, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1562_supported : certifiedThreeSubtree1562.supported := by
  norm_num [certifiedThreeSubtree1562, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
