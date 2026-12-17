import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1743 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217952983662) (33380301552))) (.leaf 512 .earlyPair (.coupled (218107402068) (33319545649)))) (.split (.leaf 512 .earlyPair (.coupled (218217842725) (33283127040))) (.leaf 512 .earlyPair (.coupled (218370524681) (33221800069))))
theorem certifiedThreeSubtree1743_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1743 ⟨227633266688, 231928233984, 146028888064, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1743_supported : certifiedThreeSubtree1743.supported := by
  norm_num [certifiedThreeSubtree1743, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1744 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217729967553) (33453854893))) (.leaf 512 .earlyPair (.coupled (217880340406) (33392180110)))) (.split (.leaf 512 .earlyPair (.coupled (217994896304) (33355896465))) (.leaf 512 .earlyPair (.coupled (218143550670) (33293661507))))
theorem certifiedThreeSubtree1744_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1744 ⟨231928233984, 236223201280, 137438953472, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1744_supported : certifiedThreeSubtree1744.supported := by
  norm_num [certifiedThreeSubtree1744, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1745 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218026996948) (33329492977))) (.leaf 512 .earlyPair (.coupled (218170004260) (33265820874)))) (.split (.leaf 512 .earlyPair (.coupled (218288536971) (33230435125))) (.leaf 256 .earlyPair (.coupled (219299824059) (33262132269))))
theorem certifiedThreeSubtree1745_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1745 ⟨236223201280, 240518168576, 137438953472, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1745_supported : certifiedThreeSubtree1745.supported := by
  norm_num [certifiedThreeSubtree1745, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1746 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (218570459199) (33308048479))) (.split (.leaf 512 .earlyPair (.coupled (218519499860) (33159468566))) (.leaf 256 .earlyPair (.coupled (219532201870) (33191770108))))
theorem certifiedThreeSubtree1746_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1746 ⟨231928233984, 236223201280, 146028888064, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1746_supported : certifiedThreeSubtree1746.supported := by
  norm_num [certifiedThreeSubtree1746, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1747 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (219142674704) (33197416790))) (.leaf 512 .earlyPair (.coupled (219399514443) (33097041067)))
theorem certifiedThreeSubtree1747_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1747 ⟨236223201280, 240518168576, 146028888064, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1747_supported : certifiedThreeSubtree1747.supported := by
  norm_num [certifiedThreeSubtree1747, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1748 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218167694073) (33306471849))) (.leaf 512 .earlyPair (.coupled (218326202897) (33246640006)))) (.split (.leaf 512 .earlyPair (.coupled (218432467003) (33210083822))) (.leaf 512 .earlyPair (.coupled (218589221095) (33149669875))))
theorem certifiedThreeSubtree1748_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1748 ⟨223338299392, 227633266688, 154618822656, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1748_supported : certifiedThreeSubtree1748.supported := by
  norm_num [certifiedThreeSubtree1748, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1749 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218480915234) (33185768893))) (.leaf 256 .earlyPair (.coupled (219497155302) (33219860945)))) (.split (.leaf 256 .earlyPair (.coupled (219313983253) (33124584131))) (.leaf 256 .earlyPair (.coupled (219756396830) (33121150578))))
theorem certifiedThreeSubtree1749_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1749 ⟨227633266688, 231928233984, 154618822656, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1749_supported : certifiedThreeSubtree1749.supported := by
  norm_num [certifiedThreeSubtree1749, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1750 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218695426557) (33113502354))) (.leaf 256 .earlyPair (.coupled (219713205808) (33148220466)))) (.leaf 512 .earlyPair (.coupled (219556765630) (33084370146)))
theorem certifiedThreeSubtree1750_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1750 ⟨223338299392, 227633266688, 163208757248, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1750_supported : certifiedThreeSubtree1750.supported := by
  norm_num [certifiedThreeSubtree1750, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1751 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (219598988134) (33056970561))) (.leaf 512 .earlyPair (.coupled (219855461262) (32958075452)))
theorem certifiedThreeSubtree1751_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1751 ⟨227633266688, 231928233984, 163208757248, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1751_supported : certifiedThreeSubtree1751.supported := by
  norm_num [certifiedThreeSubtree1751, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1752 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219374931221) (33127321228))) (.leaf 512 .earlyPair (.coupled (219631597037) (33027684715)))) (.split (.leaf 512 .earlyPair (.coupled (219654756451) (32996560152))) (.leaf 256 .earlyPair (.coupled (220479624701) (32930731042))))
theorem certifiedThreeSubtree1752_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1752 ⟨231928233984, 240518168576, 154618822656, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1752_supported : certifiedThreeSubtree1752.supported := by
  norm_num [certifiedThreeSubtree1752, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1753 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219886640246) (32927934262))) (.leaf 256 .earlyPair (.coupled (220710625269) (32862884173)))) (.leaf 512 .earlyPair (.coupled (220538429642) (32845491685)))
theorem certifiedThreeSubtree1753_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1753 ⟨231928233984, 240518168576, 163208757248, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1753_supported : certifiedThreeSubtree1753.supported := by
  norm_num [certifiedThreeSubtree1753, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1754 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217578412826) (33359037606))) (.leaf 1024 .earlyPair (.coupled (217761582766) (33305833169)))
theorem certifiedThreeSubtree1754_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1754 ⟨206158430208, 210453397504, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1754_supported : certifiedThreeSubtree1754.supported := by
  norm_num [certifiedThreeSubtree1754, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1755 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217850866639) (33267044684))) (.leaf 512 .earlyPair (.coupled (218317377485) (33232299473)))
theorem certifiedThreeSubtree1755_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1755 ⟨206158430208, 210453397504, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1755_supported : certifiedThreeSubtree1755.supported := by
  norm_num [certifiedThreeSubtree1755, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1756 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217940552985) (33251433565))) (.leaf 512 .earlyPair (.coupled (218400896695) (33214830012)))
theorem certifiedThreeSubtree1756_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1756 ⟨210453397504, 214748364800, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1756_supported : certifiedThreeSubtree1756.supported := by
  norm_num [certifiedThreeSubtree1756, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1757 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (218494363768) (33177042636))) (.leaf 512 .earlyPair (.coupled (218667290917) (33120650193)))
theorem certifiedThreeSubtree1757_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1757 ⟨210453397504, 214748364800, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1757_supported : certifiedThreeSubtree1757.supported := by
  norm_num [certifiedThreeSubtree1757, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1758 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218406463130) (33193949180))) (.leaf 512 .earlyPair (.coupled (218585623932) (33139179071)))) (.split (.leaf 512 .earlyPair (.coupled (218674658603) (33101238389))) (.leaf 512 .earlyPair (.coupled (218851899635) (33045805722))))
theorem certifiedThreeSubtree1758_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1758 ⟨206158430208, 210453397504, 180388626432, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1758_supported : certifiedThreeSubtree1758.supported := by
  norm_num [certifiedThreeSubtree1758, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1759 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218760700978) (33083265657))) (.leaf 512 .earlyPair (.coupled (218931773191) (33026240238)))) (.split (.leaf 256 .earlyPair (.coupled (219594991289) (33026511324))) (.leaf 256 .earlyPair (.coupled (220050053664) (33027129771))))
theorem certifiedThreeSubtree1759_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1759 ⟨210453397504, 214748364800, 180388626432, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1759_supported : certifiedThreeSubtree1759.supported := by
  norm_num [certifiedThreeSubtree1759, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1760 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218571687659) (33157960234))) (.leaf 512 .earlyPair (.coupled (218738520984) (33099993279)))) (.split (.leaf 512 .earlyPair (.coupled (218836237026) (33063153224))) (.leaf 256 .earlyPair (.coupled (219859439915) (33100371960))))
theorem certifiedThreeSubtree1760_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1760 ⟨214748364800, 219043332096, 171798691840, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1760_supported : certifiedThreeSubtree1760.supported := by
  norm_num [certifiedThreeSubtree1760, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1761 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (219472283444) (33077751097))) (.leaf 256 .earlyPair (.coupled (219920847225) (33076310455)))) (.leaf 512 .earlyPair (.coupled (219764260649) (33012739959)))
theorem certifiedThreeSubtree1761_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1761 ⟨219043332096, 223338299392, 171798691840, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1761_supported : certifiedThreeSubtree1761.supported := by
  norm_num [certifiedThreeSubtree1761, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1762 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219703891163) (33037164164))) (.leaf 512 .earlyPair (.coupled (219963196850) (32940837101)))) (.split (.leaf 512 .earlyPair (.coupled (220022014541) (32915485044))) (.leaf 512 .earlyPair (.coupled (220278043607) (32818079549))))
theorem certifiedThreeSubtree1762_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1762 ⟨214748364800, 223338299392, 180388626432, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1762_supported : certifiedThreeSubtree1762.supported := by
  norm_num [certifiedThreeSubtree1762, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
