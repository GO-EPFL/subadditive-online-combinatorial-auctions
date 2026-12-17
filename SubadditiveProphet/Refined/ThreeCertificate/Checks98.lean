import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1763 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218940868189) (33008269437))) (.leaf 256 .earlyPair (.coupled (219969872011) (33048078804)))) (.leaf 512 .earlyPair (.coupled (219815276315) (32985559402)))
theorem certifiedThreeSubtree1763_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1763 ⟨206158430208, 210453397504, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1763_supported : certifiedThreeSubtree1763.supported := by
  norm_num [certifiedThreeSubtree1763, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1764 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (219894348541) (32964213179))) (.leaf 512 .earlyPair (.coupled (220153436677) (32868655614)))
theorem certifiedThreeSubtree1764_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1764 ⟨210453397504, 214748364800, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1764_supported : certifiedThreeSubtree1764.supported := by
  norm_num [certifiedThreeSubtree1764, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1765 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220075986272) (32890974451))) (.leaf 512 .earlyPair (.coupled (220334836045) (32796189159)))) (.split (.leaf 512 .earlyPair (.coupled (220410719379) (32772918398))) (.leaf 256 .earlyPair (.coupled (221234174971) (32712728996))))
theorem certifiedThreeSubtree1765_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1765 ⟨206158430208, 214748364800, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1765_supported : certifiedThreeSubtree1765.supported := by
  norm_num [certifiedThreeSubtree1765, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1766 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220220725537) (32844339733))) (.leaf 256 .earlyPair (.coupled (221045108408) (32783326757)))) (.leaf 512 .earlyPair (.coupled (220909934780) (32771788306)))
theorem certifiedThreeSubtree1766_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1766 ⟨214748364800, 223338299392, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1766_supported : certifiedThreeSubtree1766.supported := by
  norm_num [certifiedThreeSubtree1766, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1767 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (221107289345) (32701987679))) (.leaf 512 .earlyPair (.coupled (221410599739) (32574632586)))
theorem certifiedThreeSubtree1767_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1767 ⟨214748364800, 223338299392, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1767_supported : certifiedThreeSubtree1767.supported := by
  norm_num [certifiedThreeSubtree1767, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1768 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219814724656) (32986360187))) (.leaf 512 .earlyPair (.coupled (220070985795) (32888208703)))) (.split (.leaf 512 .earlyPair (.coupled (220110286321) (32859057597))) (.leaf 256 .earlyPair (.coupled (220933368714) (32794790969))))
theorem certifiedThreeSubtree1768_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1768 ⟨223338299392, 231928233984, 171798691840, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1768_supported : certifiedThreeSubtree1768.supported := by
  norm_num [certifiedThreeSubtree1768, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1769 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (220895142799) (32825141111))) (.leaf 256 .earlyPair (.coupled (221147732762) (32726447095)))) (.leaf 512 .earlyPair (.coupled (220991360948) (32710560341)))
theorem certifiedThreeSubtree1769_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1769 ⟨223338299392, 231928233984, 180388626432, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1769_supported : certifiedThreeSubtree1769.supported := by
  norm_num [certifiedThreeSubtree1769, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1770 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220769044000) (32778148363))) (.leaf 512 .earlyPair (.coupled (221035396208) (32642322124)))) (.split (.leaf 256 .earlyPair (.coupled (221834680982) (32610103798))) (.leaf 256 .earlyPair (.coupled (222095768263) (32472088668))))
theorem certifiedThreeSubtree1770_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1770 ⟨231928233984, 240518168576, 171798691840, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1770_supported : certifiedThreeSubtree1770.supported := by
  norm_num [certifiedThreeSubtree1770, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1771 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (221205256197) (32642723319))) (.leaf 256 .earlyPair (.coupled (222055675539) (32543975730)))) (.split (.leaf 256 .earlyPair (.coupled (222268203588) (32477605025))) (.leaf 256 .earlyPair (.coupled (222544614164) (32342809130))))
theorem certifiedThreeSubtree1771_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1771 ⟨223338299392, 231928233984, 188978561024, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1771_supported : certifiedThreeSubtree1771.supported := by
  norm_num [certifiedThreeSubtree1771, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1772 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (222324385328) (32407566306))) (.leaf 256 .earlyPair (.coupled (222580461144) (32268064187)))) (.split (.leaf 256 .earlyPair (.coupled (222808260635) (32204878836))) (.leaf 128 .earlyPair (.coupled (224782088926) (32240474300))))
theorem certifiedThreeSubtree1772_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1772 ⟨231928233984, 240518168576, 188978561024, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1772_supported : certifiedThreeSubtree1772.supported := by
  norm_num [certifiedThreeSubtree1772, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1773 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218902334005) (33267261594))) (.leaf 512 .earlyPair (.coupled (219159329519) (33166148703)))) (.split (.leaf 512 .earlyPair (.coupled (219166737310) (33133075635))) (.leaf 512 .earlyPair (.coupled (219420794165) (33031060851))))
theorem certifiedThreeSubtree1773_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1773 ⟨240518168576, 249108103168, 137438953472, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1773_supported : certifiedThreeSubtree1773.supported := by
  norm_num [certifiedThreeSubtree1773, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1774 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219414751615) (33064939356))) (.leaf 256 .earlyPair (.coupled (220240483869) (32998335560)))) (.leaf 512 .earlyPair (.coupled (220052778294) (32979459846)))
theorem certifiedThreeSubtree1774_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1774 ⟨240518168576, 249108103168, 146028888064, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1774_supported : certifiedThreeSubtree1774.supported := by
  norm_num [certifiedThreeSubtree1774, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1775 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219797963256) (33046091630))) (.leaf 512 .earlyPair (.coupled (220034328609) (32903754013)))) (.split (.leaf 512 .earlyPair (.coupled (220296539771) (32838740175))) (.leaf 256 .earlyPair (.coupled (221099765545) (32727897887))))
theorem certifiedThreeSubtree1775_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1775 ⟨249108103168, 257698037760, 137438953472, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1775_supported : certifiedThreeSubtree1775.supported := by
  norm_num [certifiedThreeSubtree1775, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1776 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220299636580) (32912594311))) (.leaf 512 .earlyPair (.coupled (220550858896) (32773498861)))) (.split (.leaf 512 .earlyPair (.coupled (220797180982) (32708027236))) (.leaf 256 .earlyPair (.coupled (221613849585) (32600443180))))
theorem certifiedThreeSubtree1776_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1776 ⟨240518168576, 249108103168, 154618822656, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1776_supported : certifiedThreeSubtree1776.supported := by
  norm_num [certifiedThreeSubtree1776, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1777 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (221360774669) (32664281614))) (.leaf 256 .earlyPair (.coupled (221590770257) (32518558471)))) (.split (.leaf 256 .earlyPair (.coupled (221847638568) (32456266246))) (.leaf 256 .earlyPair (.coupled (222079981468) (32309272499))))
theorem certifiedThreeSubtree1777_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1777 ⟨249108103168, 257698037760, 154618822656, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1777_supported : certifiedThreeSubtree1777.supported := by
  norm_num [certifiedThreeSubtree1777, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1778 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (220846974594) (32791294390))) (.leaf 256 .earlyPair (.coupled (221123875529) (32642494476)))) (.split (.leaf 256 .earlyPair (.coupled (221348309461) (32580633879))) (.leaf 256 .earlyPair (.coupled (221633577821) (32430626149))))) (.split (.split (.leaf 256 .earlyPair (.coupled (221435947149) (32490986518))) (.leaf 128 .earlyPair (.coupled (223513726249) (32515164559)))) (.split (.leaf 128 .earlyPair (.coupled (223119944689) (32340333856))) (.leaf 128 .earlyPair (.coupled (224033712964) (32298893012)))))
theorem certifiedThreeSubtree1778_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1778 ⟨257698037760, 274877906944, 137438953472, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1778_supported : certifiedThreeSubtree1778.supported := by
  norm_num [certifiedThreeSubtree1778, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1779 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (221848020244) (32370055370))) (.leaf 128 .earlyPair (.coupled (223872594910) (32396144374)))) (.split (.leaf 128 .earlyPair (.coupled (223499181097) (32222042204))) (.leaf 128 .earlyPair (.coupled (224375383693) (32182355200))))) (.split (.leaf 256 .earlyPair (.coupled (223713114840) (32164469342))) (.leaf 256 .earlyPair (.coupled (224226301681) (31949062759))))
theorem certifiedThreeSubtree1779_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1779 ⟨257698037760, 274877906944, 154618822656, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1779_supported : certifiedThreeSubtree1779.supported := by
  norm_num [certifiedThreeSubtree1779, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1780 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (221858884378) (32536379860))) (.leaf 256 .earlyPair (.coupled (222100035156) (32393754880)))) (.split (.leaf 256 .earlyPair (.coupled (222344346786) (32331021825))) (.leaf 256 .earlyPair (.coupled (222580815893) (32187062619))))) (.split (.split (.leaf 256 .earlyPair (.coupled (222329189310) (32248275644))) (.leaf 128 .earlyPair (.coupled (224301659597) (32276304998)))) (.leaf 256 .earlyPair (.coupled (223965068949) (32142833639))))
theorem certifiedThreeSubtree1780_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1780 ⟨240518168576, 257698037760, 171798691840, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1780_supported : certifiedThreeSubtree1780.supported := by
  norm_num [certifiedThreeSubtree1780, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1781 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (222824310302) (32125630962))) (.leaf 128 .earlyPair (.coupled (224787559941) (32155632609)))) (.leaf 256 .earlyPair (.coupled (224445484178) (32022907079)))) (.split (.leaf 256 .earlyPair (.coupled (224443800047) (31931964787))) (.leaf 256 .earlyPair (.coupled (224920224520) (31721366558))))
theorem certifiedThreeSubtree1781_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1781 ⟨240518168576, 257698037760, 188978561024, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1781_supported : certifiedThreeSubtree1781.supported := by
  norm_num [certifiedThreeSubtree1781, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1782 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (224044865402) (32048614550))) (.leaf 256 .earlyPair (.coupled (224539470909) (31835607626)))) (.split (.leaf 256 .earlyPair (.coupled (224735027344) (31734064102))) (.leaf 128 .earlyPair (.coupled (226410884019) (31576976605))))) (.split (.split (.leaf 256 .earlyPair (.coupled (225030026499) (31622960399))) (.leaf 128 .earlyPair (.coupled (226673780583) (31468253629)))) (.leaf 256 .earlyPair (.coupled (226502741523) (31377696092))))
theorem certifiedThreeSubtree1782_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1782 ⟨257698037760, 274877906944, 171798691840, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1782_supported : certifiedThreeSubtree1782.supported := by
  norm_num [certifiedThreeSubtree1782, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1783 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220970120932) (32753798590))) (.leaf 512 .earlyPair (.coupled (221295861854) (32631918081)))) (.split (.leaf 512 .earlyPair (.coupled (221475504815) (32561573405))) (.leaf 256 .earlyPair (.coupled (222361765722) (32472262025))))
theorem certifiedThreeSubtree1783_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1783 ⟨206158430208, 214748364800, 206158430208, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1783_supported : certifiedThreeSubtree1783.supported := by
  norm_num [certifiedThreeSubtree1783, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1784 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (222174591090) (32540808382))) (.leaf 256 .earlyPair (.coupled (222472133805) (32410987230)))) (.split (.leaf 256 .earlyPair (.coupled (222667328659) (32344117526))) (.leaf 256 .earlyPair (.coupled (222959392626) (32212574278))))
theorem certifiedThreeSubtree1784_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1784 ⟨214748364800, 223338299392, 206158430208, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1784_supported : certifiedThreeSubtree1784.supported := by
  norm_num [certifiedThreeSubtree1784, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1785 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (222539963472) (32403448173))) (.leaf 256 .earlyPair (.coupled (222853644014) (32276990699)))) (.split (.leaf 256 .earlyPair (.coupled (223030928754) (32209601174))) (.leaf 256 .earlyPair (.coupled (223339012132) (32081348353))))) (.split (.split (.leaf 256 .earlyPair (.coupled (223153669553) (32147087660))) (.leaf 128 .earlyPair (.coupled (225144396847) (32190718262)))) (.split (.leaf 128 .earlyPair (.coupled (224764407732) (32015197688))) (.leaf 128 .earlyPair (.coupled (225617989766) (31989608240)))))
theorem certifiedThreeSubtree1785_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1785 ⟨206158430208, 223338299392, 223338299392, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1785_supported : certifiedThreeSubtree1785.supported := by
  norm_num [certifiedThreeSubtree1785, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
