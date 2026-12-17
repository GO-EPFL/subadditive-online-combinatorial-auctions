import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree805 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (214759692774) (33623735165))) (.leaf 512 .earlyPair (.coupled (215027114030) (33639550919)))) (.leaf 1024 .earlyPair (.coupled (214966612739) (33613195967)))
theorem certifiedThreeSubtree805_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree805 ⟨167503724544, 169651208192, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree805_supported : certifiedThreeSubtree805.supported := by
  norm_num [certifiedThreeSubtree805, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree806 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215074205776) (33621324829))) (.leaf 1024 .earlyPair (.coupled (215226532145) (33582396461)))
theorem certifiedThreeSubtree806_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree806 ⟨169651208192, 171798691840, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree806_supported : certifiedThreeSubtree806.supported := by
  norm_num [certifiedThreeSubtree806, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree807 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214585244190) (33631906827))) (.leaf 1024 .earlyPair (.coupled (214740822126) (33594455789)))
theorem certifiedThreeSubtree807_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree807 ⟨163208757248, 165356240896, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree807_supported : certifiedThreeSubtree807.supported := by
  norm_num [certifiedThreeSubtree807, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree808 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214855501158) (33604244288))) (.leaf 1024 .earlyPair (.coupled (215009467325) (33566175172)))
theorem certifiedThreeSubtree808_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree808 ⟨165356240896, 167503724544, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree808_supported : certifiedThreeSubtree808.supported := by
  norm_num [certifiedThreeSubtree808, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree809 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214895633560) (33556828307))) (.leaf 512 .earlyPair (.coupled (215334904663) (33541474228)))
theorem certifiedThreeSubtree809_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree809 ⟨163208757248, 165356240896, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree809_supported : certifiedThreeSubtree809.supported := by
  norm_num [certifiedThreeSubtree809, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree810 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215162686489) (33527937779))) (.leaf 512 .earlyPair (.coupled (215600299358) (33511747514)))
theorem certifiedThreeSubtree810_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree810 ⟨165356240896, 167503724544, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree810_supported : certifiedThreeSubtree810.supported := by
  norm_num [certifiedThreeSubtree810, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree811 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215119750664) (33574693295))) (.leaf 1024 .earlyPair (.coupled (215272153854) (33536027295)))
theorem certifiedThreeSubtree811_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree811 ⟨167503724544, 169651208192, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree811_supported : certifiedThreeSubtree811.supported := by
  norm_num [certifiedThreeSubtree811, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree812 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215378135731) (33543309683))) (.leaf 512 .earlyPair (.coupled (215814225572) (33526011009)))
theorem certifiedThreeSubtree812_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree812 ⟨169651208192, 171798691840, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree812_supported : certifiedThreeSubtree812.supported := by
  norm_num [certifiedThreeSubtree812, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree813 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (215708996091) (33519278177))) (.leaf 512 .earlyPair (.coupled (215859835577) (33480198968)))) (.leaf 1024 .earlyPair (.coupled (215886763722) (33501256063)))
theorem certifiedThreeSubtree813_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree813 ⟨167503724544, 171798691840, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree813_supported : certifiedThreeSubtree813.supported := by
  norm_num [certifiedThreeSubtree813, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree814 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283769000920) (70954083713))
theorem certifiedThreeSubtree814_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree814 ⟨171798691840, 176093659136, 137438953472, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree814_supported : certifiedThreeSubtree814.supported := by
  norm_num [certifiedThreeSubtree814, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree815 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284250020633) (70990989801))) (.leaf 1024 .earlyPair (.separate (284256953121) (71006173355)))
theorem certifiedThreeSubtree815_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree815 ⟨176093659136, 180388626432, 137438953472, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree815_supported : certifiedThreeSubtree815.supported := by
  norm_num [certifiedThreeSubtree815, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree816 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (284359194149) (71101909458))) (.leaf 512 .earlyPair (.separate (283906593706) (70951912132)))) (.split (.leaf 512 .earlyPair (.separate (283978567913) (71010906391))) (.leaf 512 .earlyPair (.separate (284306368836) (71070541302))))
theorem certifiedThreeSubtree816_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree816 ⟨171798691840, 176093659136, 146028888064, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree816_supported : certifiedThreeSubtree816.supported := by
  norm_num [certifiedThreeSubtree816, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree817 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284230499875) (71024073542))) (.leaf 512 .earlyPair (.separate (284545775951) (71079855021)))
theorem certifiedThreeSubtree817_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree817 ⟨176093659136, 180388626432, 146028888064, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree817_supported : certifiedThreeSubtree817.supported := by
  norm_num [certifiedThreeSubtree817, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree818 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284233631109) (71027001754))
theorem certifiedThreeSubtree818_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree818 ⟨176093659136, 178241142784, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree818_supported : certifiedThreeSubtree818.supported := by
  norm_num [certifiedThreeSubtree818, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree819 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284657864668) (71100905496))) (.leaf 1024 .earlyPair (.separate (284460767186) (71049907673)))
theorem certifiedThreeSubtree819_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree819 ⟨178241142784, 180388626432, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree819_supported : certifiedThreeSubtree819.supported := by
  norm_num [certifiedThreeSubtree819, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree820 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284485162872) (71005215186))
theorem certifiedThreeSubtree820_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree820 ⟨180388626432, 184683593728, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree820_supported : certifiedThreeSubtree820.supported := by
  norm_num [certifiedThreeSubtree820, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree821 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284462513910) (71020023666))) (.leaf 1024 .earlyPair (.separate (284373314794) (70971940622)))
theorem certifiedThreeSubtree821_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree821 ⟨180388626432, 184683593728, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree821_supported : certifiedThreeSubtree821.supported := by
  norm_num [certifiedThreeSubtree821, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree822 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284675111044) (71022511962))) (.leaf 1024 .earlyPair (.separate (284573907236) (70972629373)))
theorem certifiedThreeSubtree822_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree822 ⟨184683593728, 188978561024, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree822_supported : certifiedThreeSubtree822.supported := by
  norm_num [certifiedThreeSubtree822, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree823 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284668383594) (71030463744))
theorem certifiedThreeSubtree823_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree823 ⟨184683593728, 186831077376, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree823_supported : certifiedThreeSubtree823.supported := by
  norm_num [certifiedThreeSubtree823, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree824 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285072829003) (71096585952))) (.leaf 1024 .earlyPair (.separate (284870820671) (71046663267)))
theorem certifiedThreeSubtree824_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree824 ⟨186831077376, 188978561024, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree824_supported : certifiedThreeSubtree824.supported := by
  norm_num [certifiedThreeSubtree824, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree825 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284460619027) (71033256158))
theorem certifiedThreeSubtree825_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree825 ⟨180388626432, 182536110080, 146028888064, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree825_supported : certifiedThreeSubtree825.supported := by
  norm_num [certifiedThreeSubtree825, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
