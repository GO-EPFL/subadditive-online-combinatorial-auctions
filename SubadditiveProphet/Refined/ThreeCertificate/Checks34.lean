import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree650 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283031729443) (71178459904))) (.leaf 1024 .bestConstant (.coupled (211988081824) (33712750741)))
theorem certifiedThreeSubtree650_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree650 ⟨146028888064, 148176371712, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree650_supported : certifiedThreeSubtree650.supported := by
  norm_num [certifiedThreeSubtree650, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree651 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211994982390) (33685852368))) (.leaf 1024 .bestConstant (.coupled (212158501000) (33681249383)))
theorem certifiedThreeSubtree651_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree651 ⟨146028888064, 148176371712, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree651_supported : certifiedThreeSubtree651.supported := by
  norm_num [certifiedThreeSubtree651, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree652 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212150771476) (33707944887))) (.leaf 1024 .bestConstant (.coupled (212311595172) (33702525422)))
theorem certifiedThreeSubtree652_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree652 ⟨148176371712, 150323855360, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree652_supported : certifiedThreeSubtree652.supported := by
  norm_num [certifiedThreeSubtree652, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree653 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212320145407) (33676030345))) (.leaf 1024 .bestConstant (.coupled (212479940605) (33670204930)))
theorem certifiedThreeSubtree653_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree653 ⟨148176371712, 150323855360, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree653_supported : certifiedThreeSubtree653.supported := by
  norm_num [certifiedThreeSubtree653, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree654 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212165500832) (33654511037))) (.leaf 1024 .bestConstant (.coupled (212327970473) (33649493176)))
theorem certifiedThreeSubtree654_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree654 ⟨146028888064, 148176371712, 201863462912, 204010946560⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree654_supported : certifiedThreeSubtree654.supported := by
  norm_num [certifiedThreeSubtree654, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree655 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (212621353440) (33647520253))) (.leaf 512 .bestConstant (.coupled (212913520371) (33672407988)))
theorem certifiedThreeSubtree655_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree655 ⟨146028888064, 148176371712, 204010946560, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree655_supported : certifiedThreeSubtree655.supported := by
  norm_num [certifiedThreeSubtree655, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree656 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (212774869767) (33668310658))) (.leaf 512 .bestConstant (.coupled (213064788114) (33692436851)))) (.split (.leaf 512 .bestConstant (.coupled (212942247744) (33635792824))) (.leaf 512 .bestConstant (.coupled (213231152200) (33659435584))))
theorem certifiedThreeSubtree656_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree656 ⟨148176371712, 150323855360, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree656_supported : certifiedThreeSubtree656.supported := by
  norm_num [certifiedThreeSubtree656, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree657 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212470577700) (33696501977))) (.leaf 1024 .bestConstant (.coupled (212627743367) (33689884032)))
theorem certifiedThreeSubtree657_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree657 ⟨150323855360, 152471339008, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree657_supported : certifiedThreeSubtree657.supported := by
  norm_num [certifiedThreeSubtree657, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree658 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212637911024) (33663782654))) (.leaf 1024 .bestConstant (.coupled (212794080645) (33656772888)))
theorem certifiedThreeSubtree658_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree658 ⟨150323855360, 152471339008, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree658_supported : certifiedThreeSubtree658.supported := by
  norm_num [certifiedThreeSubtree658, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree659 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212783116022) (33682680878))) (.leaf 1024 .bestConstant (.coupled (212936719069) (33674901603)))
theorem certifiedThreeSubtree659_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree659 ⟨152471339008, 154618822656, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree659_supported : certifiedThreeSubtree659.supported := by
  norm_num [certifiedThreeSubtree659, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree660 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (213234638032) (33673203412))) (.leaf 512 .bestConstant (.coupled (213519219202) (33695379827)))
theorem certifiedThreeSubtree660_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree660 ⟨152471339008, 154618822656, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree660_supported : certifiedThreeSubtree660.supported := by
  norm_num [certifiedThreeSubtree660, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree661 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (213090491720) (33655000816))) (.leaf 512 .bestConstant (.coupled (213377212553) (33677903897)))) (.leaf 1024 .bestConstant (.coupled (213325288354) (33654380899)))
theorem certifiedThreeSubtree661_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree661 ⟨150323855360, 152471339008, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree661_supported : certifiedThreeSubtree661.supported := by
  norm_num [certifiedThreeSubtree661, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree662 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (213398979686) (33639372998))) (.leaf 512 .bestConstant (.coupled (213682597023) (33661087999)))) (.leaf 1024 .bestConstant (.coupled (213629143712) (33637084715)))
theorem certifiedThreeSubtree662_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree662 ⟨152471339008, 154618822656, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree662_supported : certifiedThreeSubtree662.supported := by
  norm_num [certifiedThreeSubtree662, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree663 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283183341016) (71047816073))) (.leaf 512 .bestConstant (.separate (283559592881) (71135146735)))
theorem certifiedThreeSubtree663_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree663 ⟨154618822656, 158913789952, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree663_supported : certifiedThreeSubtree663.supported := by
  norm_num [certifiedThreeSubtree663, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree664 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (283210055914) (71073802088))
theorem certifiedThreeSubtree664_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree664 ⟨154618822656, 156766306304, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree664_supported : certifiedThreeSubtree664.supported := by
  norm_num [certifiedThreeSubtree664, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree665 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283685014637) (71146014884))) (.leaf 1024 .bestConstant (.separate (283499778975) (71106987388)))
theorem certifiedThreeSubtree665_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree665 ⟨156766306304, 158913789952, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree665_supported : certifiedThreeSubtree665.supported := by
  norm_num [certifiedThreeSubtree665, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree666 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283535236555) (71096538320))
theorem certifiedThreeSubtree666_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree666 ⟨158913789952, 161061273600, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree666_supported : certifiedThreeSubtree666.supported := by
  norm_num [certifiedThreeSubtree666, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree667 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (283697087305) (71113762829))
theorem certifiedThreeSubtree667_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree667 ⟨161061273600, 163208757248, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree667_supported : certifiedThreeSubtree667.supported := by
  norm_num [certifiedThreeSubtree667, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree668 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283657945551) (71116391514))
theorem certifiedThreeSubtree668_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree668 ⟨158913789952, 161061273600, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree668_supported : certifiedThreeSubtree668.supported := by
  norm_num [certifiedThreeSubtree668, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
