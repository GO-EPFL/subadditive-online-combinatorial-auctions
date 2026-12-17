import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1669 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215521502269) (33727806942))
theorem certifiedThreeSubtree1669_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1669 ⟨206158430208, 207232172032, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1669_supported : certifiedThreeSubtree1669.supported := by
  norm_num [certifiedThreeSubtree1669, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1670 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215763763255) (33714211059))
theorem certifiedThreeSubtree1670_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1670 ⟨207232172032, 208305913856, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1670_supported : certifiedThreeSubtree1670.supported := by
  norm_num [certifiedThreeSubtree1670, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1671 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215807868282) (33693594418))) (.leaf 1024 .earlyPair (.coupled (215906132727) (33669523105)))
theorem certifiedThreeSubtree1671_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1671 ⟨206158430208, 208305913856, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1671_supported : certifiedThreeSubtree1671.supported := by
  norm_num [certifiedThreeSubtree1671, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1672 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215861456688) (33690005423))) (.leaf 1024 .earlyPair (.coupled (215958002117) (33665459238)))
theorem certifiedThreeSubtree1672_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1672 ⟨208305913856, 210453397504, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1672_supported : certifiedThreeSubtree1672.supported := by
  norm_num [certifiedThreeSubtree1672, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1673 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216003245577) (33645110106))) (.leaf 1024 .earlyPair (.coupled (216099218821) (33620360221)))
theorem certifiedThreeSubtree1673_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1673 ⟨208305913856, 210453397504, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1673_supported : certifiedThreeSubtree1673.supported := by
  norm_num [certifiedThreeSubtree1673, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1674 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215770451659) (33730906348))) (.leaf 1024 .earlyPair (.coupled (215865867988) (33706094578)))
theorem certifiedThreeSubtree1674_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1674 ⟨210453397504, 212600881152, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1674_supported : certifiedThreeSubtree1674.supported := by
  norm_num [certifiedThreeSubtree1674, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1675 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215912208841) (33685787354))) (.leaf 1024 .earlyPair (.coupled (216007056178) (33660773661)))
theorem certifiedThreeSubtree1675_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1675 ⟨210453397504, 212600881152, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1675_supported : certifiedThreeSubtree1675.supported := by
  norm_num [certifiedThreeSubtree1675, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1676 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215960155196) (33680949354))) (.leaf 1024 .earlyPair (.coupled (216053324880) (33655475320)))
theorem certifiedThreeSubtree1676_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1676 ⟨212600881152, 214748364800, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1676_supported : certifiedThreeSubtree1676.supported := by
  norm_num [certifiedThreeSubtree1676, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1677 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216100782588) (33635430065))) (.leaf 1024 .earlyPair (.coupled (216193399521) (33609761196)))
theorem certifiedThreeSubtree1677_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1677 ⟨212600881152, 214748364800, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1677_supported : certifiedThreeSubtree1677.supported := by
  norm_num [certifiedThreeSubtree1677, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1678 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216053411474) (33640577318))) (.leaf 1024 .earlyPair (.coupled (216147696437) (33615364410)))
theorem certifiedThreeSubtree1678_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1678 ⟨210453397504, 212600881152, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1678_supported : certifiedThreeSubtree1678.supported := by
  norm_num [certifiedThreeSubtree1678, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1679 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (216363459818) (33625839686))
theorem certifiedThreeSubtree1679_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1679 ⟨210453397504, 212600881152, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1679_supported : certifiedThreeSubtree1679.supported := by
  norm_num [certifiedThreeSubtree1679, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1680 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (216409226445) (33620047768))
theorem certifiedThreeSubtree1680_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1680 ⟨212600881152, 214748364800, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1680_supported : certifiedThreeSubtree1680.supported := by
  norm_num [certifiedThreeSubtree1680, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1681 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216666991935) (33563980098))) (.leaf 512 .earlyPair (.coupled (216902313643) (33568272743)))
theorem certifiedThreeSubtree1681_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1681 ⟨212600881152, 214748364800, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1681_supported : certifiedThreeSubtree1681.supported := by
  norm_num [certifiedThreeSubtree1681, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1682 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215438265649) (33802329596))
theorem certifiedThreeSubtree1682_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1682 ⟨214748364800, 215822106624, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1682_supported : certifiedThreeSubtree1682.supported := by
  norm_num [certifiedThreeSubtree1682, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1683 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215531457170) (33777037676))
theorem certifiedThreeSubtree1683_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1683 ⟨215822106624, 216895848448, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1683_supported : certifiedThreeSubtree1683.supported := by
  norm_num [certifiedThreeSubtree1683, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1684 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215580006686) (33756806580))
theorem certifiedThreeSubtree1684_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1684 ⟨214748364800, 215822106624, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1684_supported : certifiedThreeSubtree1684.supported := by
  norm_num [certifiedThreeSubtree1684, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1685 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215672635140) (33731315966))
theorem certifiedThreeSubtree1685_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1685 ⟨215822106624, 216895848448, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1685_supported : certifiedThreeSubtree1685.supported := by
  norm_num [certifiedThreeSubtree1685, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
