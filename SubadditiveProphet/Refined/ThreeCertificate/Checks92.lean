import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1653 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215486258929) (33781966706))
theorem certifiedThreeSubtree1653_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1653 ⟨213674622976, 214748364800, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1653_supported : certifiedThreeSubtree1653.supported := by
  norm_num [certifiedThreeSubtree1653, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1654 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215341685124) (33810625487))
theorem certifiedThreeSubtree1654_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1654 ⟨210453397504, 211527139328, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1654_supported : certifiedThreeSubtree1654.supported := by
  norm_num [certifiedThreeSubtree1654, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1655 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215438271491) (33786274887))
theorem certifiedThreeSubtree1655_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1655 ⟨211527139328, 212600881152, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1655_supported : certifiedThreeSubtree1655.supported := by
  norm_num [certifiedThreeSubtree1655, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1656 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215484618185) (33765737119))
theorem certifiedThreeSubtree1656_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1656 ⟨210453397504, 211527139328, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1656_supported : certifiedThreeSubtree1656.supported := by
  norm_num [certifiedThreeSubtree1656, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1657 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215580621689) (33741178769))
theorem certifiedThreeSubtree1657_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1657 ⟨211527139328, 212600881152, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1657_supported : certifiedThreeSubtree1657.supported := by
  norm_num [certifiedThreeSubtree1657, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1658 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215533711704) (33761583142))
theorem certifiedThreeSubtree1658_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1658 ⟨212600881152, 213674622976, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1658_supported : certifiedThreeSubtree1658.supported := by
  norm_num [certifiedThreeSubtree1658, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1659 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215628017481) (33736555056))
theorem certifiedThreeSubtree1659_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1659 ⟨213674622976, 214748364800, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1659_supported : certifiedThreeSubtree1659.supported := by
  norm_num [certifiedThreeSubtree1659, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1660 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215818981891) (33726381038))) (.leaf 1024 .earlyPair (.coupled (215912710796) (33701104514)))
theorem certifiedThreeSubtree1660_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1660 ⟨212600881152, 214748364800, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1660_supported : certifiedThreeSubtree1660.supported := by
  norm_num [certifiedThreeSubtree1660, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1661 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215274727258) (33809343359))) (.leaf 1024 .earlyPair (.coupled (215346997252) (33787296407)))
theorem certifiedThreeSubtree1661_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1661 ⟨206158430208, 207232172032, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1661_supported : certifiedThreeSubtree1661.supported := by
  norm_num [certifiedThreeSubtree1661, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1662 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215333808312) (33792992193))
theorem certifiedThreeSubtree1662_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1662 ⟨207232172032, 208305913856, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1662_supported : certifiedThreeSubtree1662.supported := by
  norm_num [certifiedThreeSubtree1662, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1663 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215377913831) (33772140552))
theorem certifiedThreeSubtree1663_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1663 ⟨206158430208, 207232172032, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1663_supported : certifiedThreeSubtree1663.supported := by
  norm_num [certifiedThreeSubtree1663, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1664 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215477375782) (33748544006))
theorem certifiedThreeSubtree1664_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1664 ⟨207232172032, 208305913856, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1664_supported : certifiedThreeSubtree1664.supported := by
  norm_num [certifiedThreeSubtree1664, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1665 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215432695901) (33769259361))
theorem certifiedThreeSubtree1665_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1665 ⟨208305913856, 209379655680, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1665_supported : certifiedThreeSubtree1665.supported := by
  norm_num [certifiedThreeSubtree1665, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1666 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215530417954) (33745178148))
theorem certifiedThreeSubtree1666_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1666 ⟨209379655680, 210453397504, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1666_supported : certifiedThreeSubtree1666.supported := by
  norm_num [certifiedThreeSubtree1666, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1667 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215575668601) (33724597899))
theorem certifiedThreeSubtree1667_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1667 ⟨208305913856, 209379655680, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1667_supported : certifiedThreeSubtree1667.supported := by
  norm_num [certifiedThreeSubtree1667, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1668 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215816228887) (33710466454))
theorem certifiedThreeSubtree1668_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1668 ⟨209379655680, 210453397504, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1668_supported : certifiedThreeSubtree1668.supported := by
  norm_num [certifiedThreeSubtree1668, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
