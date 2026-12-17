import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1636 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215302923151) (33808192468))
theorem certifiedThreeSubtree1636_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1636 ⟨207232172032, 208305913856, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1636_supported : certifiedThreeSubtree1636.supported := by
  norm_num [certifiedThreeSubtree1636, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1637 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215042436095) (33840872591))
theorem certifiedThreeSubtree1637_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1637 ⟨208305913856, 209379655680, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1637_supported : certifiedThreeSubtree1637.supported := by
  norm_num [certifiedThreeSubtree1637, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1638 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215114707999) (33818731711))
theorem certifiedThreeSubtree1638_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1638 ⟨208305913856, 209379655680, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1638_supported : certifiedThreeSubtree1638.supported := by
  norm_num [certifiedThreeSubtree1638, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1639 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215285206484) (33827673233))) (.leaf 1024 .earlyPair (.coupled (215357149210) (33805402032)))
theorem certifiedThreeSubtree1639_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1639 ⟨209379655680, 210453397504, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1639_supported : certifiedThreeSubtree1639.supported := by
  norm_num [certifiedThreeSubtree1639, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1640 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215330395785) (33806878301))) (.leaf 1024 .earlyPair (.coupled (215402350102) (33784664392)))
theorem certifiedThreeSubtree1640_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1640 ⟨208305913856, 209379655680, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1640_supported : certifiedThreeSubtree1640.supported := by
  norm_num [certifiedThreeSubtree1640, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1641 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215387464871) (33789953164))
theorem certifiedThreeSubtree1641_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1641 ⟨209379655680, 210453397504, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1641_supported : certifiedThreeSubtree1641.supported := by
  norm_num [certifiedThreeSubtree1641, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1642 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214951477864) (33882684570))
theorem certifiedThreeSubtree1642_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1642 ⟨210453397504, 211527139328, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1642_supported : certifiedThreeSubtree1642.supported := by
  norm_num [certifiedThreeSubtree1642, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1643 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215023724471) (33860428334))
theorem certifiedThreeSubtree1643_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1643 ⟨210453397504, 211527139328, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1643_supported : certifiedThreeSubtree1643.supported := by
  norm_num [certifiedThreeSubtree1643, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1644 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215049501966) (33858905180))
theorem certifiedThreeSubtree1644_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1644 ⟨211527139328, 212600881152, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1644_supported : certifiedThreeSubtree1644.supported := by
  norm_num [certifiedThreeSubtree1644, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1645 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215121447525) (33836541029))
theorem certifiedThreeSubtree1645_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1645 ⟨211527139328, 212600881152, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1645_supported : certifiedThreeSubtree1645.supported := by
  norm_num [certifiedThreeSubtree1645, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1646 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215095826188) (33838146593))
theorem certifiedThreeSubtree1646_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1646 ⟨210453397504, 211527139328, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1646_supported : certifiedThreeSubtree1646.supported := by
  norm_num [certifiedThreeSubtree1646, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1647 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215311399860) (33826118199))
theorem certifiedThreeSubtree1647_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1647 ⟨210453397504, 211527139328, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1647_supported : certifiedThreeSubtree1647.supported := by
  norm_num [certifiedThreeSubtree1647, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1648 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215336880387) (33824402719))) (.leaf 1024 .earlyPair (.coupled (215408513991) (33801968011)))
theorem certifiedThreeSubtree1648_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1648 ⟨211527139328, 212600881152, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1648_supported : certifiedThreeSubtree1648.supported := by
  norm_num [certifiedThreeSubtree1648, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1649 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215146358264) (33834775306))
theorem certifiedThreeSubtree1649_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1649 ⟨212600881152, 213674622976, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1649_supported : certifiedThreeSubtree1649.supported := by
  norm_num [certifiedThreeSubtree1649, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1650 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215361651870) (33822528012))
theorem certifiedThreeSubtree1650_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1650 ⟨212600881152, 213674622976, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1650_supported : certifiedThreeSubtree1650.supported := by
  norm_num [certifiedThreeSubtree1650, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1651 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215385718203) (33820495188))) (.leaf 1024 .earlyPair (.coupled (215457048475) (33797899794)))
theorem certifiedThreeSubtree1651_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1651 ⟨213674622976, 214748364800, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1651_supported : certifiedThreeSubtree1651.supported := by
  norm_num [certifiedThreeSubtree1651, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1652 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215391380274) (33806791612))
theorem certifiedThreeSubtree1652_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1652 ⟨212600881152, 213674622976, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1652_supported : certifiedThreeSubtree1652.supported := by
  norm_num [certifiedThreeSubtree1652, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
