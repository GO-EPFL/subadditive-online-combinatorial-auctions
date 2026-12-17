import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1620 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214869352841) (33886023914))
theorem certifiedThreeSubtree1620_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1620 ⟨207232172032, 208305913856, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1620_supported : certifiedThreeSubtree1620.supported := by
  norm_num [certifiedThreeSubtree1620, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1621 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214736112008) (33917528665))) (.leaf 1024 .earlyPair (.coupled (214858251328) (33921721950)))
theorem certifiedThreeSubtree1621_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1621 ⟨208305913856, 209379655680, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1621_supported : certifiedThreeSubtree1621.supported := by
  norm_num [certifiedThreeSubtree1621, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1622 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214824738390) (33907137192))
theorem certifiedThreeSubtree1622_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1622 ⟨208305913856, 209379655680, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1622_supported : certifiedThreeSubtree1622.supported := by
  norm_num [certifiedThreeSubtree1622, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1623 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214852273530) (33906108497))
theorem certifiedThreeSubtree1623_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1623 ⟨209379655680, 210453397504, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1623_supported : certifiedThreeSubtree1623.supported := by
  norm_num [certifiedThreeSubtree1623, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1624 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214924825635) (33883962051))
theorem certifiedThreeSubtree1624_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1624 ⟨209379655680, 210453397504, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1624_supported : certifiedThreeSubtree1624.supported := by
  norm_num [certifiedThreeSubtree1624, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1625 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214897451924) (33885075601))
theorem certifiedThreeSubtree1625_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1625 ⟨208305913856, 209379655680, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1625_supported : certifiedThreeSubtree1625.supported := by
  norm_num [certifiedThreeSubtree1625, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1626 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214970017610) (33862987316))
theorem certifiedThreeSubtree1626_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1626 ⟨208305913856, 209379655680, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1626_supported : certifiedThreeSubtree1626.supported := by
  norm_num [certifiedThreeSubtree1626, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1627 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214997231021) (33861789434))
theorem certifiedThreeSubtree1627_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1627 ⟨209379655680, 210453397504, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1627_supported : certifiedThreeSubtree1627.supported := by
  norm_num [certifiedThreeSubtree1627, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1628 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215069490364) (33839590838))
theorem certifiedThreeSubtree1628_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1628 ⟨209379655680, 210453397504, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1628_supported : certifiedThreeSubtree1628.supported := by
  norm_num [certifiedThreeSubtree1628, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1629 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214840524214) (33886805777))
theorem certifiedThreeSubtree1629_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1629 ⟨206158430208, 207232172032, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1629_supported : certifiedThreeSubtree1629.supported := by
  norm_num [certifiedThreeSubtree1629, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1630 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214913415084) (33864888422))
theorem certifiedThreeSubtree1630_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1630 ⟨206158430208, 207232172032, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1630_supported : certifiedThreeSubtree1630.supported := by
  norm_num [certifiedThreeSubtree1630, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1631 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214942080331) (33864020718))
theorem certifiedThreeSubtree1631_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1631 ⟨207232172032, 208305913856, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1631_supported : certifiedThreeSubtree1631.supported := by
  norm_num [certifiedThreeSubtree1631, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1632 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215014659475) (33841990602))
theorem certifiedThreeSubtree1632_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1632 ⟨207232172032, 208305913856, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1632_supported : certifiedThreeSubtree1632.supported := by
  norm_num [certifiedThreeSubtree1632, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1633 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214986156459) (33842943669))
theorem certifiedThreeSubtree1633_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1633 ⟨206158430208, 207232172032, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1633_supported : certifiedThreeSubtree1633.supported := by
  norm_num [certifiedThreeSubtree1633, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1634 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215058748829) (33820971838))
theorem certifiedThreeSubtree1634_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1634 ⟨206158430208, 207232172032, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1634_supported : certifiedThreeSubtree1634.supported := by
  norm_num [certifiedThreeSubtree1634, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1635 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215087090867) (33819933874))
theorem certifiedThreeSubtree1635_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1635 ⟨207232172032, 208305913856, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1635_supported : certifiedThreeSubtree1635.supported := by
  norm_num [certifiedThreeSubtree1635, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
