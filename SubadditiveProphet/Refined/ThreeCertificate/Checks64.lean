import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1168 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285507137012) (71041434748))
theorem certifiedThreeSubtree1168_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1168 ⟨201863462912, 202400333824, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1168_supported : certifiedThreeSubtree1168.supported := by
  norm_num [certifiedThreeSubtree1168, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1169 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285566795901) (71052974153))
theorem certifiedThreeSubtree1169_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1169 ⟨202400333824, 202937204736, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1169_supported : certifiedThreeSubtree1169.supported := by
  norm_num [certifiedThreeSubtree1169, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1170 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285536515784) (71036887669))
theorem certifiedThreeSubtree1170_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1170 ⟨202937204736, 203474075648, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1170_supported : certifiedThreeSubtree1170.supported := by
  norm_num [certifiedThreeSubtree1170, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1171 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285595539650) (71045486806))
theorem certifiedThreeSubtree1171_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1171 ⟨203474075648, 204010946560, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1171_supported : certifiedThreeSubtree1171.supported := by
  norm_num [certifiedThreeSubtree1171, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1172 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285626027759) (71063652717))
theorem certifiedThreeSubtree1172_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1172 ⟨202937204736, 203474075648, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1172_supported : certifiedThreeSubtree1172.supported := by
  norm_num [certifiedThreeSubtree1172, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1173 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285684834975) (71072229428))
theorem certifiedThreeSubtree1173_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1173 ⟨203474075648, 204010946560, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1173_supported : certifiedThreeSubtree1173.supported := by
  norm_num [certifiedThreeSubtree1173, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1174 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285664682254) (71049517356))
theorem certifiedThreeSubtree1174_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1174 ⟨204010946560, 205084688384, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1174_supported : certifiedThreeSubtree1174.supported := by
  norm_num [certifiedThreeSubtree1174, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1175 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285564845200) (71030266961))
theorem certifiedThreeSubtree1175_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1175 ⟨204010946560, 204547817472, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1175_supported : certifiedThreeSubtree1175.supported := by
  norm_num [certifiedThreeSubtree1175, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1176 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285623238002) (71040484617))
theorem certifiedThreeSubtree1176_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1176 ⟨204547817472, 205084688384, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1176_supported : certifiedThreeSubtree1176.supported := by
  norm_num [certifiedThreeSubtree1176, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1177 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285592130780) (71022256697))
theorem certifiedThreeSubtree1177_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1177 ⟨205084688384, 205621559296, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1177_supported : certifiedThreeSubtree1177.supported := by
  norm_num [certifiedThreeSubtree1177, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1178 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285649896312) (71033115767))
theorem certifiedThreeSubtree1178_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1178 ⟨205621559296, 206158430208, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1178_supported : certifiedThreeSubtree1178.supported := by
  norm_num [certifiedThreeSubtree1178, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1179 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285681209648) (71048840307))
theorem certifiedThreeSubtree1179_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1179 ⟨205084688384, 205621559296, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1179_supported : certifiedThreeSubtree1179.supported := by
  norm_num [certifiedThreeSubtree1179, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1180 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285738762457) (71059073576))
theorem certifiedThreeSubtree1180_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1180 ⟨205621559296, 206158430208, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1180_supported : certifiedThreeSubtree1180.supported := by
  norm_num [certifiedThreeSubtree1180, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1181 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285654139504) (71056384109))
theorem certifiedThreeSubtree1181_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1181 ⟨204010946560, 204547817472, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1181_supported : certifiedThreeSubtree1181.supported := by
  norm_num [certifiedThreeSubtree1181, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1182 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285712317568) (71067139923))
theorem certifiedThreeSubtree1182_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1182 ⟨204547817472, 205084688384, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1182_supported : certifiedThreeSubtree1182.supported := by
  norm_num [certifiedThreeSubtree1182, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1183 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214399234977) (33930262551))
theorem certifiedThreeSubtree1183_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1183 ⟨204010946560, 204547817472, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1183_supported : certifiedThreeSubtree1183.supported := by
  norm_num [certifiedThreeSubtree1183, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
