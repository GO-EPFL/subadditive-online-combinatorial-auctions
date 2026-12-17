import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1151 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285476703399) (71048837464))
theorem certifiedThreeSubtree1151_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1151 ⟨200789721088, 201326592000, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1151_supported : certifiedThreeSubtree1151.supported := by
  norm_num [certifiedThreeSubtree1151, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1152 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285537001260) (71059465842))
theorem certifiedThreeSubtree1152_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1152 ⟨201326592000, 201863462912, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1152_supported : certifiedThreeSubtree1152.supported := by
  norm_num [certifiedThreeSubtree1152, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1153 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285566657888) (71075291235))
theorem certifiedThreeSubtree1153_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1153 ⟨200789721088, 201326592000, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1153_supported : certifiedThreeSubtree1153.supported := by
  norm_num [certifiedThreeSubtree1153, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1154 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285626734917) (71086391582))
theorem certifiedThreeSubtree1154_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1154 ⟨201326592000, 201863462912, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1154_supported : certifiedThreeSubtree1154.supported := by
  norm_num [certifiedThreeSubtree1154, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1155 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285535388622) (71081610669))
theorem certifiedThreeSubtree1155_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1155 ⟨199715979264, 200252850176, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1155_supported : certifiedThreeSubtree1155.supported := by
  norm_num [certifiedThreeSubtree1155, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1156 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285596106530) (71090657793))
theorem certifiedThreeSubtree1156_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1156 ⟨200252850176, 200789721088, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1156_supported : certifiedThreeSubtree1156.supported := by
  norm_num [certifiedThreeSubtree1156, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1157 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214267271362) (33928773796))
theorem certifiedThreeSubtree1157_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1157 ⟨199715979264, 200252850176, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1157_supported : certifiedThreeSubtree1157.supported := by
  norm_num [certifiedThreeSubtree1157, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1158 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214321676636) (33918498267))
theorem certifiedThreeSubtree1158_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1158 ⟨200252850176, 200789721088, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1158_supported : certifiedThreeSubtree1158.supported := by
  norm_num [certifiedThreeSubtree1158, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1159 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214301402798) (33929411028))
theorem certifiedThreeSubtree1159_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1159 ⟨200789721088, 201326592000, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1159_supported : certifiedThreeSubtree1159.supported := by
  norm_num [certifiedThreeSubtree1159, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1160 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214355336982) (33919000273))
theorem certifiedThreeSubtree1160_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1160 ⟨201326592000, 201863462912, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1160_supported : certifiedThreeSubtree1160.supported := by
  norm_num [certifiedThreeSubtree1160, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1161 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214375761617) (33908123965))
theorem certifiedThreeSubtree1161_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1161 ⟨200789721088, 201326592000, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1161_supported : certifiedThreeSubtree1161.supported := by
  norm_num [certifiedThreeSubtree1161, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1162 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214644008723) (33923884992))
theorem certifiedThreeSubtree1162_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1162 ⟨201326592000, 201863462912, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1162_supported : certifiedThreeSubtree1162.supported := by
  norm_num [certifiedThreeSubtree1162, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1163 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285623306700) (71062606055))
theorem certifiedThreeSubtree1163_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1163 ⟨201863462912, 202937204736, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1163_supported : certifiedThreeSubtree1163.supported := by
  norm_num [certifiedThreeSubtree1163, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1164 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285517378472) (71036438448))
theorem certifiedThreeSubtree1164_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1164 ⟨201863462912, 202937204736, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1164_supported : certifiedThreeSubtree1164.supported := by
  norm_num [certifiedThreeSubtree1164, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1165 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285546803651) (71031825706))
theorem certifiedThreeSubtree1165_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1165 ⟨202937204736, 204010946560, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1165_supported : certifiedThreeSubtree1165.supported := by
  norm_num [certifiedThreeSubtree1165, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1166 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285636525876) (71058034807))
theorem certifiedThreeSubtree1166_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1166 ⟨202937204736, 204010946560, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1166_supported : certifiedThreeSubtree1166.supported := by
  norm_num [certifiedThreeSubtree1166, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1167 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285607322165) (71063250861))
theorem certifiedThreeSubtree1167_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1167 ⟨201863462912, 202937204736, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1167_supported : certifiedThreeSubtree1167.supported := by
  norm_num [certifiedThreeSubtree1167, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
