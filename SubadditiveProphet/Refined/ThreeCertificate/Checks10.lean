import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree213 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285627741711) (70936129615))
theorem certifiedThreeSubtree213_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree213 ⟨210453397504, 212600881152, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree213_supported : certifiedThreeSubtree213.supported := by
  norm_num [certifiedThreeSubtree213, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree214 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285823518386) (70999866951))) (.leaf 1024 .earlyPair (.separate (285542078479) (70918402059)))
theorem certifiedThreeSubtree214_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree214 ⟨210453397504, 212600881152, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree214_supported : certifiedThreeSubtree214.supported := by
  norm_num [certifiedThreeSubtree214, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree215 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285867670899) (70991875137))) (.leaf 1024 .earlyPair (.separate (285583657328) (70899417157)))
theorem certifiedThreeSubtree215_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree215 ⟨212600881152, 214748364800, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree215_supported : certifiedThreeSubtree215.supported := by
  norm_num [certifiedThreeSubtree215, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree216 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285652196092) (70933350020))) (.leaf 1024 .earlyPair (.separate (285760680998) (70949612886)))
theorem certifiedThreeSubtree216_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree216 ⟨212600881152, 214748364800, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree216_supported : certifiedThreeSubtree216.supported := by
  norm_num [certifiedThreeSubtree216, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree217 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285609005710) (70948257051))) (.leaf 1024 .earlyPair (.separate (285719931431) (70969767996)))
theorem certifiedThreeSubtree217_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree217 ⟨210453397504, 212600881152, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree217_supported : certifiedThreeSubtree217.supported := by
  norm_num [certifiedThreeSubtree217, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree218 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285786861053) (70999138317))
theorem certifiedThreeSubtree218_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree218 ⟨210453397504, 211527139328, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree218_supported : certifiedThreeSubtree218.supported := by
  norm_num [certifiedThreeSubtree218, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree219 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285700589126) (70965138246))
theorem certifiedThreeSubtree219_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree219 ⟨211527139328, 212600881152, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree219_supported : certifiedThreeSubtree219.supported := by
  norm_num [certifiedThreeSubtree219, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree220 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285829219900) (70985125404))
theorem certifiedThreeSubtree220_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree220 ⟨212600881152, 213674622976, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree220_supported : certifiedThreeSubtree220.supported := by
  norm_num [certifiedThreeSubtree220, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree221 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285740461941) (70948801177))
theorem certifiedThreeSubtree221_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree221 ⟨213674622976, 214748364800, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree221_supported : certifiedThreeSubtree221.supported := by
  norm_num [certifiedThreeSubtree221, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree222 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285809076623) (70984100333))
theorem certifiedThreeSubtree222_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree222 ⟨212600881152, 213674622976, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree222_supported : certifiedThreeSubtree222.supported := by
  norm_num [certifiedThreeSubtree222, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree223 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285784199484) (70954850724))
theorem certifiedThreeSubtree223_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree223 ⟨213674622976, 214748364800, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree223_supported : certifiedThreeSubtree223.supported := by
  norm_num [certifiedThreeSubtree223, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree224 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285871831805) (70979956980))
theorem certifiedThreeSubtree224_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree224 ⟨213674622976, 214748364800, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree224_supported : certifiedThreeSubtree224.supported := by
  norm_num [certifiedThreeSubtree224, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree225 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285510325794) (70978415071))) (.leaf 1024 .earlyPair (.separate (285626221108) (70995584103)))
theorem certifiedThreeSubtree225_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree225 ⟨206158430208, 208305913856, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree225_supported : certifiedThreeSubtree225.supported := by
  norm_num [certifiedThreeSubtree225, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree226 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285493630565) (70978393118))
theorem certifiedThreeSubtree226_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree226 ⟨206158430208, 207232172032, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree226_supported : certifiedThreeSubtree226.supported := by
  norm_num [certifiedThreeSubtree226, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree227 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285608682526) (70996087828))
theorem certifiedThreeSubtree227_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree227 ⟨207232172032, 208305913856, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree227_supported : certifiedThreeSubtree227.supported := by
  norm_num [certifiedThreeSubtree227, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree228 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285740434042) (71018124044))
theorem certifiedThreeSubtree228_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree228 ⟨208305913856, 209379655680, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree228_supported : certifiedThreeSubtree228.supported := by
  norm_num [certifiedThreeSubtree228, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree229 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285656676076) (70982606937))
theorem certifiedThreeSubtree229_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree229 ⟨209379655680, 210453397504, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree229_supported : certifiedThreeSubtree229.supported := by
  norm_num [certifiedThreeSubtree229, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree230 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285785696562) (71022397164))
theorem certifiedThreeSubtree230_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree230 ⟨208305913856, 209379655680, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree230_supported : certifiedThreeSubtree230.supported := by
  norm_num [certifiedThreeSubtree230, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree231 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285678292199) (70995702638))
theorem certifiedThreeSubtree231_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree231 ⟨208305913856, 209379655680, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree231_supported : certifiedThreeSubtree231.supported := by
  norm_num [certifiedThreeSubtree231, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
