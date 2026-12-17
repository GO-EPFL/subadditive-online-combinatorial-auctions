import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree250 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285779180580) (71020849331))
theorem certifiedThreeSubtree250_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree250 ⟨209379655680, 209916526592, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree250_supported : certifiedThreeSubtree250.supported := by
  norm_num [certifiedThreeSubtree250, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree251 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285834269555) (71028510929))
theorem certifiedThreeSubtree251_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree251 ⟨209916526592, 210453397504, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree251_supported : certifiedThreeSubtree251.supported := by
  norm_num [certifiedThreeSubtree251, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree252 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285756223857) (71027108852))
theorem certifiedThreeSubtree252_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree252 ⟨208305913856, 208842784768, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree252_supported : certifiedThreeSubtree252.supported := by
  norm_num [certifiedThreeSubtree252, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree253 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285811923300) (71036671011))
theorem certifiedThreeSubtree253_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree253 ⟨208842784768, 209379655680, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree253_supported : certifiedThreeSubtree253.supported := by
  norm_num [certifiedThreeSubtree253, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree254 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214519196447) (33928974000))
theorem certifiedThreeSubtree254_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree254 ⟨208305913856, 208842784768, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree254_supported : certifiedThreeSubtree254.supported := by
  norm_num [certifiedThreeSubtree254, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree255 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214569917392) (33917646754))
theorem certifiedThreeSubtree255_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree255 ⟨208842784768, 209379655680, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree255_supported : certifiedThreeSubtree255.supported := by
  norm_num [certifiedThreeSubtree255, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree256 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214547343506) (33928227651))
theorem certifiedThreeSubtree256_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree256 ⟨209379655680, 209916526592, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree256_supported : certifiedThreeSubtree256.supported := by
  norm_num [certifiedThreeSubtree256, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree257 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214597617077) (33916773615))
theorem certifiedThreeSubtree257_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree257 ⟨209916526592, 210453397504, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree257_supported : certifiedThreeSubtree257.supported := by
  norm_num [certifiedThreeSubtree257, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree258 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214764107141) (33916667113))) (.leaf 1024 .earlyPair (.coupled (214885910372) (33920736570)))
theorem certifiedThreeSubtree258_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree258 ⟨209379655680, 210453397504, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree258_supported : certifiedThreeSubtree258.supported := by
  norm_num [certifiedThreeSubtree258, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree259 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285767596558) (70998979808))
theorem certifiedThreeSubtree259_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree259 ⟨210453397504, 211527139328, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree259_supported : certifiedThreeSubtree259.supported := by
  norm_num [certifiedThreeSubtree259, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree260 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285744865557) (70971934888))
theorem certifiedThreeSubtree260_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree260 ⟨211527139328, 212600881152, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree260_supported : certifiedThreeSubtree260.supported := by
  norm_num [certifiedThreeSubtree260, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree261 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285832898337) (70997954168))
theorem certifiedThreeSubtree261_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree261 ⟨211527139328, 212600881152, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree261_supported : certifiedThreeSubtree261.supported := by
  norm_num [certifiedThreeSubtree261, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree262 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285811925298) (71005321999))
theorem certifiedThreeSubtree262_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree262 ⟨210453397504, 211527139328, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree262_supported : certifiedThreeSubtree262.supported := by
  norm_num [certifiedThreeSubtree262, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree263 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285909314558) (71037519962))
theorem certifiedThreeSubtree263_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree263 ⟨210453397504, 210990268416, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree263_supported : certifiedThreeSubtree263.supported := by
  norm_num [certifiedThreeSubtree263, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree264 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285767771607) (70995681016))
theorem certifiedThreeSubtree264_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree264 ⟨210990268416, 211527139328, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree264_supported : certifiedThreeSubtree264.supported := by
  norm_num [certifiedThreeSubtree264, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree265 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285930477375) (71033272198))
theorem certifiedThreeSubtree265_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree265 ⟨211527139328, 212064010240, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree265_supported : certifiedThreeSubtree265.supported := by
  norm_num [certifiedThreeSubtree265, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree266 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285788299314) (70986785715))
theorem certifiedThreeSubtree266_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree266 ⟨212064010240, 212600881152, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree266_supported : certifiedThreeSubtree266.supported := by
  norm_num [certifiedThreeSubtree266, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
