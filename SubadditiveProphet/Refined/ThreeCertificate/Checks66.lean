import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1201 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214749619956) (33888140116))
theorem certifiedThreeSubtree1201_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1201 ⟨202937204736, 204010946560, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1201_supported : certifiedThreeSubtree1201.supported := by
  norm_num [certifiedThreeSubtree1201, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1202 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214473069066) (33908702171))
theorem certifiedThreeSubtree1202_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1202 ⟨204010946560, 204547817472, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1202_supported : certifiedThreeSubtree1202.supported := by
  norm_num [certifiedThreeSubtree1202, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1203 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214740289545) (33923985308))
theorem certifiedThreeSubtree1203_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1203 ⟨204547817472, 205084688384, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1203_supported : certifiedThreeSubtree1203.supported := by
  norm_num [certifiedThreeSubtree1203, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1204 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214690427406) (33897675146))) (.leaf 1024 .earlyPair (.coupled (214813776187) (33902290446)))
theorem certifiedThreeSubtree1204_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1204 ⟨204010946560, 205084688384, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1204_supported : certifiedThreeSubtree1204.supported := by
  norm_num [certifiedThreeSubtree1204, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1205 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214721202958) (33897402165))) (.leaf 1024 .earlyPair (.coupled (214844204898) (33901890582)))
theorem certifiedThreeSubtree1205_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1205 ⟨205084688384, 206158430208, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1205_supported : certifiedThreeSubtree1205.supported := by
  norm_num [certifiedThreeSubtree1205, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1206 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214810961993) (33887419932))
theorem certifiedThreeSubtree1206_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1206 ⟨205084688384, 206158430208, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1206_supported : certifiedThreeSubtree1206.supported := by
  norm_num [certifiedThreeSubtree1206, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1207 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214780661983) (33887865139))
theorem certifiedThreeSubtree1207_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1207 ⟨204010946560, 205084688384, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1207_supported : certifiedThreeSubtree1207.supported := by
  norm_num [certifiedThreeSubtree1207, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1208 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214853884284) (33866121788))
theorem certifiedThreeSubtree1208_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1208 ⟨204010946560, 205084688384, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1208_supported : certifiedThreeSubtree1208.supported := by
  norm_num [certifiedThreeSubtree1208, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1209 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214884017816) (33865589195))
theorem certifiedThreeSubtree1209_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1209 ⟨205084688384, 206158430208, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1209_supported : certifiedThreeSubtree1209.supported := by
  norm_num [certifiedThreeSubtree1209, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1210 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214956922861) (33843730582))
theorem certifiedThreeSubtree1210_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1210 ⟨205084688384, 206158430208, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1210_supported : certifiedThreeSubtree1210.supported := by
  norm_num [certifiedThreeSubtree1210, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1211 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285469653268) (71091937068))
theorem certifiedThreeSubtree1211_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1211 ⟨197568495616, 198105366528, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1211_supported : certifiedThreeSubtree1211.supported := by
  norm_num [certifiedThreeSubtree1211, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1212 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285531665059) (71103319471))
theorem certifiedThreeSubtree1212_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1212 ⟨198105366528, 198642237440, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1212_supported : certifiedThreeSubtree1212.supported := by
  norm_num [certifiedThreeSubtree1212, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1213 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214196700357) (33926961028))
theorem certifiedThreeSubtree1213_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1213 ⟨197568495616, 198105366528, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1213_supported : certifiedThreeSubtree1213.supported := by
  norm_num [certifiedThreeSubtree1213, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1214 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214252057258) (33916959232))
theorem certifiedThreeSubtree1214_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1214 ⟨198105366528, 198642237440, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1214_supported : certifiedThreeSubtree1214.supported := by
  norm_num [certifiedThreeSubtree1214, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1215 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214232372085) (33927957590))
theorem certifiedThreeSubtree1215_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1215 ⟨198642237440, 199179108352, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1215_supported : certifiedThreeSubtree1215.supported := by
  norm_num [certifiedThreeSubtree1215, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1216 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214287251576) (33917818380))
theorem certifiedThreeSubtree1216_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1216 ⟨199179108352, 199715979264, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1216_supported : certifiedThreeSubtree1216.supported := by
  norm_num [certifiedThreeSubtree1216, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
