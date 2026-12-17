import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1184 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214451774203) (33919452742))
theorem certifiedThreeSubtree1184_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1184 ⟨204547817472, 205084688384, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1184_supported : certifiedThreeSubtree1184.supported := by
  norm_num [certifiedThreeSubtree1184, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1185 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214430339700) (33930197519))
theorem certifiedThreeSubtree1185_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1185 ⟨205084688384, 205621559296, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1185_supported : certifiedThreeSubtree1185.supported := by
  norm_num [certifiedThreeSubtree1185, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1186 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214482420023) (33919256754))
theorem certifiedThreeSubtree1186_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1186 ⟨205621559296, 206158430208, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1186_supported : certifiedThreeSubtree1186.supported := by
  norm_num [certifiedThreeSubtree1186, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1187 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214504002189) (33908547624))
theorem certifiedThreeSubtree1187_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1187 ⟨205084688384, 205621559296, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1187_supported : certifiedThreeSubtree1187.supported := by
  norm_num [certifiedThreeSubtree1187, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1188 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214770887111) (33923673737))
theorem certifiedThreeSubtree1188_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1188 ⟨205621559296, 206158430208, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1188_supported : certifiedThreeSubtree1188.supported := by
  norm_num [certifiedThreeSubtree1188, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1189 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285596869091) (71068288047))
theorem certifiedThreeSubtree1189_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1189 ⟨201863462912, 202400333824, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1189_supported : certifiedThreeSubtree1189.supported := by
  norm_num [certifiedThreeSubtree1189, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1190 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285656309243) (71079265764))
theorem certifiedThreeSubtree1190_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1190 ⟨202400333824, 202937204736, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1190_supported : certifiedThreeSubtree1190.supported := by
  norm_num [certifiedThreeSubtree1190, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1191 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214334770897) (33929870643))
theorem certifiedThreeSubtree1191_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1191 ⟨201863462912, 202400333824, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1191_supported : certifiedThreeSubtree1191.supported := by
  norm_num [certifiedThreeSubtree1191, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1192 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214388237061) (33919325801))
theorem certifiedThreeSubtree1192_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1192 ⟨202400333824, 202937204736, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1192_supported : certifiedThreeSubtree1192.supported := by
  norm_num [certifiedThreeSubtree1192, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1193 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214367380140) (33930154068))
theorem certifiedThreeSubtree1193_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1193 ⟨202937204736, 203474075648, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1193_supported : certifiedThreeSubtree1193.supported := by
  norm_num [certifiedThreeSubtree1193, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1194 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214420381353) (33919476176))
theorem certifiedThreeSubtree1194_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1194 ⟨203474075648, 204010946560, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1194_supported : certifiedThreeSubtree1194.supported := by
  norm_num [certifiedThreeSubtree1194, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1195 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214441387441) (33908683987))
theorem certifiedThreeSubtree1195_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1195 ⟨202937204736, 203474075648, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1195_supported : certifiedThreeSubtree1195.supported := by
  norm_num [certifiedThreeSubtree1195, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1196 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214708946797) (33924125274))
theorem certifiedThreeSubtree1196_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1196 ⟨203474075648, 204010946560, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1196_supported : certifiedThreeSubtree1196.supported := by
  norm_num [certifiedThreeSubtree1196, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1197 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214408953138) (33908491662))
theorem certifiedThreeSubtree1197_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1197 ⟨201863462912, 202400333824, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1197_supported : certifiedThreeSubtree1197.supported := by
  norm_num [certifiedThreeSubtree1197, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1198 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214676854682) (33924092260))
theorem certifiedThreeSubtree1198_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1198 ⟨202400333824, 202937204736, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1198_supported : certifiedThreeSubtree1198.supported := by
  norm_num [certifiedThreeSubtree1198, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1199 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214626632133) (33897704381))) (.leaf 1024 .earlyPair (.coupled (214750683884) (33902576339)))
theorem certifiedThreeSubtree1199_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1199 ⟨201863462912, 202937204736, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1199_supported : certifiedThreeSubtree1199.supported := by
  norm_num [certifiedThreeSubtree1199, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1200 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214658905249) (33897776311))) (.leaf 1024 .earlyPair (.coupled (214782603925) (33902519466)))
theorem certifiedThreeSubtree1200_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1200 ⟨202937204736, 204010946560, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1200_supported : certifiedThreeSubtree1200.supported := by
  norm_num [certifiedThreeSubtree1200, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
