import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1251 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214864797555) (33845081632))
theorem certifiedThreeSubtree1251_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1251 ⟨201863462912, 202937204736, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1251_supported : certifiedThreeSubtree1251.supported := by
  norm_num [certifiedThreeSubtree1251, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1252 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214938049585) (33823456901))
theorem certifiedThreeSubtree1252_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1252 ⟨201863462912, 202937204736, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1252_supported : certifiedThreeSubtree1252.supported := by
  norm_num [certifiedThreeSubtree1252, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1253 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214969332389) (33823088156))
theorem certifiedThreeSubtree1253_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1253 ⟨202937204736, 204010946560, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1253_supported : certifiedThreeSubtree1253.supported := by
  norm_num [certifiedThreeSubtree1253, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1254 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215185759348) (33811804000))
theorem certifiedThreeSubtree1254_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1254 ⟨202937204736, 204010946560, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1254_supported : certifiedThreeSubtree1254.supported := by
  norm_num [certifiedThreeSubtree1254, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1255 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214926954639) (33844350069))
theorem certifiedThreeSubtree1255_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1255 ⟨204010946560, 205084688384, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1255_supported : certifiedThreeSubtree1255.supported := by
  norm_num [certifiedThreeSubtree1255, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1256 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214999873699) (33822550239))
theorem certifiedThreeSubtree1256_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1256 ⟨204010946560, 205084688384, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1256_supported : certifiedThreeSubtree1256.supported := by
  norm_num [certifiedThreeSubtree1256, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1257 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215029677841) (33821844345))
theorem certifiedThreeSubtree1257_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1257 ⟨205084688384, 206158430208, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1257_supported : certifiedThreeSubtree1257.supported := by
  norm_num [certifiedThreeSubtree1257, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1258 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215245804043) (33810329734))
theorem certifiedThreeSubtree1258_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1258 ⟨205084688384, 206158430208, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1258_supported : certifiedThreeSubtree1258.supported := by
  norm_num [certifiedThreeSubtree1258, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1259 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215216149473) (33811150349))) (.leaf 1024 .earlyPair (.coupled (215288741208) (33789273368)))
theorem certifiedThreeSubtree1259_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1259 ⟨204010946560, 205084688384, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1259_supported : certifiedThreeSubtree1259.supported := by
  norm_num [certifiedThreeSubtree1259, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1260 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215277270254) (33795382535))
theorem certifiedThreeSubtree1260_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1260 ⟨205084688384, 206158430208, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1260_supported : certifiedThreeSubtree1260.supported := by
  norm_num [certifiedThreeSubtree1260, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1261 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215154629473) (33812289413))) (.leaf 1024 .earlyPair (.coupled (215227549200) (33790585362)))
theorem certifiedThreeSubtree1261_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1261 ⟨201863462912, 202937204736, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1261_supported : certifiedThreeSubtree1261.supported := by
  norm_num [certifiedThreeSubtree1261, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1262 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215217818358) (33797114459))
theorem certifiedThreeSubtree1262_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1262 ⟨202937204736, 204010946560, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1262_supported : certifiedThreeSubtree1262.supported := by
  norm_num [certifiedThreeSubtree1262, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1263 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215259642422) (33775941378))
theorem certifiedThreeSubtree1263_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1263 ⟨201863462912, 202937204736, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1263_supported : certifiedThreeSubtree1263.supported := by
  norm_num [certifiedThreeSubtree1263, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1264 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215362650260) (33753337384))
theorem certifiedThreeSubtree1264_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1264 ⟨202937204736, 204010946560, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1264_supported : certifiedThreeSubtree1264.supported := by
  norm_num [certifiedThreeSubtree1264, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1265 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215320240186) (33774371172))
theorem certifiedThreeSubtree1265_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1265 ⟨204010946560, 205084688384, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1265_supported : certifiedThreeSubtree1265.supported := by
  norm_num [certifiedThreeSubtree1265, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1266 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215421463892) (33751266950))
theorem certifiedThreeSubtree1266_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1266 ⟨205084688384, 206158430208, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1266_supported : certifiedThreeSubtree1266.supported := by
  norm_num [certifiedThreeSubtree1266, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1267 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215464456214) (33730371201))
theorem certifiedThreeSubtree1267_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1267 ⟨204010946560, 205084688384, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1267_supported : certifiedThreeSubtree1267.supported := by
  norm_num [certifiedThreeSubtree1267, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
