import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree369 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215118171308) (33869250065))
theorem certifiedThreeSubtree369_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree369 ⟨217969590272, 219043332096, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree369_supported : certifiedThreeSubtree369.supported := by
  norm_num [certifiedThreeSubtree369, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree370 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215096460562) (33871642425))
theorem certifiedThreeSubtree370_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree370 ⟨216895848448, 217969590272, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree370_supported : certifiedThreeSubtree370.supported := by
  norm_num [certifiedThreeSubtree370, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree371 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215167785152) (33848899692))
theorem certifiedThreeSubtree371_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree371 ⟨216895848448, 217969590272, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree371_supported : certifiedThreeSubtree371.supported := by
  norm_num [certifiedThreeSubtree371, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree372 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215189347203) (33846428707))
theorem certifiedThreeSubtree372_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree372 ⟨217969590272, 219043332096, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree372_supported : certifiedThreeSubtree372.supported := by
  norm_num [certifiedThreeSubtree372, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree373 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215404130125) (33833692266))
theorem certifiedThreeSubtree373_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree373 ⟨217969590272, 219043332096, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree373_supported : certifiedThreeSubtree373.supported := by
  norm_num [certifiedThreeSubtree373, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree374 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215050951420) (33875958588))
theorem certifiedThreeSubtree374_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree374 ⟨214748364800, 215822106624, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree374_supported : certifiedThreeSubtree374.supported := by
  norm_num [certifiedThreeSubtree374, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree375 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215122577586) (33853375166))
theorem certifiedThreeSubtree375_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree375 ⟨214748364800, 215822106624, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree375_supported : certifiedThreeSubtree375.supported := by
  norm_num [certifiedThreeSubtree375, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree376 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215145529813) (33851215552))
theorem certifiedThreeSubtree376_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree376 ⟨215822106624, 216895848448, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree376_supported : certifiedThreeSubtree376.supported := by
  norm_num [certifiedThreeSubtree376, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree377 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215360579688) (33838690454))
theorem certifiedThreeSubtree377_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree377 ⟨215822106624, 216895848448, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree377_supported : certifiedThreeSubtree377.supported := by
  norm_num [certifiedThreeSubtree377, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree378 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215194063313) (33830768118))
theorem certifiedThreeSubtree378_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree378 ⟨214748364800, 215822106624, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree378_supported : certifiedThreeSubtree378.supported := by
  norm_num [certifiedThreeSubtree378, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree379 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215409083094) (33818305413))
theorem certifiedThreeSubtree379_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree379 ⟨214748364800, 215822106624, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree379_supported : certifiedThreeSubtree379.supported := by
  norm_num [certifiedThreeSubtree379, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree380 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215389734022) (33822671954))
theorem certifiedThreeSubtree380_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree380 ⟨215822106624, 216895848448, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree380_supported : certifiedThreeSubtree380.supported := by
  norm_num [certifiedThreeSubtree380, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree381 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215382700781) (33836268492))) (.leaf 1024 .earlyPair (.coupled (215453723566) (33813459506)))
theorem certifiedThreeSubtree381_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree381 ⟨216895848448, 217969590272, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree381_supported : certifiedThreeSubtree381.supported := by
  norm_num [certifiedThreeSubtree381, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree382 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215432750578) (33817439085))
theorem certifiedThreeSubtree382_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree382 ⟨217969590272, 219043332096, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree382_supported : certifiedThreeSubtree382.supported := by
  norm_num [certifiedThreeSubtree382, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree383 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215482371087) (33797248449))
theorem certifiedThreeSubtree383_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree383 ⟨216895848448, 217969590272, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree383_supported : certifiedThreeSubtree383.supported := by
  norm_num [certifiedThreeSubtree383, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree384 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215573895539) (33771496684))
theorem certifiedThreeSubtree384_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree384 ⟨217969590272, 219043332096, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree384_supported : certifiedThreeSubtree384.supported := by
  norm_num [certifiedThreeSubtree384, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree385 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215139191093) (33866703004))
theorem certifiedThreeSubtree385_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree385 ⟨219043332096, 220117073920, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree385_supported : certifiedThreeSubtree385.supported := by
  norm_num [certifiedThreeSubtree385, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
