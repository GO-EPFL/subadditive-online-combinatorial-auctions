import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree352 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215127411901) (33881252797))
theorem certifiedThreeSubtree352_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree352 ⟨222264557568, 223338299392, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree352_supported : certifiedThreeSubtree352.supported := by
  norm_num [certifiedThreeSubtree352, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree353 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215341996229) (33868186532))
theorem certifiedThreeSubtree353_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree353 ⟨222264557568, 223338299392, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree353_supported : certifiedThreeSubtree353.supported := by
  norm_num [certifiedThreeSubtree353, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree354 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215179171981) (33861149188))
theorem certifiedThreeSubtree354_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree354 ⟨221190815744, 222264557568, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree354_supported : certifiedThreeSubtree354.supported := by
  norm_num [certifiedThreeSubtree354, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree355 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215393725152) (33848143798))
theorem certifiedThreeSubtree355_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree355 ⟨221190815744, 222264557568, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree355_supported : certifiedThreeSubtree355.supported := by
  norm_num [certifiedThreeSubtree355, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree356 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215370040662) (33851619597))
theorem certifiedThreeSubtree356_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree356 ⟨222264557568, 223338299392, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree356_supported : certifiedThreeSubtree356.supported := by
  norm_num [certifiedThreeSubtree356, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree357 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285878831284) (70976934970))
theorem certifiedThreeSubtree357_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree357 ⟨214748364800, 215285235712, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree357_supported : certifiedThreeSubtree357.supported := by
  norm_num [certifiedThreeSubtree357, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree358 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285930921100) (70985357047))
theorem certifiedThreeSubtree358_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree358 ⟨215285235712, 215822106624, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree358_supported : certifiedThreeSubtree358.supported := by
  norm_num [certifiedThreeSubtree358, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree359 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214821090178) (33932332761))) (.leaf 1024 .earlyPair (.coupled (214941408993) (33935873172)))
theorem certifiedThreeSubtree359_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree359 ⟨214748364800, 215822106624, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree359_supported : certifiedThreeSubtree359.supported := by
  norm_num [certifiedThreeSubtree359, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree360 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214844936838) (33930573948))) (.leaf 1024 .earlyPair (.coupled (214964935533) (33933995164)))
theorem certifiedThreeSubtree360_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree360 ⟨215822106624, 216895848448, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree360_supported : certifiedThreeSubtree360.supported := by
  norm_num [certifiedThreeSubtree360, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree361 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214930685371) (33919135214))
theorem certifiedThreeSubtree361_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree361 ⟨215822106624, 216895848448, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree361_supported : certifiedThreeSubtree361.supported := by
  norm_num [certifiedThreeSubtree361, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree362 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214907275335) (33921053425))
theorem certifiedThreeSubtree362_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree362 ⟨214748364800, 215822106624, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree362_supported : certifiedThreeSubtree362.supported := by
  norm_num [certifiedThreeSubtree362, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree363 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214979184220) (33898518076))
theorem certifiedThreeSubtree363_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree363 ⟨214748364800, 215822106624, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree363_supported : certifiedThreeSubtree363.supported := by
  norm_num [certifiedThreeSubtree363, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree364 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215002440556) (33896518944))
theorem certifiedThreeSubtree364_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree364 ⟨215822106624, 216895848448, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree364_supported : certifiedThreeSubtree364.supported := by
  norm_num [certifiedThreeSubtree364, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree365 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215074055136) (33873878985))
theorem certifiedThreeSubtree365_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree365 ⟨215822106624, 216895848448, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree365_supported : certifiedThreeSubtree365.supported := by
  norm_num [certifiedThreeSubtree365, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree366 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214953394294) (33917058609))
theorem certifiedThreeSubtree366_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree366 ⟨216895848448, 217969590272, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree366_supported : certifiedThreeSubtree366.supported := by
  norm_num [certifiedThreeSubtree366, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree367 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215024997175) (33894362138))
theorem certifiedThreeSubtree367_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree367 ⟨216895848448, 217969590272, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree367_supported : certifiedThreeSubtree367.supported := by
  norm_num [certifiedThreeSubtree367, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree368 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215046857705) (33892048836))
theorem certifiedThreeSubtree368_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree368 ⟨217969590272, 219043332096, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree368_supported : certifiedThreeSubtree368.supported := by
  norm_num [certifiedThreeSubtree368, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
