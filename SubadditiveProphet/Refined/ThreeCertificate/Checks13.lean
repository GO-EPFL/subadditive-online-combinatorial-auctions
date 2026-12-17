import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree267 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285822052585) (71003129024))
theorem certifiedThreeSubtree267_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree267 ⟨211527139328, 212064010240, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree267_supported : certifiedThreeSubtree267.supported := by
  norm_num [certifiedThreeSubtree267, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree268 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285875931407) (71012088946))
theorem certifiedThreeSubtree268_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree268 ⟨212064010240, 212600881152, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree268_supported : certifiedThreeSubtree268.supported := by
  norm_num [certifiedThreeSubtree268, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree269 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285852865552) (70990581917))
theorem certifiedThreeSubtree269_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree269 ⟨212600881152, 213674622976, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree269_supported : certifiedThreeSubtree269.supported := by
  norm_num [certifiedThreeSubtree269, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree270 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285950632749) (71023148162))
theorem certifiedThreeSubtree270_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree270 ⟨212600881152, 213137752064, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree270_supported : certifiedThreeSubtree270.supported := by
  norm_num [certifiedThreeSubtree270, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree271 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285807822923) (70977334672))
theorem certifiedThreeSubtree271_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree271 ⟨213137752064, 213674622976, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree271_supported : certifiedThreeSubtree271.supported := by
  norm_num [certifiedThreeSubtree271, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree272 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285969785601) (71012343780))) (.leaf 1024 .earlyPair (.coupled (214772410809) (68783947202)))
theorem certifiedThreeSubtree272_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree272 ⟨213674622976, 214748364800, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree272_supported : certifiedThreeSubtree272.supported := by
  norm_num [certifiedThreeSubtree272, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree273 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285860902457) (70986416645))
theorem certifiedThreeSubtree273_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree273 ⟨213674622976, 214211493888, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree273_supported : certifiedThreeSubtree273.supported := by
  norm_num [certifiedThreeSubtree273, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree274 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285913585183) (70995802940))
theorem certifiedThreeSubtree274_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree274 ⟨214211493888, 214748364800, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree274_supported : certifiedThreeSubtree274.supported := by
  norm_num [certifiedThreeSubtree274, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree275 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285841977834) (70996074935))
theorem certifiedThreeSubtree275_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree275 ⟨212600881152, 213137752064, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree275_supported : certifiedThreeSubtree275.supported := by
  norm_num [certifiedThreeSubtree275, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree276 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285895256885) (71003291281))
theorem certifiedThreeSubtree276_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree276 ⟨213137752064, 213674622976, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree276_supported : certifiedThreeSubtree276.supported := by
  norm_num [certifiedThreeSubtree276, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree277 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285929410224) (71022101542))
theorem certifiedThreeSubtree277_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree277 ⟨212600881152, 213137752064, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree277_supported : certifiedThreeSubtree277.supported := by
  norm_num [certifiedThreeSubtree277, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree278 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214892233152) (33939147764))
theorem certifiedThreeSubtree278_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree278 ⟨213137752064, 213674622976, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree278_supported : certifiedThreeSubtree278.supported := by
  norm_num [certifiedThreeSubtree278, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree279 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285948138553) (71011567605))
theorem certifiedThreeSubtree279_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree279 ⟨213674622976, 214211493888, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree279_supported : certifiedThreeSubtree279.supported := by
  norm_num [certifiedThreeSubtree279, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree280 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214917176151) (33937591083))
theorem certifiedThreeSubtree280_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree280 ⟨214211493888, 214748364800, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree280_supported : certifiedThreeSubtree280.supported := by
  norm_num [certifiedThreeSubtree280, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree281 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214868854377) (33911571004))) (.leaf 1024 .earlyPair (.coupled (214989342528) (33915153957)))
theorem certifiedThreeSubtree281_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree281 ⟨213674622976, 214748364800, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree281_supported : certifiedThreeSubtree281.supported := by
  norm_num [certifiedThreeSubtree281, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree282 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285801121803) (71011915836))
theorem certifiedThreeSubtree282_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree282 ⟨210453397504, 210990268416, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree282_supported : certifiedThreeSubtree282.supported := by
  norm_num [certifiedThreeSubtree282, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree283 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285855603933) (71021810745))
theorem certifiedThreeSubtree283_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree283 ⟨210990268416, 211527139328, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree283_supported : certifiedThreeSubtree283.supported := by
  norm_num [certifiedThreeSubtree283, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
