import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree301 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285691340865) (70919051887))) (.leaf 1024 .earlyPair (.separate (285797413358) (70933069473)))
theorem certifiedThreeSubtree301_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree301 ⟨214748364800, 216895848448, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree301_supported : certifiedThreeSubtree301.supported := by
  norm_num [certifiedThreeSubtree301, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree302 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285867550520) (70969934320))
theorem certifiedThreeSubtree302_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree302 ⟨214748364800, 215822106624, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree302_supported : certifiedThreeSubtree302.supported := by
  norm_num [certifiedThreeSubtree302, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree303 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285776333767) (70931521359))
theorem certifiedThreeSubtree303_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree303 ⟨215822106624, 216895848448, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree303_supported : certifiedThreeSubtree303.supported := by
  norm_num [certifiedThreeSubtree303, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree304 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285901891779) (70948176448))
theorem certifiedThreeSubtree304_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree304 ⟨216895848448, 217969590272, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree304_supported : certifiedThreeSubtree304.supported := by
  norm_num [certifiedThreeSubtree304, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree305 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285808242878) (70911221206))
theorem certifiedThreeSubtree305_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree305 ⟨217969590272, 219043332096, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree305_supported : certifiedThreeSubtree305.supported := by
  norm_num [certifiedThreeSubtree305, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree306 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285880039550) (70946722206))
theorem certifiedThreeSubtree306_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree306 ⟨216895848448, 217969590272, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree306_supported : certifiedThreeSubtree306.supported := by
  norm_num [certifiedThreeSubtree306, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree307 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286047415085) (70970767867))
theorem certifiedThreeSubtree307_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree307 ⟨217969590272, 219043332096, 122406567936, 123480309760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree307_supported : certifiedThreeSubtree307.supported := by
  norm_num [certifiedThreeSubtree307, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree308 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285937783059) (70943286554))
theorem certifiedThreeSubtree308_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree308 ⟨217969590272, 219043332096, 123480309760, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree308_supported : certifiedThreeSubtree308.supported := by
  norm_num [certifiedThreeSubtree308, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree309 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285846544780) (70965033490))
theorem certifiedThreeSubtree309_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree309 ⟨214748364800, 215822106624, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree309_supported : certifiedThreeSubtree309.supported := by
  norm_num [certifiedThreeSubtree309, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree310 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285819540482) (70938159251))
theorem certifiedThreeSubtree310_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree310 ⟨215822106624, 216895848448, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree310_supported : certifiedThreeSubtree310.supported := by
  norm_num [certifiedThreeSubtree310, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree311 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285906780740) (70963760475))
theorem certifiedThreeSubtree311_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree311 ⟨215822106624, 216895848448, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree311_supported : certifiedThreeSubtree311.supported := by
  norm_num [certifiedThreeSubtree311, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree312 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285889801943) (70971711593))
theorem certifiedThreeSubtree312_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree312 ⟨214748364800, 215822106624, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree312_supported : certifiedThreeSubtree312.supported := by
  norm_num [certifiedThreeSubtree312, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree313 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214690692382) (68761447621))
theorem certifiedThreeSubtree313_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree313 ⟨214748364800, 215822106624, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree313_supported : certifiedThreeSubtree313.supported := by
  norm_num [certifiedThreeSubtree313, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree314 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214714570305) (68751189163))
theorem certifiedThreeSubtree314_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree314 ⟨215822106624, 216895848448, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree314_supported : certifiedThreeSubtree314.supported := by
  norm_num [certifiedThreeSubtree314, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree315 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285895769079) (70969097455))
theorem certifiedThreeSubtree315_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree315 ⟨215822106624, 216358977536, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree315_supported : certifiedThreeSubtree315.supported := by
  norm_num [certifiedThreeSubtree315, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree316 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214892938400) (33956571385))
theorem certifiedThreeSubtree316_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree316 ⟨216358977536, 216895848448, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree316_supported : certifiedThreeSubtree316.supported := by
  norm_num [certifiedThreeSubtree316, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree317 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285922772908) (70952453193))
theorem certifiedThreeSubtree317_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree317 ⟨216895848448, 217969590272, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree317_supported : certifiedThreeSubtree317.supported := by
  norm_num [certifiedThreeSubtree317, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree318 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286009624736) (70977298582))
theorem certifiedThreeSubtree318_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree318 ⟨216895848448, 217969590272, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree318_supported : certifiedThreeSubtree318.supported := by
  norm_num [certifiedThreeSubtree318, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
