import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree438 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215273507735) (33896564763))
theorem certifiedThreeSubtree438_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree438 ⟨229780750336, 230854492160, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree438_supported : certifiedThreeSubtree438.supported := by
  norm_num [certifiedThreeSubtree438, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree439 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215500947037) (33878555506))
theorem certifiedThreeSubtree439_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree439 ⟨230854492160, 231928233984, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree439_supported : certifiedThreeSubtree439.supported := by
  norm_num [certifiedThreeSubtree439, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree440 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215556854483) (33859035430))) (.leaf 1024 .earlyPair (.coupled (215639780456) (33830967559)))
theorem certifiedThreeSubtree440_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree440 ⟨229780750336, 231928233984, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree440_supported : certifiedThreeSubtree440.supported := by
  norm_num [certifiedThreeSubtree440, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree441 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286225296459) (70832229252))) (.leaf 1024 .earlyPair (.separate (286394865088) (70881337200)))
theorem certifiedThreeSubtree441_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree441 ⟨231928233984, 234075717632, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree441_supported : certifiedThreeSubtree441.supported := by
  norm_num [certifiedThreeSubtree441, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree442 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286397413438) (70856185905))
theorem certifiedThreeSubtree442_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree442 ⟨234075717632, 236223201280, 103079215104, 105226698752⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree442_supported : certifiedThreeSubtree442.supported := by
  norm_num [certifiedThreeSubtree442, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree443 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286368726256) (70849624680))
theorem certifiedThreeSubtree443_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree443 ⟨234075717632, 236223201280, 105226698752, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree443_supported : certifiedThreeSubtree443.supported := by
  norm_num [certifiedThreeSubtree443, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree444 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286366896048) (70875922867))
theorem certifiedThreeSubtree444_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree444 ⟨231928233984, 234075717632, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree444_supported : certifiedThreeSubtree444.supported := by
  norm_num [certifiedThreeSubtree444, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree445 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286372074716) (70892913542))) (.leaf 1024 .earlyPair (.separate (286457739874) (70902290126)))
theorem certifiedThreeSubtree445_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree445 ⟨231928233984, 234075717632, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree445_supported : certifiedThreeSubtree445.supported := by
  norm_num [certifiedThreeSubtree445, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree446 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286374473536) (70867622183))) (.leaf 1024 .earlyPair (.separate (286457989763) (70877435924)))
theorem certifiedThreeSubtree446_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree446 ⟨234075717632, 236223201280, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree446_supported : certifiedThreeSubtree446.supported := by
  norm_num [certifiedThreeSubtree446, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree447 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286541996703) (70914152549))) (.leaf 1024 .earlyPair (.separate (286624858791) (70926542807)))
theorem certifiedThreeSubtree447_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree447 ⟨234075717632, 236223201280, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree447_supported : certifiedThreeSubtree447.supported := by
  norm_num [certifiedThreeSubtree447, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree448 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286563885179) (70874176771))
theorem certifiedThreeSubtree448_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree448 ⟨236223201280, 238370684928, 103079215104, 105226698752⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree448_supported : certifiedThreeSubtree448.supported := by
  norm_num [certifiedThreeSubtree448, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree449 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286533908467) (70869712786))
theorem certifiedThreeSubtree449_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree449 ⟨236223201280, 238370684928, 105226698752, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree449_supported : certifiedThreeSubtree449.supported := by
  norm_num [certifiedThreeSubtree449, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree450 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286762460020) (70918674556))) (.leaf 512 .earlyPair (.coupled (215750168582) (68621698695)))
theorem certifiedThreeSubtree450_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree450 ⟨238370684928, 240518168576, 103079215104, 105226698752⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree450_supported : certifiedThreeSubtree450.supported := by
  norm_num [certifiedThreeSubtree450, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree451 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286693592228) (70888590940))
theorem certifiedThreeSubtree451_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree451 ⟨238370684928, 240518168576, 105226698752, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree451_supported : certifiedThreeSubtree451.supported := by
  norm_num [certifiedThreeSubtree451, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree452 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286540114493) (70885995331))) (.leaf 1024 .earlyPair (.separate (286620861022) (70895756604)))
theorem certifiedThreeSubtree452_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree452 ⟨236223201280, 238370684928, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree452_supported : certifiedThreeSubtree452.supported := by
  norm_num [certifiedThreeSubtree452, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree453 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215652061568) (33908535908))
theorem certifiedThreeSubtree453_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree453 ⟨236223201280, 238370684928, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree453_supported : certifiedThreeSubtree453.supported := by
  norm_num [certifiedThreeSubtree453, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree454 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286700242392) (70907827382))) (.leaf 512 .earlyPair (.coupled (216024965138) (33890511952)))
theorem certifiedThreeSubtree454_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree454 ⟨238370684928, 240518168576, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree454_supported : certifiedThreeSubtree454.supported := by
  norm_num [certifiedThreeSubtree454, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree455 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215951413478) (33858979373))
theorem certifiedThreeSubtree455_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree455 ⟨238370684928, 240518168576, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree455_supported : certifiedThreeSubtree455.supported := by
  norm_num [certifiedThreeSubtree455, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
