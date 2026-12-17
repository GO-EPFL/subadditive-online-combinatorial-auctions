import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree404 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286020962370) (70855489920))
theorem certifiedThreeSubtree404_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree404 ⟨225485783040, 227633266688, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree404_supported : certifiedThreeSubtree404.supported := by
  norm_num [certifiedThreeSubtree404, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree405 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285996522962) (70852463637))
theorem certifiedThreeSubtree405_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree405 ⟨225485783040, 227633266688, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree405_supported : certifiedThreeSubtree405.supported := by
  norm_num [certifiedThreeSubtree405, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree406 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285928882609) (70817720989))
theorem certifiedThreeSubtree406_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree406 ⟨227633266688, 229780750336, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree406_supported : certifiedThreeSubtree406.supported := by
  norm_num [certifiedThreeSubtree406, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree407 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286047422805) (70809505338))) (.leaf 1024 .earlyPair (.separate (286218387363) (70856526188)))
theorem certifiedThreeSubtree407_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree407 ⟨229780750336, 231928233984, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree407_supported : certifiedThreeSubtree407.supported := by
  norm_num [certifiedThreeSubtree407, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree408 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286207746958) (70883820591))
theorem certifiedThreeSubtree408_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree408 ⟨227633266688, 229780750336, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree408_supported : certifiedThreeSubtree408.supported := by
  norm_num [certifiedThreeSubtree408, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree409 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286181887176) (70877440387))
theorem certifiedThreeSubtree409_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree409 ⟨227633266688, 229780750336, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree409_supported : certifiedThreeSubtree409.supported := by
  norm_num [certifiedThreeSubtree409, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree410 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286191771705) (70852461073))
theorem certifiedThreeSubtree410_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree410 ⟨229780750336, 231928233984, 107374182400, 109521666048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree410_supported : certifiedThreeSubtree410.supported := by
  norm_num [certifiedThreeSubtree410, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree411 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286196464045) (70868142003))) (.leaf 1024 .earlyPair (.separate (286284987465) (70882925284)))
theorem certifiedThreeSubtree411_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree411 ⟨229780750336, 231928233984, 109521666048, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree411_supported : certifiedThreeSubtree411.supported := by
  norm_num [certifiedThreeSubtree411, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree412 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285978387325) (70873861895))
theorem certifiedThreeSubtree412_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree412 ⟨223338299392, 225485783040, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree412_supported : certifiedThreeSubtree412.supported := by
  norm_num [certifiedThreeSubtree412, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree413 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285981353830) (70888725386))) (.leaf 1024 .earlyPair (.separate (286077302227) (70905205602)))
theorem certifiedThreeSubtree413_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree413 ⟨223338299392, 225485783040, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree413_supported : certifiedThreeSubtree413.supported := by
  norm_num [certifiedThreeSubtree413, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree414 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286000107327) (70866552116))) (.leaf 1024 .earlyPair (.separate (286093788713) (70879752397)))
theorem certifiedThreeSubtree414_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree414 ⟨225485783040, 227633266688, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree414_supported : certifiedThreeSubtree414.supported := by
  norm_num [certifiedThreeSubtree414, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree415 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286171748564) (70916547537))
theorem certifiedThreeSubtree415_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree415 ⟨225485783040, 226559524864, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree415_supported : certifiedThreeSubtree415.supported := by
  norm_num [certifiedThreeSubtree415, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree416 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286067995636) (70876418696))
theorem certifiedThreeSubtree416_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree416 ⟨226559524864, 227633266688, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree416_supported : certifiedThreeSubtree416.supported := by
  norm_num [certifiedThreeSubtree416, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree417 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285957054781) (70886004559))
theorem certifiedThreeSubtree417_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree417 ⟨223338299392, 224412041216, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree417_supported : certifiedThreeSubtree417.supported := by
  norm_num [certifiedThreeSubtree417, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree418 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286052282127) (70898758831))
theorem certifiedThreeSubtree418_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree418 ⟨224412041216, 225485783040, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree418_supported : certifiedThreeSubtree418.supported := by
  norm_num [certifiedThreeSubtree418, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree419 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214934938176) (68718825292))
theorem certifiedThreeSubtree419_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree419 ⟨223338299392, 224412041216, 118111600640, 119185342464⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree419_supported : certifiedThreeSubtree419.supported := by
  norm_num [certifiedThreeSubtree419, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree420 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286084007341) (70915316433))
theorem certifiedThreeSubtree420_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree420 ⟨223338299392, 224412041216, 119185342464, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree420_supported : certifiedThreeSubtree420.supported := by
  norm_num [certifiedThreeSubtree420, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree421 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286093042025) (70905094532))
theorem certifiedThreeSubtree421_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree421 ⟨224412041216, 225485783040, 118111600640, 119185342464⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree421_supported : certifiedThreeSubtree421.supported := by
  norm_num [certifiedThreeSubtree421, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
