import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree475 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215264958249) (33891563647))
theorem certifiedThreeSubtree475_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree475 ⟨224412041216, 225485783040, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree475_supported : certifiedThreeSubtree475.supported := by
  norm_num [certifiedThreeSubtree475, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree476 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215211635362) (33911506673))
theorem certifiedThreeSubtree476_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree476 ⟨225485783040, 226559524864, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree476_supported : certifiedThreeSubtree476.supported := by
  norm_num [certifiedThreeSubtree476, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree477 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215298270419) (33884531490))
theorem certifiedThreeSubtree477_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree477 ⟨226559524864, 227633266688, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree477_supported : certifiedThreeSubtree477.supported := by
  norm_num [certifiedThreeSubtree477, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree478 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215352129540) (33864716386))
theorem certifiedThreeSubtree478_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree478 ⟨225485783040, 226559524864, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree478_supported : certifiedThreeSubtree478.supported := by
  norm_num [certifiedThreeSubtree478, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree479 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215582102135) (33847454436))
theorem certifiedThreeSubtree479_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree479 ⟨226559524864, 227633266688, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree479_supported : certifiedThreeSubtree479.supported := by
  norm_num [certifiedThreeSubtree479, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree480 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215317760692) (33871601318))
theorem certifiedThreeSubtree480_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree480 ⟨223338299392, 224412041216, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree480_supported : certifiedThreeSubtree480.supported := by
  norm_num [certifiedThreeSubtree480, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree481 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215405469825) (33844882172))
theorem certifiedThreeSubtree481_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree481 ⟨224412041216, 225485783040, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree481_supported : certifiedThreeSubtree481.supported := by
  norm_num [certifiedThreeSubtree481, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree482 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215458289256) (33825028748))
theorem certifiedThreeSubtree482_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree482 ⟨223338299392, 224412041216, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree482_supported : certifiedThreeSubtree482.supported := by
  norm_num [certifiedThreeSubtree482, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree483 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215689251048) (33808032134))
theorem certifiedThreeSubtree483_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree483 ⟨224412041216, 225485783040, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree483_supported : certifiedThreeSubtree483.supported := by
  norm_num [certifiedThreeSubtree483, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree484 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215635936206) (33827752762))) (.leaf 1024 .earlyPair (.coupled (215721497447) (33800364094)))
theorem certifiedThreeSubtree484_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree484 ⟨225485783040, 227633266688, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree484_supported : certifiedThreeSubtree484.supported := by
  norm_num [certifiedThreeSubtree484, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree485 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215775345634) (33780769642))) (.leaf 1024 .earlyPair (.coupled (215860384180) (33753201218)))
theorem certifiedThreeSubtree485_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree485 ⟨225485783040, 227633266688, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree485_supported : certifiedThreeSubtree485.supported := by
  norm_num [certifiedThreeSubtree485, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree486 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215527750817) (33867137250))) (.leaf 1024 .earlyPair (.coupled (215612249946) (33839496897)))
theorem certifiedThreeSubtree486_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree486 ⟨227633266688, 229780750336, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree486_supported : certifiedThreeSubtree486.supported := by
  norm_num [certifiedThreeSubtree486, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree487 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215667131562) (33819939810))) (.leaf 1024 .earlyPair (.coupled (215751110762) (33792121304)))
theorem certifiedThreeSubtree487_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree487 ⟨227633266688, 229780750336, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree487_supported : certifiedThreeSubtree487.supported := by
  norm_num [certifiedThreeSubtree487, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree488 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215695701774) (33811553610))) (.leaf 1024 .earlyPair (.coupled (215778116515) (33783311633)))
theorem certifiedThreeSubtree488_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree488 ⟨229780750336, 231928233984, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree488_supported : certifiedThreeSubtree488.supported := by
  norm_num [certifiedThreeSubtree488, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree489 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215834050064) (33764003085))) (.leaf 512 .earlyPair (.coupled (216351085803) (33786017010)))
theorem certifiedThreeSubtree489_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree489 ⟨229780750336, 231928233984, 122406567936, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree489_supported : certifiedThreeSubtree489.supported := by
  norm_num [certifiedThreeSubtree489, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree490 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215806005525) (33772670527))) (.leaf 1024 .earlyPair (.coupled (215889470824) (33744676303)))
theorem certifiedThreeSubtree490_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree490 ⟨227633266688, 229780750336, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree490_supported : certifiedThreeSubtree490.supported := by
  norm_num [certifiedThreeSubtree490, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree491 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215944376972) (33725331164))) (.leaf 512 .earlyPair (.coupled (216461832813) (33747517491)))
theorem certifiedThreeSubtree491_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree491 ⟨227633266688, 229780750336, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree491_supported : certifiedThreeSubtree491.supported := by
  norm_num [certifiedThreeSubtree491, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
