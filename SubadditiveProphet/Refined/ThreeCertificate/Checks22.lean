import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree422 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286178425095) (70930222996))
theorem certifiedThreeSubtree422_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree422 ⟨224412041216, 225485783040, 119185342464, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree422_supported : certifiedThreeSubtree422.supported := by
  norm_num [certifiedThreeSubtree422, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree423 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286146018352) (70913597584))
theorem certifiedThreeSubtree423_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree423 ⟨225485783040, 226559524864, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree423_supported : certifiedThreeSubtree423.supported := by
  norm_num [certifiedThreeSubtree423, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree424 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286238278423) (70924499634))
theorem certifiedThreeSubtree424_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree424 ⟨226559524864, 227633266688, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree424_supported : certifiedThreeSubtree424.supported := by
  norm_num [certifiedThreeSubtree424, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree425 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286186336138) (70918653060))
theorem certifiedThreeSubtree425_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree425 ⟨225485783040, 226559524864, 118111600640, 119185342464⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree425_supported : certifiedThreeSubtree425.supported := by
  norm_num [certifiedThreeSubtree425, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree426 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286271362772) (70942669364))
theorem certifiedThreeSubtree426_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree426 ⟨225485783040, 226559524864, 119185342464, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree426_supported : certifiedThreeSubtree426.supported := by
  norm_num [certifiedThreeSubtree426, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree427 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215200389271) (33924794473))) (.leaf 1024 .earlyPair (.coupled (215270788516) (33901405974)))
theorem certifiedThreeSubtree427_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree427 ⟨226559524864, 227633266688, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree427_supported : certifiedThreeSubtree427.supported := by
  norm_num [certifiedThreeSubtree427, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree428 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286185986857) (70895478219))) (.leaf 1024 .earlyPair (.separate (286276716536) (70905964105)))
theorem certifiedThreeSubtree428_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree428 ⟨227633266688, 229780750336, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree428_supported : certifiedThreeSubtree428.supported := by
  norm_num [certifiedThreeSubtree428, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree429 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286159496266) (70888730323))
theorem certifiedThreeSubtree429_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree429 ⟨227633266688, 228707008512, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree429_supported : certifiedThreeSubtree429.supported := by
  norm_num [certifiedThreeSubtree429, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree430 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286249539016) (70901985148))
theorem certifiedThreeSubtree430_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree430 ⟨228707008512, 229780750336, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree430_supported : certifiedThreeSubtree430.supported := by
  norm_num [certifiedThreeSubtree430, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree431 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286365992325) (70916173551))) (.leaf 1024 .earlyPair (.coupled (215221770917) (68642865743)))
theorem certifiedThreeSubtree431_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree431 ⟨229780750336, 231928233984, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree431_supported : certifiedThreeSubtree431.supported := by
  norm_num [certifiedThreeSubtree431, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree432 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286338138234) (70912622494))
theorem certifiedThreeSubtree432_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree432 ⟨229780750336, 230854492160, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree432_supported : certifiedThreeSubtree432.supported := by
  norm_num [certifiedThreeSubtree432, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree433 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286425308128) (70925783629))
theorem certifiedThreeSubtree433_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree433 ⟨230854492160, 231928233984, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree433_supported : certifiedThreeSubtree433.supported := by
  norm_num [certifiedThreeSubtree433, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree434 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215146049277) (33944685955))) (.leaf 1024 .earlyPair (.coupled (215216438817) (33921243041)))
theorem certifiedThreeSubtree434_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree434 ⟨227633266688, 228707008512, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree434_supported : certifiedThreeSubtree434.supported := by
  norm_num [certifiedThreeSubtree434, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree435 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215189003168) (33924104930))
theorem certifiedThreeSubtree435_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree435 ⟨228707008512, 229780750336, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree435_supported : certifiedThreeSubtree435.supported := by
  norm_num [certifiedThreeSubtree435, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree436 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215243894314) (33904327642))
theorem certifiedThreeSubtree436_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree436 ⟨227633266688, 228707008512, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree436_supported : certifiedThreeSubtree436.supported := by
  norm_num [certifiedThreeSubtree436, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree437 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215328929026) (33876913951))
theorem certifiedThreeSubtree437_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree437 ⟨228707008512, 229780750336, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree437_supported : certifiedThreeSubtree437.supported := by
  norm_num [certifiedThreeSubtree437, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
