import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree492 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216259485294) (33735809564))) (.leaf 512 .earlyPair (.coupled (216488329887) (33738058115)))) (.leaf 1024 .earlyPair (.coupled (216414884151) (33706846878)))
theorem certifiedThreeSubtree492_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree492 ⟨229780750336, 231928233984, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree492_supported : certifiedThreeSubtree492.supported := by
  norm_num [certifiedThreeSubtree492, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree493 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215742044666) (33788292509))) (.leaf 1024 .earlyPair (.coupled (215828674246) (33761156348)))
theorem certifiedThreeSubtree493_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree493 ⟨223338299392, 225485783040, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree493_supported : certifiedThreeSubtree493.supported := by
  norm_num [certifiedThreeSubtree493, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree494 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215881481248) (33741524126))) (.leaf 1024 .earlyPair (.coupled (215967585317) (33714206591)))
theorem certifiedThreeSubtree494_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree494 ⟨223338299392, 225485783040, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree494_supported : certifiedThreeSubtree494.supported := by
  norm_num [certifiedThreeSubtree494, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree495 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215914244747) (33733713277))) (.leaf 1024 .earlyPair (.coupled (215998766605) (33705967561)))
theorem certifiedThreeSubtree495_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree495 ⟨225485783040, 227633266688, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree495_supported : certifiedThreeSubtree495.supported := by
  norm_num [certifiedThreeSubtree495, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree496 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216052637844) (33686585392))) (.leaf 512 .earlyPair (.coupled (216570521036) (33708945174)))
theorem certifiedThreeSubtree496_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree496 ⟨225485783040, 227633266688, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree496_supported : certifiedThreeSubtree496.supported := by
  norm_num [certifiedThreeSubtree496, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree497 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (216185111895) (33724124073))
theorem certifiedThreeSubtree497_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree497 ⟨223338299392, 225485783040, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree497_supported : certifiedThreeSubtree497.supported := by
  norm_num [certifiedThreeSubtree497, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree498 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216446006506) (33667331885))) (.leaf 512 .earlyPair (.coupled (216677135164) (33670299350)))
theorem certifiedThreeSubtree498_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree498 ⟨223338299392, 225485783040, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree498_supported : certifiedThreeSubtree498.supported := by
  norm_num [certifiedThreeSubtree498, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree499 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216497453625) (33677934535))) (.leaf 1024 .earlyPair (.coupled (216634395878) (33630355069)))
theorem certifiedThreeSubtree499_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree499 ⟨225485783040, 227633266688, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree499_supported : certifiedThreeSubtree499.supported := by
  norm_num [certifiedThreeSubtree499, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree500 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216388740473) (33716424401))) (.leaf 1024 .earlyPair (.coupled (216525671004) (33668637013)))
theorem certifiedThreeSubtree500_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree500 ⟨227633266688, 229780750336, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree500_supported : certifiedThreeSubtree500.supported := by
  norm_num [certifiedThreeSubtree500, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree501 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216551320325) (33658791152))) (.leaf 1024 .earlyPair (.coupled (216687279537) (33610676203)))
theorem certifiedThreeSubtree501_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree501 ⟨229780750336, 231928233984, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree501_supported : certifiedThreeSubtree501.supported := by
  norm_num [certifiedThreeSubtree501, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree502 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216662117197) (33620787473))) (.leaf 1024 .earlyPair (.coupled (216798083051) (33572877384)))
theorem certifiedThreeSubtree502_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree502 ⟨227633266688, 229780750336, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree502_supported : certifiedThreeSubtree502.supported := by
  norm_num [certifiedThreeSubtree502, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree503 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217109833089) (33581525860))) (.leaf 512 .earlyPair (.coupled (217244754403) (33533219317)))
theorem certifiedThreeSubtree503_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree503 ⟨229780750336, 231928233984, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree503_supported : certifiedThreeSubtree503.supported := by
  norm_num [certifiedThreeSubtree503, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree504 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216147250058) (33774178983))) (.leaf 512 .earlyPair (.coupled (216375520540) (33776277416)))) (.leaf 1024 .earlyPair (.coupled (216302050422) (33744985378)))
theorem certifiedThreeSubtree504_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree504 ⟨231928233984, 234075717632, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree504_supported : certifiedThreeSubtree504.supported := by
  norm_num [certifiedThreeSubtree504, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree505 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216323595620) (33734586068))) (.leaf 1024 .earlyPair (.coupled (216459536386) (33686062390)))
theorem certifiedThreeSubtree505_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree505 ⟨234075717632, 236223201280, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree505_supported : certifiedThreeSubtree505.supported := by
  norm_num [certifiedThreeSubtree505, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree506 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216438474877) (33696723788))) (.leaf 1024 .earlyPair (.coupled (216574425766) (33648404279)))
theorem certifiedThreeSubtree506_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree506 ⟨231928233984, 234075717632, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree506_supported : certifiedThreeSubtree506.supported := by
  norm_num [certifiedThreeSubtree506, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree507 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216882407780) (33656468495))) (.leaf 512 .earlyPair (.coupled (217017323972) (33607758895)))
theorem certifiedThreeSubtree507_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree507 ⟨234075717632, 236223201280, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree507_supported : certifiedThreeSubtree507.supported := by
  norm_num [certifiedThreeSubtree507, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree508 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216478091923) (33674869823))) (.leaf 512 .earlyPair (.coupled (216900564741) (33644925777)))
theorem certifiedThreeSubtree508_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree508 ⟨236223201280, 238370684928, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree508_supported : certifiedThreeSubtree508.supported := by
  norm_num [certifiedThreeSubtree508, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree509 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216825914681) (33643910535))
theorem certifiedThreeSubtree509_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree509 ⟨238370684928, 240518168576, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree509_supported : certifiedThreeSubtree509.supported := by
  norm_num [certifiedThreeSubtree509, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
