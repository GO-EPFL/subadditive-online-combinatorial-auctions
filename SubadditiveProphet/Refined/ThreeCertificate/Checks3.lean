import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree64 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211992138244) (33413199936))) (.leaf 512 .bestConstant (.coupled (212358013425) (33413695837)))) (.split (.leaf 512 .bestConstant (.coupled (212342096359) (33357317681))) (.leaf 512 .bestConstant (.coupled (212703369507) (33355976754))))
theorem certifiedThreeSubtree64_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree64 ⟨124554051584, 128849018880, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree64_supported : certifiedThreeSubtree64.supported := by
  norm_num [certifiedThreeSubtree64, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree65 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211735676751) (33501500425))) (.leaf 1024 .bestConstant (.coupled (212094312758) (33500506437)))
theorem certifiedThreeSubtree65_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree65 ⟨128849018880, 133143986176, 223338299392, 227633266688⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree65_supported : certifiedThreeSubtree65.supported := by
  norm_num [certifiedThreeSubtree65, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree66 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (212370657631) (33469865531))) (.leaf 512 .bestConstant (.coupled (212724601076) (33466772379)))
theorem certifiedThreeSubtree66_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree66 ⟨128849018880, 133143986176, 227633266688, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree66_supported : certifiedThreeSubtree66.supported := by
  norm_num [certifiedThreeSubtree66, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree67 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212444810263) (33496835793))) (.leaf 1024 .bestConstant (.coupled (212787391854) (33490573633)))
theorem certifiedThreeSubtree67_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree67 ⟨133143986176, 137438953472, 223338299392, 227633266688⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree67_supported : certifiedThreeSubtree67.supported := by
  norm_num [certifiedThreeSubtree67, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree68 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (213070560459) (33461071299))) (.leaf 512 .bestConstant (.coupled (213408752241) (33452844954)))
theorem certifiedThreeSubtree68_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree68 ⟨133143986176, 137438953472, 227633266688, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree68_supported : certifiedThreeSubtree68.supported := by
  norm_num [certifiedThreeSubtree68, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree69 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (212715599231) (33411475037))) (.leaf 512 .bestConstant (.coupled (213065124103) (33406624387)))) (.split (.leaf 512 .bestConstant (.coupled (213056503356) (33351983654))) (.leaf 512 .bestConstant (.coupled (213401720532) (33345422702))))
theorem certifiedThreeSubtree69_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree69 ⟨128849018880, 133143986176, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree69_supported : certifiedThreeSubtree69.supported := by
  norm_num [certifiedThreeSubtree69, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree70 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (213406807650) (33399227310))) (.leaf 512 .bestConstant (.coupled (213740860899) (33389364052)))) (.split (.leaf 512 .bestConstant (.coupled (213739234983) (33336374991))) (.leaf 512 .bestConstant (.coupled (214069252446) (33324918528))))
theorem certifiedThreeSubtree70_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree70 ⟨133143986176, 137438953472, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree70_supported : certifiedThreeSubtree70.supported := by
  norm_num [certifiedThreeSubtree70, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree71 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.separate (279224670947) (70564710612))) (.leaf 512 .bestConstant (.separate (279777931923) (70632877510)))) (.split (.leaf 256 .bestConstant (.coupled (209593972645) (33188020263))) (.leaf 256 .bestConstant (.coupled (210283530521) (33272350435))))
theorem certifiedThreeSubtree71_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree71 ⟨103079215104, 107374182400, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree71_supported : certifiedThreeSubtree71.supported := by
  norm_num [certifiedThreeSubtree71, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree72 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (209516650904) (33221064546))) (.leaf 512 .bestConstant (.coupled (209946351370) (33242038480)))) (.split (.leaf 256 .bestConstant (.coupled (210471879223) (33234297645))) (.leaf 256 .bestConstant (.coupled (211142242912) (33311620287))))
theorem certifiedThreeSubtree72_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree72 ⟨107374182400, 111669149696, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree72_supported : certifiedThreeSubtree72.supported := by
  norm_num [certifiedThreeSubtree72, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree73 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (209982534197) (33148976841))) (.leaf 256 .bestConstant (.coupled (210666061254) (33230546530)))) (.leaf 512 .bestConstant (.coupled (210603026041) (33198672488)))) (.split (.split (.leaf 256 .bestConstant (.coupled (210848684880) (33190496026))) (.leaf 256 .bestConstant (.coupled (211513423000) (33265232282)))) (.leaf 512 .bestConstant (.coupled (211441108800) (33230218804))))
theorem certifiedThreeSubtree73_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree73 ⟨103079215104, 111669149696, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree73_supported : certifiedThreeSubtree73.supported := by
  norm_num [certifiedThreeSubtree73, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree74 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (210365965472) (33259632602))) (.leaf 512 .bestConstant (.coupled (210775794576) (33273960651)))) (.split (.leaf 256 .bestConstant (.coupled (211309067318) (33266981304))) (.leaf 256 .bestConstant (.coupled (211961466964) (33337740663))))
theorem certifiedThreeSubtree74_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree74 ⟨111669149696, 115964116992, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree74_supported : certifiedThreeSubtree74.supported := by
  norm_num [certifiedThreeSubtree74, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree75 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211176127432) (33285131656))) (.leaf 512 .bestConstant (.coupled (211567240966) (33293250136)))) (.split (.leaf 256 .bestConstant (.coupled (212107928908) (33286969965))) (.leaf 256 .bestConstant (.coupled (212743495261) (33351573963))))
theorem certifiedThreeSubtree75_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree75 ⟨115964116992, 120259084288, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree75_supported : certifiedThreeSubtree75.supported := by
  norm_num [certifiedThreeSubtree75, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree76 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211884302891) (33300857020))) (.leaf 512 .bestConstant (.coupled (212241137951) (33249203340)))) (.split (.leaf 512 .bestConstant (.coupled (212658111355) (33311963115))) (.leaf 512 .bestConstant (.coupled (213005289900) (33256440960))))
theorem certifiedThreeSubtree76_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree76 ⟨111669149696, 120259084288, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree76_supported : certifiedThreeSubtree76.supported := by
  norm_num [certifiedThreeSubtree76, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree77 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (210976266649) (33154155068))) (.leaf 256 .bestConstant (.coupled (211914756121) (33161804059)))) (.split (.leaf 512 .bestConstant (.coupled (211803562123) (33181350232))) (.leaf 256 .bestConstant (.coupled (212730760030) (33183488743))))
theorem certifiedThreeSubtree77_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree77 ⟨103079215104, 111669149696, 257698037760, 266287972352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree77_supported : certifiedThreeSubtree77.supported := by
  norm_num [certifiedThreeSubtree77, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree78 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (212173658068) (33158771314))) (.leaf 512 .bestConstant (.coupled (212970955165) (33173472720)))
theorem certifiedThreeSubtree78_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree78 ⟨103079215104, 111669149696, 266287972352, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree78_supported : certifiedThreeSubtree78.supported := by
  norm_num [certifiedThreeSubtree78, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree79 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (212593520945) (33196289254))) (.leaf 256 .bestConstant (.coupled (213510190554) (33193262716)))) (.split (.leaf 512 .bestConstant (.coupled (213348262240) (33199763019))) (.leaf 256 .bestConstant (.coupled (214255106956) (33191890905))))
theorem certifiedThreeSubtree79_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree79 ⟨111669149696, 120259084288, 257698037760, 266287972352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree79_supported : certifiedThreeSubtree79.supported := by
  norm_num [certifiedThreeSubtree79, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree80 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (213732944250) (33176752221))) (.leaf 512 .bestConstant (.coupled (214461584801) (33169335821)))
theorem certifiedThreeSubtree80_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree80 ⟨111669149696, 120259084288, 266287972352, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree80_supported : certifiedThreeSubtree80.supported := by
  norm_num [certifiedThreeSubtree80, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree81 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211949400731) (33298416404))) (.leaf 512 .bestConstant (.coupled (212322861605) (33300726661)))) (.split (.leaf 256 .bestConstant (.coupled (212870662136) (33295089665))) (.leaf 256 .bestConstant (.coupled (213490436385) (33353913564))))
theorem certifiedThreeSubtree81_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree81 ⟨120259084288, 124554051584, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree81_supported : certifiedThreeSubtree81.supported := by
  norm_num [certifiedThreeSubtree81, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree82 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.coupled (213258165244) (33350727593))) (.leaf 256 .bestConstant (.coupled (213867522997) (33406182773)))) (.split (.leaf 256 .bestConstant (.coupled (213599290434) (33292100933))) (.leaf 256 .bestConstant (.coupled (214204232890) (33345490521))))
theorem certifiedThreeSubtree82_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree82 ⟨124554051584, 128849018880, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree82_supported : certifiedThreeSubtree82.supported := by
  norm_num [certifiedThreeSubtree82, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree83 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (213397420328) (33311804713))) (.leaf 512 .bestConstant (.coupled (213735568710) (33252682119)))) (.split (.leaf 512 .bestConstant (.coupled (214104126432) (33301094518))) (.leaf 512 .bestConstant (.coupled (214433822655) (33238619113))))
theorem certifiedThreeSubtree83_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree83 ⟨120259084288, 128849018880, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree83_supported : certifiedThreeSubtree83.supported := by
  norm_num [certifiedThreeSubtree83, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
