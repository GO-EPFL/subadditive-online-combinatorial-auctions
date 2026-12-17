import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree456 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286343498399) (70887646104))
theorem certifiedThreeSubtree456_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree456 ⟨231928233984, 233001975808, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree456_supported : certifiedThreeSubtree456.supported := by
  norm_num [certifiedThreeSubtree456, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree457 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215387603579) (33917540740))
theorem certifiedThreeSubtree457_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree457 ⟨233001975808, 234075717632, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree457_supported : certifiedThreeSubtree457.supported := by
  norm_num [certifiedThreeSubtree457, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree458 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215444529461) (33898057255))) (.leaf 1024 .earlyPair (.coupled (215526408168) (33869740772)))
theorem certifiedThreeSubtree458_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree458 ⟨231928233984, 234075717632, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree458_supported : certifiedThreeSubtree458.supported := by
  norm_num [certifiedThreeSubtree458, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree459 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215468960851) (33889100227))) (.leaf 1024 .earlyPair (.coupled (215549292129) (33860364885)))
theorem certifiedThreeSubtree459_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree459 ⟨234075717632, 236223201280, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree459_supported : certifiedThreeSubtree459.supported := by
  norm_num [certifiedThreeSubtree459, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree460 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215607258135) (33841128525))) (.leaf 512 .earlyPair (.coupled (216123474966) (33862800595)))
theorem certifiedThreeSubtree460_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree460 ⟨234075717632, 236223201280, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree460_supported : certifiedThreeSubtree460.supported := by
  norm_num [certifiedThreeSubtree460, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree461 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215583348616) (33850363270))) (.leaf 1024 .earlyPair (.coupled (215664718744) (33821874258)))
theorem certifiedThreeSubtree461_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree461 ⟨231928233984, 234075717632, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree461_supported : certifiedThreeSubtree461.supported := by
  norm_num [certifiedThreeSubtree461, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree462 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215721672149) (33802601992))) (.leaf 512 .earlyPair (.coupled (216238294962) (33824444476)))
theorem certifiedThreeSubtree462_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree462 ⟨231928233984, 234075717632, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree462_supported : certifiedThreeSubtree462.supported := by
  norm_num [certifiedThreeSubtree462, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree463 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216032977192) (33812476761))) (.leaf 512 .earlyPair (.coupled (216260680451) (33814425702)))) (.leaf 1024 .earlyPair (.coupled (216187184530) (33783053178)))
theorem certifiedThreeSubtree463_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree463 ⟨234075717632, 236223201280, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree463_supported : certifiedThreeSubtree463.supported := by
  norm_num [certifiedThreeSubtree463, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree464 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215628607359) (33831338804))) (.leaf 512 .earlyPair (.coupled (216143823961) (33852503674)))
theorem certifiedThreeSubtree464_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree464 ⟨236223201280, 238370684928, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree464_supported : certifiedThreeSubtree464.supported := by
  norm_num [certifiedThreeSubtree464, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree465 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216070300823) (33821050972))
theorem certifiedThreeSubtree465_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree465 ⟨236223201280, 238370684928, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree465_supported : certifiedThreeSubtree465.supported := by
  norm_num [certifiedThreeSubtree465, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree466 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216087792937) (33810102217))) (.leaf 1024 .earlyPair (.coupled (216223708646) (33761171120)))
theorem certifiedThreeSubtree466_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree466 ⟨238370684928, 240518168576, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree466_supported : certifiedThreeSubtree466.supported := by
  norm_num [certifiedThreeSubtree466, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree467 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216206696915) (33772378659))) (.leaf 1024 .earlyPair (.coupled (216342625984) (33723651119)))
theorem certifiedThreeSubtree467_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree467 ⟨236223201280, 238370684928, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree467_supported : certifiedThreeSubtree467.supported := by
  norm_num [certifiedThreeSubtree467, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree468 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216359164393) (33712187588))) (.leaf 512 .earlyPair (.coupled (216781795133) (33682024877)))
theorem certifiedThreeSubtree468_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree468 ⟨238370684928, 240518168576, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree468_supported : certifiedThreeSubtree468.supported := by
  norm_num [certifiedThreeSubtree468, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree469 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286169566659) (70940266864))
theorem certifiedThreeSubtree469_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree469 ⟨223338299392, 224412041216, 120259084288, 121332826112⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree469_supported : certifiedThreeSubtree469.supported := by
  norm_num [certifiedThreeSubtree469, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree470 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215004275827) (33924479131))
theorem certifiedThreeSubtree470_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree470 ⟨223338299392, 224412041216, 121332826112, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree470_supported : certifiedThreeSubtree470.supported := by
  norm_num [certifiedThreeSubtree470, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree471 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215022321751) (33921401258))
theorem certifiedThreeSubtree471_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree471 ⟨224412041216, 225485783040, 120259084288, 121332826112⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree471_supported : certifiedThreeSubtree471.supported := by
  norm_num [certifiedThreeSubtree471, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree472 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215236967956) (33908213501))
theorem certifiedThreeSubtree472_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree472 ⟨224412041216, 225485783040, 121332826112, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree472_supported : certifiedThreeSubtree472.supported := by
  norm_num [certifiedThreeSubtree472, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree473 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215075127827) (33901336796))
theorem certifiedThreeSubtree473_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree473 ⟨223338299392, 224412041216, 122406567936, 123480309760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree473_supported : certifiedThreeSubtree473.supported := by
  norm_num [certifiedThreeSubtree473, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree474 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215289743160) (33888209745))
theorem certifiedThreeSubtree474_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree474 ⟨223338299392, 224412041216, 123480309760, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree474_supported : certifiedThreeSubtree474.supported := by
  norm_num [certifiedThreeSubtree474, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
