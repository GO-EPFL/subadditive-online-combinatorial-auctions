import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree755 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213386672987) (33813159222))
theorem certifiedThreeSubtree755_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree755 ⟨167503724544, 168577466368, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree755_supported : certifiedThreeSubtree755.supported := by
  norm_num [certifiedThreeSubtree755, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree756 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213524307893) (33800759402))
theorem certifiedThreeSubtree756_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree756 ⟨168577466368, 169651208192, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree756_supported : certifiedThreeSubtree756.supported := by
  norm_num [certifiedThreeSubtree756, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree757 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213546021800) (33776406613))
theorem certifiedThreeSubtree757_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree757 ⟨167503724544, 168577466368, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree757_supported : certifiedThreeSubtree757.supported := by
  norm_num [certifiedThreeSubtree757, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree758 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213682801353) (33763676979))
theorem certifiedThreeSubtree758_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree758 ⟨168577466368, 169651208192, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree758_supported : certifiedThreeSubtree758.supported := by
  norm_num [certifiedThreeSubtree758, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree759 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213660375433) (33787857550))
theorem certifiedThreeSubtree759_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree759 ⟨169651208192, 170724950016, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree759_supported : certifiedThreeSubtree759.supported := by
  norm_num [certifiedThreeSubtree759, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree760 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213794894934) (33774461179))
theorem certifiedThreeSubtree760_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree760 ⟨170724950016, 171798691840, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree760_supported : certifiedThreeSubtree760.supported := by
  norm_num [certifiedThreeSubtree760, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree761 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213961179021) (33761878843))) (.leaf 1024 .earlyPair (.coupled (214094846142) (33748104306)))
theorem certifiedThreeSubtree761_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree761 ⟨169651208192, 171798691840, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree761_supported : certifiedThreeSubtree761.supported := by
  norm_num [certifiedThreeSubtree761, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree762 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213847715028) (33750962377))) (.leaf 1024 .earlyPair (.coupled (213983625785) (33737846992)))
theorem certifiedThreeSubtree762_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree762 ⟨167503724544, 169651208192, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree762_supported : certifiedThreeSubtree762.supported := by
  norm_num [certifiedThreeSubtree762, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree763 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214005421114) (33713782820))) (.leaf 1024 .earlyPair (.coupled (214140497634) (33700346698)))
theorem certifiedThreeSubtree763_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree763 ⟨167503724544, 169651208192, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree763_supported : certifiedThreeSubtree763.supported := by
  norm_num [certifiedThreeSubtree763, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree764 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214117995930) (33724241420))) (.leaf 1024 .earlyPair (.coupled (214250844201) (33710153026)))
theorem certifiedThreeSubtree764_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree764 ⟨169651208192, 171798691840, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree764_supported : certifiedThreeSubtree764.supported := by
  norm_num [certifiedThreeSubtree764, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree765 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214274046350) (33686425952))) (.leaf 1024 .earlyPair (.coupled (214406085685) (33672027875)))
theorem certifiedThreeSubtree765_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree765 ⟨169651208192, 171798691840, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree765_supported : certifiedThreeSubtree765.supported := by
  norm_num [certifiedThreeSubtree765, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree766 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283534732791) (71179922959))
theorem certifiedThreeSubtree766_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree766 ⟨154618822656, 155692564480, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree766_supported : certifiedThreeSubtree766.supported := by
  norm_num [certifiedThreeSubtree766, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree767 : ProposedSubdivision := .leaf 2048 .bestConstant (.coupled (212436679196) (33781799810))
theorem certifiedThreeSubtree767_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree767 ⟨155692564480, 156766306304, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree767_supported : certifiedThreeSubtree767.supported := by
  norm_num [certifiedThreeSubtree767, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree768 : ProposedSubdivision := .leaf 2048 .bestConstant (.coupled (212449705250) (33755844889))
theorem certifiedThreeSubtree768_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree768 ⟨154618822656, 155692564480, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree768_supported : certifiedThreeSubtree768.supported := by
  norm_num [certifiedThreeSubtree768, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree769 : ProposedSubdivision := .leaf 1024 .bestConstant (.coupled (212745991059) (33760168716))
theorem certifiedThreeSubtree769_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree769 ⟨155692564480, 156766306304, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree769_supported : certifiedThreeSubtree769.supported := by
  norm_num [certifiedThreeSubtree769, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree770 : ProposedSubdivision := .leaf 2048 .bestConstant (.coupled (212588935987) (33773895565))
theorem certifiedThreeSubtree770_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree770 ⟨156766306304, 157840048128, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree770_supported : certifiedThreeSubtree770.supported := by
  norm_num [certifiedThreeSubtree770, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
