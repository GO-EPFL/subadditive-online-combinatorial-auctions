import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree738 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213637301627) (33812005750))
theorem certifiedThreeSubtree738_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree738 ⟨170724950016, 171798691840, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree738_supported : certifiedThreeSubtree738.supported := by
  norm_num [certifiedThreeSubtree738, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree739 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284004730569) (71169313854))
theorem certifiedThreeSubtree739_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree739 ⟨163208757248, 164282499072, 180388626432, 181462368256⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree739_supported : certifiedThreeSubtree739.supported := by
  norm_num [certifiedThreeSubtree739, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree740 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (212934836421) (33830288146))
theorem certifiedThreeSubtree740_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree740 ⟨163208757248, 164282499072, 181462368256, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree740_supported : certifiedThreeSubtree740.supported := by
  norm_num [certifiedThreeSubtree740, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree741 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284173827027) (71201956176))
theorem certifiedThreeSubtree741_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree741 ⟨164282499072, 165356240896, 180388626432, 181462368256⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree741_supported : certifiedThreeSubtree741.supported := by
  norm_num [certifiedThreeSubtree741, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree742 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213078864951) (33819940678))
theorem certifiedThreeSubtree742_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree742 ⟨164282499072, 165356240896, 181462368256, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree742_supported : certifiedThreeSubtree742.supported := by
  norm_num [certifiedThreeSubtree742, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree743 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213016354813) (33812652206))) (.leaf 1024 .earlyPair (.coupled (213097662656) (33794963624)))
theorem certifiedThreeSubtree743_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree743 ⟨163208757248, 164282499072, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree743_supported : certifiedThreeSubtree743.supported := by
  norm_num [certifiedThreeSubtree743, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree744 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213126163339) (33811540691))
theorem certifiedThreeSubtree744_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree744 ⟨164282499072, 165356240896, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree744_supported : certifiedThreeSubtree744.supported := by
  norm_num [certifiedThreeSubtree744, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree745 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213140427666) (33826997105))) (.leaf 1024 .earlyPair (.coupled (213221246360) (33809060216)))
theorem certifiedThreeSubtree745_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree745 ⟨165356240896, 166429982720, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree745_supported : certifiedThreeSubtree745.supported := by
  norm_num [certifiedThreeSubtree745, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree746 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213281627661) (33815764195))) (.leaf 1024 .earlyPair (.coupled (213362001323) (33797654883)))
theorem certifiedThreeSubtree746_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree746 ⟨166429982720, 167503724544, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree746_supported : certifiedThreeSubtree746.supported := by
  norm_num [certifiedThreeSubtree746, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree747 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213267722689) (33800346254))
theorem certifiedThreeSubtree747_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree747 ⟨165356240896, 166429982720, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree747_supported : certifiedThreeSubtree747.supported := by
  norm_num [certifiedThreeSubtree747, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree748 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213407668819) (33788632256))
theorem certifiedThreeSubtree748_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree748 ⟨166429982720, 167503724544, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree748_supported : certifiedThreeSubtree748.supported := by
  norm_num [certifiedThreeSubtree748, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree749 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213145038608) (33786624879))
theorem certifiedThreeSubtree749_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree749 ⟨163208757248, 164282499072, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree749_supported : certifiedThreeSubtree749.supported := by
  norm_num [certifiedThreeSubtree749, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree750 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213287332329) (33775609017))
theorem certifiedThreeSubtree750_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree750 ⟨164282499072, 165356240896, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree750_supported : certifiedThreeSubtree750.supported := by
  norm_num [certifiedThreeSubtree750, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree751 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213449454974) (33762531239))) (.leaf 1024 .earlyPair (.coupled (213590834554) (33751108890)))
theorem certifiedThreeSubtree751_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree751 ⟨163208757248, 165356240896, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree751_supported : certifiedThreeSubtree751.supported := by
  norm_num [certifiedThreeSubtree751, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree752 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213428006382) (33764071631))
theorem certifiedThreeSubtree752_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree752 ⟨165356240896, 166429982720, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree752_supported : certifiedThreeSubtree752.supported := by
  norm_num [certifiedThreeSubtree752, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree753 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213710244590) (33763580120))
theorem certifiedThreeSubtree753_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree753 ⟨166429982720, 167503724544, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree753_supported : certifiedThreeSubtree753.supported := by
  norm_num [certifiedThreeSubtree753, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree754 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213730608942) (33739171502))) (.leaf 1024 .earlyPair (.coupled (213868797932) (33726726928)))
theorem certifiedThreeSubtree754_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree754 ⟨165356240896, 167503724544, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree754_supported : certifiedThreeSubtree754.supported := by
  norm_num [certifiedThreeSubtree754, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
