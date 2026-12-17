import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1014 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214520127500) (33818744195))) (.leaf 1024 .earlyPair (.coupled (214595891112) (33798476794)))
theorem certifiedThreeSubtree1014_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1014 ⟨185757335552, 186831077376, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1014_supported : certifiedThreeSubtree1014.supported := by
  norm_num [certifiedThreeSubtree1014, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1015 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214343971020) (33830414571))
theorem certifiedThreeSubtree1015_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1015 ⟨186831077376, 187904819200, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1015_supported : certifiedThreeSubtree1015.supported := by
  norm_num [certifiedThreeSubtree1015, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1016 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214563086693) (33821044117))
theorem certifiedThreeSubtree1016_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1016 ⟨186831077376, 187904819200, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1016_supported : certifiedThreeSubtree1016.supported := by
  norm_num [certifiedThreeSubtree1016, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1017 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214605234587) (33823154092))) (.leaf 1024 .earlyPair (.coupled (214680616204) (33802687834)))
theorem certifiedThreeSubtree1017_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1017 ⟨187904819200, 188978561024, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1017_supported : certifiedThreeSubtree1017.supported := by
  norm_num [certifiedThreeSubtree1017, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1018 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214600298047) (33808541080))
theorem certifiedThreeSubtree1018_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1018 ⟨186831077376, 187904819200, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1018_supported : certifiedThreeSubtree1018.supported := by
  norm_num [certifiedThreeSubtree1018, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1019 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214717177860) (33789937775))
theorem certifiedThreeSubtree1019_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1019 ⟨187904819200, 188978561024, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1019_supported : certifiedThreeSubtree1019.supported := by
  norm_num [certifiedThreeSubtree1019, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1020 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214514272778) (33804052350))
theorem certifiedThreeSubtree1020_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1020 ⟨184683593728, 185757335552, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1020_supported : certifiedThreeSubtree1020.supported := by
  norm_num [certifiedThreeSubtree1020, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1021 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214633149897) (33786024499))
theorem certifiedThreeSubtree1021_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1021 ⟨185757335552, 186831077376, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1021_supported : certifiedThreeSubtree1021.supported := by
  norm_num [certifiedThreeSubtree1021, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1022 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214665399494) (33763481064))
theorem certifiedThreeSubtree1022_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1022 ⟨184683593728, 185757335552, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1022_supported : certifiedThreeSubtree1022.supported := by
  norm_num [certifiedThreeSubtree1022, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1023 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214783555950) (33745183131))
theorem certifiedThreeSubtree1023_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1023 ⟨185757335552, 186831077376, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1023_supported : certifiedThreeSubtree1023.supported := by
  norm_num [certifiedThreeSubtree1023, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1024 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214750666695) (33767573698))
theorem certifiedThreeSubtree1024_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1024 ⟨186831077376, 187904819200, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1024_supported : certifiedThreeSubtree1024.supported := by
  norm_num [certifiedThreeSubtree1024, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1025 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214866838750) (33748706116))
theorem certifiedThreeSubtree1025_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1025 ⟨187904819200, 188978561024, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1025_supported : certifiedThreeSubtree1025.supported := by
  norm_num [certifiedThreeSubtree1025, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1026 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215043543084) (33737267226))) (.leaf 1024 .earlyPair (.coupled (215158999062) (33718084653)))
theorem certifiedThreeSubtree1026_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1026 ⟨186831077376, 188978561024, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1026_supported : certifiedThreeSubtree1026.supported := by
  norm_num [certifiedThreeSubtree1026, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1027 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284857390544) (71020787123))
theorem certifiedThreeSubtree1027_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1027 ⟨188978561024, 191126044672, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1027_supported : certifiedThreeSubtree1027.supported := by
  norm_num [certifiedThreeSubtree1027, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1028 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284937031097) (71020657416))
theorem certifiedThreeSubtree1028_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1028 ⟨191126044672, 193273528320, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1028_supported : certifiedThreeSubtree1028.supported := by
  norm_num [certifiedThreeSubtree1028, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1029 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284961667368) (71038271634))
theorem certifiedThreeSubtree1029_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1029 ⟨188978561024, 191126044672, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1029_supported : certifiedThreeSubtree1029.supported := by
  norm_num [certifiedThreeSubtree1029, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1030 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285149113369) (71106017870))) (.leaf 1024 .earlyPair (.separate (284895049830) (71022447387)))
theorem certifiedThreeSubtree1030_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1030 ⟨188978561024, 191126044672, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1030_supported : certifiedThreeSubtree1030.supported := by
  norm_num [certifiedThreeSubtree1030, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1031 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285236303500) (71093886030))) (.leaf 1024 .earlyPair (.separate (284979356741) (71017321113)))
theorem certifiedThreeSubtree1031_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1031 ⟨191126044672, 193273528320, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1031_supported : certifiedThreeSubtree1031.supported := by
  norm_num [certifiedThreeSubtree1031, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
