import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1085 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285233653145) (71082850878))
theorem certifiedThreeSubtree1085_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1085 ⟨193273528320, 193810399232, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1085_supported : certifiedThreeSubtree1085.supported := by
  norm_num [certifiedThreeSubtree1085, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1086 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285298538296) (71092891651))
theorem certifiedThreeSubtree1086_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1086 ⟨193810399232, 194347270144, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1086_supported : certifiedThreeSubtree1086.supported := by
  norm_num [certifiedThreeSubtree1086, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1087 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285271631525) (71079146187))
theorem certifiedThreeSubtree1087_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1087 ⟨194347270144, 194884141056, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1087_supported : certifiedThreeSubtree1087.supported := by
  norm_num [certifiedThreeSubtree1087, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1088 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285335848678) (71090402887))
theorem certifiedThreeSubtree1088_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1088 ⟨194884141056, 195421011968, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1088_supported : certifiedThreeSubtree1088.supported := by
  norm_num [certifiedThreeSubtree1088, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1089 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285362971380) (71106287471))
theorem certifiedThreeSubtree1089_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1089 ⟨194347270144, 194884141056, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1089_supported : certifiedThreeSubtree1089.supported := by
  norm_num [certifiedThreeSubtree1089, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1090 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285426955020) (71117885752))
theorem certifiedThreeSubtree1090_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1090 ⟨194884141056, 195421011968, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1090_supported : certifiedThreeSubtree1090.supported := by
  norm_num [certifiedThreeSubtree1090, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1091 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285409792436) (71095232467))
theorem certifiedThreeSubtree1091_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1091 ⟨195421011968, 196494753792, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1091_supported : certifiedThreeSubtree1091.supported := by
  norm_num [certifiedThreeSubtree1091, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1092 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285308514309) (71072776212))
theorem certifiedThreeSubtree1092_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1092 ⟨195421011968, 195957882880, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1092_supported : certifiedThreeSubtree1092.supported := by
  norm_num [certifiedThreeSubtree1092, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1093 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285372067778) (71085916268))
theorem certifiedThreeSubtree1093_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1093 ⟨195957882880, 196494753792, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1093_supported : certifiedThreeSubtree1093.supported := by
  norm_num [certifiedThreeSubtree1093, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1094 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285344307537) (71069906434))
theorem certifiedThreeSubtree1094_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1094 ⟨196494753792, 197031624704, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1094_supported : certifiedThreeSubtree1094.supported := by
  norm_num [certifiedThreeSubtree1094, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1095 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285407201577) (71079457428))
theorem certifiedThreeSubtree1095_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1095 ⟨197031624704, 197568495616, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1095_supported : certifiedThreeSubtree1095.supported := by
  norm_num [certifiedThreeSubtree1095, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1096 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285435175697) (71097223348))
theorem certifiedThreeSubtree1096_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1096 ⟨196494753792, 197031624704, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1096_supported : certifiedThreeSubtree1096.supported := by
  norm_num [certifiedThreeSubtree1096, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1097 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285497840556) (71106749901))
theorem certifiedThreeSubtree1097_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1097 ⟨197031624704, 197568495616, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1097_supported : certifiedThreeSubtree1097.supported := by
  norm_num [certifiedThreeSubtree1097, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1098 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285399617048) (71100185054))
theorem certifiedThreeSubtree1098_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1098 ⟨195421011968, 195957882880, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1098_supported : certifiedThreeSubtree1098.supported := by
  norm_num [certifiedThreeSubtree1098, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1099 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285462939195) (71112889328))
theorem certifiedThreeSubtree1099_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1099 ⟨195957882880, 196494753792, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1099_supported : certifiedThreeSubtree1099.supported := by
  norm_num [certifiedThreeSubtree1099, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1100 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214123020933) (33924421184))
theorem certifiedThreeSubtree1100_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1100 ⟨195421011968, 195957882880, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1100_supported : certifiedThreeSubtree1100.supported := by
  norm_num [certifiedThreeSubtree1100, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
