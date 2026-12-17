import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1032 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285031223948) (71043791420))) (.leaf 1024 .earlyPair (.separate (285165518045) (71072100453)))
theorem certifiedThreeSubtree1032_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1032 ⟨191126044672, 193273528320, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1032_supported : certifiedThreeSubtree1032.supported := by
  norm_num [certifiedThreeSubtree1032, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1033 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285129743198) (71030687341))
theorem certifiedThreeSubtree1033_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1033 ⟨193273528320, 195421011968, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1033_supported : certifiedThreeSubtree1033.supported := by
  norm_num [certifiedThreeSubtree1033, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1034 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285318973685) (71092916180))) (.leaf 1024 .earlyPair (.separate (285059178213) (71006385370)))
theorem certifiedThreeSubtree1034_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1034 ⟨193273528320, 195421011968, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1034_supported : certifiedThreeSubtree1034.supported := by
  norm_num [certifiedThreeSubtree1034, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1035 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285397175334) (71087078460))) (.leaf 1024 .earlyPair (.separate (285134564848) (71001517306)))
theorem certifiedThreeSubtree1035_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1035 ⟨195421011968, 197568495616, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1035_supported : certifiedThreeSubtree1035.supported := by
  norm_num [certifiedThreeSubtree1035, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1036 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285189872189) (71033744316))) (.leaf 1024 .earlyPair (.separate (285318740417) (71055889140)))
theorem certifiedThreeSubtree1036_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1036 ⟨195421011968, 197568495616, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1036_supported : certifiedThreeSubtree1036.supported := by
  norm_num [certifiedThreeSubtree1036, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1037 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285112772679) (71040661924))) (.leaf 1024 .earlyPair (.separate (285244336078) (71060941713)))
theorem certifiedThreeSubtree1037_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1037 ⟨193273528320, 195421011968, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1037_supported : certifiedThreeSubtree1037.supported := by
  norm_num [certifiedThreeSubtree1037, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1038 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285297953795) (71095694945))
theorem certifiedThreeSubtree1038_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1038 ⟨193273528320, 194347270144, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1038_supported : certifiedThreeSubtree1038.supported := by
  norm_num [certifiedThreeSubtree1038, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1039 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285232636737) (71063907374))
theorem certifiedThreeSubtree1039_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1039 ⟨194347270144, 195421011968, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1039_supported : certifiedThreeSubtree1039.supported := by
  norm_num [certifiedThreeSubtree1039, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1040 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285178076612) (71033052804))
theorem certifiedThreeSubtree1040_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1040 ⟨195421011968, 196494753792, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1040_supported : certifiedThreeSubtree1040.supported := by
  norm_num [certifiedThreeSubtree1040, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1041 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285306020959) (71057203244))
theorem certifiedThreeSubtree1041_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1041 ⟨196494753792, 197568495616, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1041_supported : certifiedThreeSubtree1041.supported := by
  norm_num [certifiedThreeSubtree1041, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1042 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285422844408) (71093486927))
theorem certifiedThreeSubtree1042_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1042 ⟨195421011968, 196494753792, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1042_supported : certifiedThreeSubtree1042.supported := by
  norm_num [certifiedThreeSubtree1042, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1043 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285318469387) (71067864803))
theorem certifiedThreeSubtree1043_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1043 ⟨195421011968, 196494753792, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1043_supported : certifiedThreeSubtree1043.supported := by
  norm_num [certifiedThreeSubtree1043, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1044 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285354311300) (71064956975))
theorem certifiedThreeSubtree1044_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1044 ⟨196494753792, 197568495616, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1044_supported : certifiedThreeSubtree1044.supported := by
  norm_num [certifiedThreeSubtree1044, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1045 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285445398276) (71091849236))
theorem certifiedThreeSubtree1045_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1045 ⟨196494753792, 197568495616, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1045_supported : certifiedThreeSubtree1045.supported := by
  norm_num [certifiedThreeSubtree1045, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1046 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284945174931) (71053287186))) (.leaf 1024 .earlyPair (.separate (285082236196) (71077973983)))
theorem certifiedThreeSubtree1046_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1046 ⟨188978561024, 191126044672, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1046_supported : certifiedThreeSubtree1046.supported := by
  norm_num [certifiedThreeSubtree1046, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1047 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285132390604) (71108800796))
theorem certifiedThreeSubtree1047_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1047 ⟨188978561024, 190052302848, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1047_supported : certifiedThreeSubtree1047.supported := by
  norm_num [certifiedThreeSubtree1047, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1048 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285072636777) (71080402769))
theorem certifiedThreeSubtree1048_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1048 ⟨190052302848, 191126044672, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1048_supported : certifiedThreeSubtree1048.supported := by
  norm_num [certifiedThreeSubtree1048, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1049 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285217411458) (71099203061))
theorem certifiedThreeSubtree1049_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1049 ⟨191126044672, 192199786496, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1049_supported : certifiedThreeSubtree1049.supported := by
  norm_num [certifiedThreeSubtree1049, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1050 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285154858571) (71072336938))
theorem certifiedThreeSubtree1050_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1050 ⟨192199786496, 193273528320, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1050_supported : certifiedThreeSubtree1050.supported := by
  norm_num [certifiedThreeSubtree1050, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
