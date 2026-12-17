import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1068 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285194573080) (71085081841))
theorem certifiedThreeSubtree1068_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1068 ⟨192199786496, 192736657408, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1068_supported : certifiedThreeSubtree1068.supported := by
  norm_num [certifiedThreeSubtree1068, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1069 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285260130538) (71098931528))
theorem certifiedThreeSubtree1069_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1069 ⟨192736657408, 193273528320, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1069_supported : certifiedThreeSubtree1069.supported := by
  norm_num [certifiedThreeSubtree1069, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1070 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285286394819) (71112557383))
theorem certifiedThreeSubtree1070_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1070 ⟨192199786496, 192736657408, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1070_supported : certifiedThreeSubtree1070.supported := by
  norm_num [certifiedThreeSubtree1070, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1071 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285351714365) (71126252680))
theorem certifiedThreeSubtree1071_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1071 ⟨192736657408, 193273528320, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1071_supported : certifiedThreeSubtree1071.supported := by
  norm_num [certifiedThreeSubtree1071, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1072 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285246451667) (71118306960))
theorem certifiedThreeSubtree1072_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1072 ⟨191126044672, 191662915584, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1072_supported : certifiedThreeSubtree1072.supported := by
  norm_num [certifiedThreeSubtree1072, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1073 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285312445672) (71130051066))
theorem certifiedThreeSubtree1073_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1073 ⟨191662915584, 192199786496, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1073_supported : certifiedThreeSubtree1073.supported := by
  norm_num [certifiedThreeSubtree1073, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1074 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213966184206) (33917114184))
theorem certifiedThreeSubtree1074_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1074 ⟨191126044672, 191662915584, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1074_supported : certifiedThreeSubtree1074.supported := by
  norm_num [certifiedThreeSubtree1074, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1075 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214024474322) (33907961054))
theorem certifiedThreeSubtree1075_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1075 ⟨191662915584, 192199786496, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1075_supported : certifiedThreeSubtree1075.supported := by
  norm_num [certifiedThreeSubtree1075, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1076 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214006590299) (33919223032))
theorem certifiedThreeSubtree1076_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1076 ⟨192199786496, 192736657408, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1076_supported : certifiedThreeSubtree1076.supported := by
  norm_num [certifiedThreeSubtree1076, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1077 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214064383147) (33909925506))
theorem certifiedThreeSubtree1077_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1077 ⟨192736657408, 193273528320, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1077_supported : certifiedThreeSubtree1077.supported := by
  norm_num [certifiedThreeSubtree1077, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1078 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214082424766) (33898701748))
theorem certifiedThreeSubtree1078_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1078 ⟨192199786496, 192736657408, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1078_supported : certifiedThreeSubtree1078.supported := by
  norm_num [certifiedThreeSubtree1078, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1079 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214353562530) (33915789232))
theorem certifiedThreeSubtree1079_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1079 ⟨192736657408, 193273528320, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1079_supported : certifiedThreeSubtree1079.supported := by
  norm_num [certifiedThreeSubtree1079, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1080 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285347348989) (71101892218))
theorem certifiedThreeSubtree1080_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1080 ⟨193273528320, 194347270144, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1080_supported : certifiedThreeSubtree1080.supported := by
  norm_num [certifiedThreeSubtree1080, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1081 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285243509687) (71077951207))
theorem certifiedThreeSubtree1081_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1081 ⟨193273528320, 194347270144, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1081_supported : certifiedThreeSubtree1081.supported := by
  norm_num [certifiedThreeSubtree1081, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1082 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285281537538) (71071879513))
theorem certifiedThreeSubtree1082_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1082 ⟨194347270144, 195421011968, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1082_supported : certifiedThreeSubtree1082.supported := by
  norm_num [certifiedThreeSubtree1082, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1083 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285373099175) (71098999228))
theorem certifiedThreeSubtree1083_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1083 ⟨194347270144, 195421011968, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1083_supported : certifiedThreeSubtree1083.supported := by
  norm_num [certifiedThreeSubtree1083, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1084 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285335312473) (71105310190))
theorem certifiedThreeSubtree1084_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1084 ⟨193273528320, 194347270144, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1084_supported : certifiedThreeSubtree1084.supported := by
  norm_num [certifiedThreeSubtree1084, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
