import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1051 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285267435678) (71112257163))
theorem certifiedThreeSubtree1051_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1051 ⟨191126044672, 192199786496, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1051_supported : certifiedThreeSubtree1051.supported := by
  norm_num [certifiedThreeSubtree1051, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1052 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285164141457) (71083402686))
theorem certifiedThreeSubtree1052_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1052 ⟨191126044672, 192199786496, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1052_supported : certifiedThreeSubtree1052.supported := by
  norm_num [certifiedThreeSubtree1052, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1053 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285204379754) (71079990926))
theorem certifiedThreeSubtree1053_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1053 ⟨192199786496, 193273528320, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1053_supported : certifiedThreeSubtree1053.supported := by
  norm_num [certifiedThreeSubtree1053, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1054 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285296426255) (71107644720))
theorem certifiedThreeSubtree1054_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1054 ⟨192199786496, 193273528320, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1054_supported : certifiedThreeSubtree1054.supported := by
  norm_num [certifiedThreeSubtree1054, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1055 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285122892624) (71109795506))
theorem certifiedThreeSubtree1055_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1055 ⟨188978561024, 190052302848, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1055_supported : certifiedThreeSubtree1055.supported := by
  norm_num [certifiedThreeSubtree1055, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1056 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285122788478) (71088504712))
theorem certifiedThreeSubtree1056_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1056 ⟨190052302848, 191126044672, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1056_supported : certifiedThreeSubtree1056.supported := by
  norm_num [certifiedThreeSubtree1056, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1057 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285215330398) (71116354691))
theorem certifiedThreeSubtree1057_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1057 ⟨190052302848, 191126044672, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1057_supported : certifiedThreeSubtree1057.supported := by
  norm_num [certifiedThreeSubtree1057, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1058 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285173108086) (71117617615))
theorem certifiedThreeSubtree1058_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1058 ⟨188978561024, 190052302848, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1058_supported : certifiedThreeSubtree1058.supported := by
  norm_num [certifiedThreeSubtree1058, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1059 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213873223227) (68966401960))
theorem certifiedThreeSubtree1059_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1059 ⟨188978561024, 189515431936, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1059_supported : certifiedThreeSubtree1059.supported := by
  norm_num [certifiedThreeSubtree1059, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1060 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285138261154) (71109595021))
theorem certifiedThreeSubtree1060_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1060 ⟨189515431936, 190052302848, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1060_supported : certifiedThreeSubtree1060.supported := by
  norm_num [certifiedThreeSubtree1060, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1061 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285113082804) (71093365431))
theorem certifiedThreeSubtree1061_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1061 ⟨190052302848, 190589173760, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1061_supported : certifiedThreeSubtree1061.supported := by
  norm_num [certifiedThreeSubtree1061, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1062 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285179998247) (71104183758))
theorem certifiedThreeSubtree1062_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1062 ⟨190589173760, 191126044672, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1062_supported : certifiedThreeSubtree1062.supported := by
  norm_num [certifiedThreeSubtree1062, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1063 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285205396903) (71121256793))
theorem certifiedThreeSubtree1063_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1063 ⟨190052302848, 190589173760, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1063_supported : certifiedThreeSubtree1063.supported := by
  norm_num [certifiedThreeSubtree1063, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1064 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285272069842) (71131770458))
theorem certifiedThreeSubtree1064_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1064 ⟨190589173760, 191126044672, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1064_supported : certifiedThreeSubtree1064.supported := by
  norm_num [certifiedThreeSubtree1064, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1065 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285256434309) (71110874703))
theorem certifiedThreeSubtree1065_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1065 ⟨191126044672, 192199786496, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1065_supported : certifiedThreeSubtree1065.supported := by
  norm_num [certifiedThreeSubtree1065, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1066 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285154385056) (71090814414))
theorem certifiedThreeSubtree1066_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1066 ⟨191126044672, 191662915584, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1066_supported : certifiedThreeSubtree1066.supported := by
  norm_num [certifiedThreeSubtree1066, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1067 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285220619274) (71102281156))
theorem certifiedThreeSubtree1067_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1067 ⟨191662915584, 192199786496, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1067_supported : certifiedThreeSubtree1067.supported := by
  norm_num [certifiedThreeSubtree1067, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
