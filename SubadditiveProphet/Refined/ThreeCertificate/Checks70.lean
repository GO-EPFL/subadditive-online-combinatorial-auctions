import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1268 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215708440077) (33717319151))
theorem certifiedThreeSubtree1268_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1268 ⟨205084688384, 206158430208, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1268_supported : certifiedThreeSubtree1268.supported := by
  norm_num [certifiedThreeSubtree1268, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1269 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285163224164) (71122871083))
theorem certifiedThreeSubtree1269_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1269 ⟨188978561024, 189515431936, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1269_supported : certifiedThreeSubtree1269.supported := by
  norm_num [certifiedThreeSubtree1269, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1270 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285230580581) (71137269386))
theorem certifiedThreeSubtree1270_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1270 ⟨189515431936, 190052302848, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1270_supported : certifiedThreeSubtree1270.supported := by
  norm_num [certifiedThreeSubtree1270, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1271 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213882948267) (33912323277))
theorem certifiedThreeSubtree1271_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1271 ⟨188978561024, 189515431936, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1271_supported : certifiedThreeSubtree1271.supported := by
  norm_num [certifiedThreeSubtree1271, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1272 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213942243266) (33903462549))
theorem certifiedThreeSubtree1272_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1272 ⟨189515431936, 190052302848, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1272_supported : certifiedThreeSubtree1272.supported := by
  norm_num [certifiedThreeSubtree1272, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1273 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213924971877) (33914814799))
theorem certifiedThreeSubtree1273_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1273 ⟨190052302848, 190589173760, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1273_supported : certifiedThreeSubtree1273.supported := by
  norm_num [certifiedThreeSubtree1273, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1274 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213983762712) (33905807233))
theorem certifiedThreeSubtree1274_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1274 ⟨190589173760, 191126044672, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1274_supported : certifiedThreeSubtree1274.supported := by
  norm_num [certifiedThreeSubtree1274, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1275 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214001193536) (33894493668))
theorem certifiedThreeSubtree1275_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1275 ⟨190052302848, 190589173760, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1275_supported : certifiedThreeSubtree1275.supported := by
  norm_num [certifiedThreeSubtree1275, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1276 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214273090551) (33911925203))
theorem certifiedThreeSubtree1276_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1276 ⟨190589173760, 191126044672, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1276_supported : certifiedThreeSubtree1276.supported := by
  norm_num [certifiedThreeSubtree1276, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1277 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214102914284) (33903121015))) (.leaf 1024 .earlyPair (.coupled (214231648720) (33909709131)))
theorem certifiedThreeSubtree1277_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1277 ⟨188978561024, 190052302848, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1277_supported : certifiedThreeSubtree1277.supported := by
  norm_num [certifiedThreeSubtree1277, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1278 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214179130044) (33882840500))) (.leaf 1024 .earlyPair (.coupled (214307677846) (33889336486)))
theorem certifiedThreeSubtree1278_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1278 ⟨188978561024, 190052302848, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1278_supported : certifiedThreeSubtree1278.supported := by
  norm_num [certifiedThreeSubtree1278, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1279 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214220772424) (33885097664))) (.leaf 1024 .earlyPair (.coupled (214348926410) (33891452521)))
theorem certifiedThreeSubtree1279_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1279 ⟨190052302848, 191126044672, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1279_supported : certifiedThreeSubtree1279.supported := by
  norm_num [certifiedThreeSubtree1279, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1280 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214317628956) (33877675004))
theorem certifiedThreeSubtree1280_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1280 ⟨190052302848, 191126044672, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1280_supported : certifiedThreeSubtree1280.supported := by
  norm_num [certifiedThreeSubtree1280, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1281 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214042211357) (33896692515))
theorem certifiedThreeSubtree1281_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1281 ⟨191126044672, 191662915584, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1281_supported : certifiedThreeSubtree1281.supported := by
  norm_num [certifiedThreeSubtree1281, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1282 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214313726836) (33913951395))
theorem certifiedThreeSubtree1282_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1282 ⟨191662915584, 192199786496, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1282_supported : certifiedThreeSubtree1282.supported := by
  norm_num [certifiedThreeSubtree1282, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1283 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214261607519) (33887164737))) (.leaf 1024 .earlyPair (.coupled (214389371278) (33893379581)))
theorem certifiedThreeSubtree1283_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1283 ⟨191126044672, 192199786496, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1283_supported : certifiedThreeSubtree1283.supported := by
  norm_num [certifiedThreeSubtree1283, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1284 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214301640328) (33889043258))) (.leaf 1024 .earlyPair (.coupled (214429017472) (33895119135)))
theorem certifiedThreeSubtree1284_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1284 ⟨192199786496, 193273528320, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1284_supported : certifiedThreeSubtree1284.supported := by
  norm_num [certifiedThreeSubtree1284, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
