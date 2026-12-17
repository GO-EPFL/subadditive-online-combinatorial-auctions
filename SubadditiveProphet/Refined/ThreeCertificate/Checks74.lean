import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1336 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215350608158) (33700293802))) (.leaf 1024 .earlyPair (.coupled (215461535762) (33679765933)))
theorem certifiedThreeSubtree1336_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1336 ⟨191126044672, 193273528320, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1336_supported : certifiedThreeSubtree1336.supported := by
  norm_num [certifiedThreeSubtree1336, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1337 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215497513889) (33658125906))) (.leaf 1024 .earlyPair (.coupled (215607782982) (33637355216)))
theorem certifiedThreeSubtree1337_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1337 ⟨191126044672, 193273528320, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1337_supported : certifiedThreeSubtree1337.supported := by
  norm_num [certifiedThreeSubtree1337, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1338 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215134869778) (33733175163))
theorem certifiedThreeSubtree1338_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1338 ⟨193273528320, 194347270144, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1338_supported : certifiedThreeSubtree1338.supported := by
  norm_num [certifiedThreeSubtree1338, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1339 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215387821183) (33722972303))
theorem certifiedThreeSubtree1339_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1339 ⟨194347270144, 195421011968, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1339_supported : certifiedThreeSubtree1339.supported := by
  norm_num [certifiedThreeSubtree1339, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1340 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215424970610) (33701381349))) (.leaf 1024 .earlyPair (.coupled (215534017785) (33680322545)))
theorem certifiedThreeSubtree1340_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1340 ⟨193273528320, 195421011968, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1340_supported : certifiedThreeSubtree1340.supported := by
  norm_num [certifiedThreeSubtree1340, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1341 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215496260872) (33701769963))) (.leaf 1024 .earlyPair (.coupled (215603452358) (33680188788)))
theorem certifiedThreeSubtree1341_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1341 ⟨195421011968, 197568495616, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1341_supported : certifiedThreeSubtree1341.supported := by
  norm_num [certifiedThreeSubtree1341, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1342 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215641812448) (33658883629))) (.leaf 1024 .earlyPair (.coupled (215748368366) (33637070001)))
theorem certifiedThreeSubtree1342_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1342 ⟨195421011968, 197568495616, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1342_supported : certifiedThreeSubtree1342.supported := by
  norm_num [certifiedThreeSubtree1342, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1343 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215571192704) (33658851031))) (.leaf 1024 .earlyPair (.coupled (215679592899) (33637554663)))
theorem certifiedThreeSubtree1343_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1343 ⟨193273528320, 195421011968, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1343_supported : certifiedThreeSubtree1343.supported := by
  norm_num [certifiedThreeSubtree1343, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1344 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215716791089) (33616201744))) (.leaf 1024 .earlyPair (.coupled (215824552049) (33594670960)))
theorem certifiedThreeSubtree1344_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1344 ⟨193273528320, 195421011968, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1344_supported : certifiedThreeSubtree1344.supported := by
  norm_num [certifiedThreeSubtree1344, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1345 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215786750198) (33615882313))) (.leaf 1024 .earlyPair (.coupled (215892678066) (33593839321)))
theorem certifiedThreeSubtree1345_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1345 ⟨195421011968, 197568495616, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1345_supported : certifiedThreeSubtree1345.supported := by
  norm_num [certifiedThreeSubtree1345, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1346 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216217195093) (33593504418))) (.leaf 512 .earlyPair (.coupled (216462789389) (33601497068)))
theorem certifiedThreeSubtree1346_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1346 ⟨195421011968, 197568495616, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1346_supported : certifiedThreeSubtree1346.supported := by
  norm_num [certifiedThreeSubtree1346, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1347 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215022626866) (33812522781))) (.leaf 1024 .earlyPair (.coupled (215096221642) (33791174008)))
theorem certifiedThreeSubtree1347_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1347 ⟨197568495616, 198642237440, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1347_supported : certifiedThreeSubtree1347.supported := by
  norm_num [certifiedThreeSubtree1347, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1348 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215090039840) (33798563066))
theorem certifiedThreeSubtree1348_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1348 ⟨198642237440, 199715979264, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1348_supported : certifiedThreeSubtree1348.supported := by
  norm_num [certifiedThreeSubtree1348, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1349 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215129539882) (33777060595))
theorem certifiedThreeSubtree1349_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1349 ⟨197568495616, 198642237440, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1349_supported : certifiedThreeSubtree1349.supported := by
  norm_num [certifiedThreeSubtree1349, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1350 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215236185468) (33755481220))
theorem certifiedThreeSubtree1350_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1350 ⟨198642237440, 199715979264, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1350_supported : certifiedThreeSubtree1350.supported := by
  norm_num [certifiedThreeSubtree1350, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1351 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215196087068) (33776841281))
theorem certifiedThreeSubtree1351_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1351 ⟨199715979264, 200789721088, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1351_supported : certifiedThreeSubtree1351.supported := by
  norm_num [certifiedThreeSubtree1351, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1352 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215300901980) (33754745512))
theorem certifiedThreeSubtree1352_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1352 ⟨200789721088, 201863462912, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1352_supported : certifiedThreeSubtree1352.supported := by
  norm_num [certifiedThreeSubtree1352, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
