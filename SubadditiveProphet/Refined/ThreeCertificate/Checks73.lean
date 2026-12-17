import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1319 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214950197571) (33797255747))
theorem certifiedThreeSubtree1319_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1319 ⟨194347270144, 195421011968, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1319_supported : certifiedThreeSubtree1319.supported := by
  norm_num [certifiedThreeSubtree1319, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1320 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214987328891) (33775415379))
theorem certifiedThreeSubtree1320_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1320 ⟨193273528320, 194347270144, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1320_supported : certifiedThreeSubtree1320.supported := by
  norm_num [certifiedThreeSubtree1320, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1321 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215097708491) (33754894247))
theorem certifiedThreeSubtree1321_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1321 ⟨194347270144, 195421011968, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1321_supported : certifiedThreeSubtree1321.supported := by
  norm_num [certifiedThreeSubtree1321, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1322 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215059965828) (33776588867))
theorem certifiedThreeSubtree1322_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1322 ⟨195421011968, 196494753792, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1322_supported : certifiedThreeSubtree1322.supported := by
  norm_num [certifiedThreeSubtree1322, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1323 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215168466086) (33755534303))
theorem certifiedThreeSubtree1323_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1323 ⟨196494753792, 197568495616, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1323_supported : certifiedThreeSubtree1323.supported := by
  norm_num [certifiedThreeSubtree1323, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1324 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215206815845) (33733984105))
theorem certifiedThreeSubtree1324_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1324 ⟨195421011968, 196494753792, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1324_supported : certifiedThreeSubtree1324.supported := by
  norm_num [certifiedThreeSubtree1324, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1325 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215457924715) (33723193414))
theorem certifiedThreeSubtree1325_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1325 ⟨196494753792, 197568495616, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1325_supported : certifiedThreeSubtree1325.supported := by
  norm_num [certifiedThreeSubtree1325, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1326 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214721769628) (33804511309))) (.leaf 1024 .earlyPair (.coupled (214796795412) (33783912179)))
theorem certifiedThreeSubtree1326_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1326 ⟨188978561024, 190052302848, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1326_supported : certifiedThreeSubtree1326.supported := by
  norm_num [certifiedThreeSubtree1326, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1327 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214798002299) (33793106329))
theorem certifiedThreeSubtree1327_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1327 ⟨190052302848, 191126044672, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1327_supported : certifiedThreeSubtree1327.supported := by
  norm_num [certifiedThreeSubtree1327, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1328 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214832717646) (33770919165))
theorem certifiedThreeSubtree1328_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1328 ⟨188978561024, 190052302848, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1328_supported : certifiedThreeSubtree1328.supported := by
  norm_num [certifiedThreeSubtree1328, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1329 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214946932515) (33751491283))
theorem certifiedThreeSubtree1329_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1329 ⟨190052302848, 191126044672, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1329_supported : certifiedThreeSubtree1329.supported := by
  norm_num [certifiedThreeSubtree1329, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1330 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214911592104) (33773529225))
theorem certifiedThreeSubtree1330_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1330 ⟨191126044672, 192199786496, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1330_supported : certifiedThreeSubtree1330.supported := by
  norm_num [certifiedThreeSubtree1330, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1331 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215023876361) (33753550253))
theorem certifiedThreeSubtree1331_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1331 ⟨192199786496, 193273528320, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1331_supported : certifiedThreeSubtree1331.supported := by
  norm_num [certifiedThreeSubtree1331, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1332 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215059837429) (33731660103))
theorem certifiedThreeSubtree1332_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1332 ⟨191126044672, 192199786496, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1332_supported : certifiedThreeSubtree1332.supported := by
  norm_num [certifiedThreeSubtree1332, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1333 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215314657121) (33722054440))
theorem certifiedThreeSubtree1333_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1333 ⟨192199786496, 193273528320, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1333_supported : certifiedThreeSubtree1333.supported := by
  norm_num [certifiedThreeSubtree1333, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1334 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215124883882) (33740165629))) (.leaf 1024 .earlyPair (.coupled (215238395679) (33720428955)))
theorem certifiedThreeSubtree1334_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1334 ⟨188978561024, 191126044672, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1334_supported : certifiedThreeSubtree1334.supported := by
  norm_num [certifiedThreeSubtree1334, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1335 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215273136351) (33698496352))) (.leaf 1024 .earlyPair (.coupled (215385969793) (33678508162)))
theorem certifiedThreeSubtree1335_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1335 ⟨188978561024, 191126044672, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1335_supported : certifiedThreeSubtree1335.supported := by
  norm_num [certifiedThreeSubtree1335, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
