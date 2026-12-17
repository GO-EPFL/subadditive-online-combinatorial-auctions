import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1285 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214397422436) (33881234596))
theorem certifiedThreeSubtree1285_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1285 ⟨192199786496, 193273528320, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1285_supported : certifiedThreeSubtree1285.supported := by
  norm_num [certifiedThreeSubtree1285, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1286 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214357924203) (33879548192))
theorem certifiedThreeSubtree1286_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1286 ⟨191126044672, 192199786496, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1286_supported : certifiedThreeSubtree1286.supported := by
  norm_num [certifiedThreeSubtree1286, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1287 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214433274338) (33858916283))
theorem certifiedThreeSubtree1287_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1287 ⟨191126044672, 192199786496, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1287_supported : certifiedThreeSubtree1287.supported := by
  norm_num [certifiedThreeSubtree1287, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1288 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214472585705) (33860505437))
theorem certifiedThreeSubtree1288_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1288 ⟨192199786496, 193273528320, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1288_supported : certifiedThreeSubtree1288.supported := by
  norm_num [certifiedThreeSubtree1288, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1289 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214547582988) (33839742151))
theorem certifiedThreeSubtree1289_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1289 ⟨192199786496, 193273528320, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1289_supported : certifiedThreeSubtree1289.supported := by
  norm_num [certifiedThreeSubtree1289, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1290 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214276531787) (33875613522))
theorem certifiedThreeSubtree1290_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1290 ⟨188978561024, 190052302848, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1290_supported : certifiedThreeSubtree1290.supported := by
  norm_num [certifiedThreeSubtree1290, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1291 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214352261231) (33855178733))
theorem certifiedThreeSubtree1291_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1291 ⟨188978561024, 190052302848, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1291_supported : certifiedThreeSubtree1291.supported := by
  norm_num [certifiedThreeSubtree1291, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1292 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214393167826) (33857141216))
theorem certifiedThreeSubtree1292_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1292 ⟨190052302848, 191126044672, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1292_supported : certifiedThreeSubtree1292.supported := by
  norm_num [certifiedThreeSubtree1292, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1293 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214468538081) (33836572148))
theorem certifiedThreeSubtree1293_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1293 ⟨190052302848, 191126044672, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1293_supported : certifiedThreeSubtree1293.supported := by
  norm_num [certifiedThreeSubtree1293, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1294 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214427820691) (33834708113))
theorem certifiedThreeSubtree1294_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1294 ⟨188978561024, 190052302848, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1294_supported : certifiedThreeSubtree1294.supported := by
  norm_num [certifiedThreeSubtree1294, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1295 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214503210816) (33814202026))
theorem certifiedThreeSubtree1295_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1295 ⟨188978561024, 190052302848, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1295_supported : certifiedThreeSubtree1295.supported := by
  norm_num [certifiedThreeSubtree1295, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1296 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214543740379) (33815968203))
theorem certifiedThreeSubtree1296_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1296 ⟨190052302848, 191126044672, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1296_supported : certifiedThreeSubtree1296.supported := by
  norm_num [certifiedThreeSubtree1296, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1297 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214762123657) (33806148759))
theorem certifiedThreeSubtree1297_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1297 ⟨190052302848, 191126044672, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1297_supported : certifiedThreeSubtree1297.supported := by
  norm_num [certifiedThreeSubtree1297, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1298 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214508457176) (33838249693))
theorem certifiedThreeSubtree1298_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1298 ⟨191126044672, 192199786496, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1298_supported : certifiedThreeSubtree1298.supported := by
  norm_num [certifiedThreeSubtree1298, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1299 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214583473483) (33817548715))
theorem certifiedThreeSubtree1299_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1299 ⟨191126044672, 192199786496, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1299_supported : certifiedThreeSubtree1299.supported := by
  norm_num [certifiedThreeSubtree1299, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1300 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214622415092) (33818945049))
theorem certifiedThreeSubtree1300_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1300 ⟨192199786496, 193273528320, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1300_supported : certifiedThreeSubtree1300.supported := by
  norm_num [certifiedThreeSubtree1300, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1301 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214840453314) (33808871372))
theorem certifiedThreeSubtree1301_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1301 ⟨192199786496, 193273528320, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1301_supported : certifiedThreeSubtree1301.supported := by
  norm_num [certifiedThreeSubtree1301, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
