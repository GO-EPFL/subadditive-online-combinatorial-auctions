import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1302 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214801683266) (33807601628))) (.leaf 1024 .earlyPair (.coupled (214876340804) (33786810030)))
theorem certifiedThreeSubtree1302_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1302 ⟨191126044672, 192199786496, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1302_supported : certifiedThreeSubtree1302.supported := by
  norm_num [certifiedThreeSubtree1302, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1303 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214875662718) (33795541848))
theorem certifiedThreeSubtree1303_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1303 ⟨192199786496, 193273528320, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1303_supported : certifiedThreeSubtree1303.supported := by
  norm_num [certifiedThreeSubtree1303, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1304 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214436128617) (33882735678))
theorem certifiedThreeSubtree1304_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1304 ⟨193273528320, 194347270144, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1304_supported : certifiedThreeSubtree1304.supported := by
  norm_num [certifiedThreeSubtree1304, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1305 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214511106788) (33861910123))
theorem certifiedThreeSubtree1305_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1305 ⟨193273528320, 194347270144, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1305_supported : certifiedThreeSubtree1305.supported := by
  norm_num [certifiedThreeSubtree1305, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1306 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214548842361) (33863131851))
theorem certifiedThreeSubtree1306_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1306 ⟨194347270144, 195421011968, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1306_supported : certifiedThreeSubtree1306.supported := by
  norm_num [certifiedThreeSubtree1306, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1307 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214623473944) (33842177780))
theorem certifiedThreeSubtree1307_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1307 ⟨194347270144, 195421011968, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1307_supported : certifiedThreeSubtree1307.supported := by
  norm_num [certifiedThreeSubtree1307, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1308 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214585920328) (33841051035))
theorem certifiedThreeSubtree1308_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1308 ⟨193273528320, 194347270144, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1308_supported : certifiedThreeSubtree1308.supported := by
  norm_num [certifiedThreeSubtree1308, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1309 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214660569978) (33820158651))
theorem certifiedThreeSubtree1309_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1309 ⟨193273528320, 194347270144, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1309_supported : certifiedThreeSubtree1309.supported := by
  norm_num [certifiedThreeSubtree1309, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1310 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214697942955) (33821190971))
theorem certifiedThreeSubtree1310_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1310 ⟨194347270144, 195421011968, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1310_supported : certifiedThreeSubtree1310.supported := by
  norm_num [certifiedThreeSubtree1310, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1311 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214915643960) (33810867217))
theorem certifiedThreeSubtree1311_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1311 ⟨194347270144, 195421011968, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1311_supported : certifiedThreeSubtree1311.supported := by
  norm_num [certifiedThreeSubtree1311, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1312 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214660248653) (33843123771))
theorem certifiedThreeSubtree1312_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1312 ⟨195421011968, 196494753792, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1312_supported : certifiedThreeSubtree1312.supported := by
  norm_num [certifiedThreeSubtree1312, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1313 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214734538747) (33822043377))
theorem certifiedThreeSubtree1313_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1313 ⟨195421011968, 196494753792, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1313_supported : certifiedThreeSubtree1313.supported := by
  norm_num [certifiedThreeSubtree1313, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1314 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214770361991) (33822717300))
theorem certifiedThreeSubtree1314_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1314 ⟨196494753792, 197568495616, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1314_supported : certifiedThreeSubtree1314.supported := by
  norm_num [certifiedThreeSubtree1314, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1315 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214987733485) (33812147507))
theorem certifiedThreeSubtree1315_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1315 ⟨196494753792, 197568495616, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1315_supported : certifiedThreeSubtree1315.supported := by
  norm_num [certifiedThreeSubtree1315, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1316 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214952074049) (33811596106))) (.leaf 1024 .earlyPair (.coupled (215026016259) (33790429741)))
theorem certifiedThreeSubtree1316_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1316 ⟨195421011968, 196494753792, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1316_supported : certifiedThreeSubtree1316.supported := by
  norm_num [certifiedThreeSubtree1316, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1317 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215021644430) (33798259174))
theorem certifiedThreeSubtree1317_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1317 ⟨196494753792, 197568495616, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1317_supported : certifiedThreeSubtree1317.supported := by
  norm_num [certifiedThreeSubtree1317, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1318 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214878438659) (33809959420))) (.leaf 1024 .earlyPair (.coupled (214952735021) (33788978782)))
theorem certifiedThreeSubtree1318_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1318 ⟨193273528320, 194347270144, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1318_supported : certifiedThreeSubtree1318.supported := by
  norm_num [certifiedThreeSubtree1318, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
