import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree284 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285888953124) (71037389412))
theorem certifiedThreeSubtree284_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree284 ⟨210453397504, 210990268416, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree284_supported : certifiedThreeSubtree284.supported := by
  norm_num [certifiedThreeSubtree284, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree285 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214840201149) (33941772624))
theorem certifiedThreeSubtree285_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree285 ⟨210990268416, 211527139328, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree285_supported : certifiedThreeSubtree285.supported := by
  norm_num [certifiedThreeSubtree285, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree286 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285909683385) (71029238764))
theorem certifiedThreeSubtree286_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree286 ⟨211527139328, 212064010240, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree286_supported : certifiedThreeSubtree286.supported := by
  norm_num [certifiedThreeSubtree286, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree287 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214866576130) (33940542010))
theorem certifiedThreeSubtree287_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree287 ⟨212064010240, 212600881152, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree287_supported : certifiedThreeSubtree287.supported := by
  norm_num [certifiedThreeSubtree287, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree288 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214817919425) (33914446627))) (.leaf 1024 .earlyPair (.coupled (214939059320) (33918271085)))
theorem certifiedThreeSubtree288_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree288 ⟨211527139328, 212600881152, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree288_supported : certifiedThreeSubtree288.supported := by
  norm_num [certifiedThreeSubtree288, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree289 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214791374954) (33915639364))) (.leaf 1024 .earlyPair (.coupled (214912845054) (33919585866)))
theorem certifiedThreeSubtree289_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree289 ⟨210453397504, 211527139328, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree289_supported : certifiedThreeSubtree289.supported := by
  norm_num [certifiedThreeSubtree289, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree290 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214879085728) (33904915065))
theorem certifiedThreeSubtree290_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree290 ⟨210453397504, 211527139328, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree290_supported : certifiedThreeSubtree290.supported := by
  norm_num [certifiedThreeSubtree290, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree291 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214905179018) (33903558113))
theorem certifiedThreeSubtree291_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree291 ⟨211527139328, 212600881152, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree291_supported : certifiedThreeSubtree291.supported := by
  norm_num [certifiedThreeSubtree291, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree292 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214977412707) (33881244270))
theorem certifiedThreeSubtree292_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree292 ⟨211527139328, 212600881152, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree292_supported : certifiedThreeSubtree292.supported := by
  norm_num [certifiedThreeSubtree292, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree293 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214843744600) (33913090108))) (.leaf 1024 .earlyPair (.coupled (214964557186) (33916793375)))
theorem certifiedThreeSubtree293_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree293 ⟨212600881152, 213674622976, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree293_supported : certifiedThreeSubtree293.supported := by
  norm_num [certifiedThreeSubtree293, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree294 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214930557273) (33902038847))
theorem certifiedThreeSubtree294_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree294 ⟨212600881152, 213674622976, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree294_supported : certifiedThreeSubtree294.supported := by
  norm_num [certifiedThreeSubtree294, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree295 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214955224398) (33900358417))
theorem certifiedThreeSubtree295_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree295 ⟨213674622976, 214748364800, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree295_supported : certifiedThreeSubtree295.supported := by
  norm_num [certifiedThreeSubtree295, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree296 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215027145631) (33877880108))
theorem certifiedThreeSubtree296_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree296 ⟨213674622976, 214748364800, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree296_supported : certifiedThreeSubtree296.supported := by
  norm_num [certifiedThreeSubtree296, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree297 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215002633985) (33879642406))
theorem certifiedThreeSubtree297_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree297 ⟨212600881152, 213674622976, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree297_supported : certifiedThreeSubtree297.supported := by
  norm_num [certifiedThreeSubtree297, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree298 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215074567462) (33857221131))
theorem certifiedThreeSubtree298_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree298 ⟨212600881152, 213674622976, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree298_supported : certifiedThreeSubtree298.supported := by
  norm_num [certifiedThreeSubtree298, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree299 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215098924725) (33855377409))
theorem certifiedThreeSubtree299_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree299 ⟨213674622976, 214748364800, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree299_supported : certifiedThreeSubtree299.supported := by
  norm_num [certifiedThreeSubtree299, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree300 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215170562280) (33832850617))
theorem certifiedThreeSubtree300_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree300 ⟨213674622976, 214748364800, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree300_supported : certifiedThreeSubtree300.supported := by
  norm_num [certifiedThreeSubtree300, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
