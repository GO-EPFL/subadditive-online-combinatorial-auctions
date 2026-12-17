import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1404 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213848001158) (33820782851))
theorem certifiedThreeSubtree1404_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1404 ⟨177167400960, 178241142784, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1404_supported : certifiedThreeSubtree1404.supported := by
  norm_num [certifiedThreeSubtree1404, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1405 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214069059196) (33812713412))
theorem certifiedThreeSubtree1405_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1405 ⟨177167400960, 178241142784, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1405_supported : certifiedThreeSubtree1405.supported := by
  norm_num [certifiedThreeSubtree1405, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1406 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213981970714) (33817054476))
theorem certifiedThreeSubtree1406_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1406 ⟨176093659136, 177167400960, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1406_supported : certifiedThreeSubtree1406.supported := by
  norm_num [certifiedThreeSubtree1406, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1407 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214109911061) (33801726253))
theorem certifiedThreeSubtree1407_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1407 ⟨177167400960, 178241142784, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1407_supported : certifiedThreeSubtree1407.supported := by
  norm_num [certifiedThreeSubtree1407, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1408 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214118909709) (33816697401))) (.leaf 1024 .earlyPair (.coupled (214196254147) (33797196058)))
theorem certifiedThreeSubtree1408_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1408 ⟨178241142784, 179314884608, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1408_supported : certifiedThreeSubtree1408.supported := by
  norm_num [certifiedThreeSubtree1408, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1409 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214207987308) (33809165514))
theorem certifiedThreeSubtree1409_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1409 ⟨179314884608, 180388626432, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1409_supported : certifiedThreeSubtree1409.supported := by
  norm_num [certifiedThreeSubtree1409, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1410 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214236393211) (33785937557))
theorem certifiedThreeSubtree1410_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1410 ⟨178241142784, 179314884608, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1410_supported : certifiedThreeSubtree1410.supported := by
  norm_num [certifiedThreeSubtree1410, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1411 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214361434442) (33769695202))
theorem certifiedThreeSubtree1411_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1411 ⟨179314884608, 180388626432, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1411_supported : certifiedThreeSubtree1411.supported := by
  norm_num [certifiedThreeSubtree1411, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1412 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214137020888) (33778307077))
theorem certifiedThreeSubtree1412_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1412 ⟨176093659136, 177167400960, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1412_supported : certifiedThreeSubtree1412.supported := by
  norm_num [certifiedThreeSubtree1412, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1413 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214264176684) (33762680394))
theorem certifiedThreeSubtree1413_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1413 ⟨177167400960, 178241142784, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1413_supported : certifiedThreeSubtree1413.supported := by
  norm_num [certifiedThreeSubtree1413, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1414 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214434473709) (33750566324))) (.leaf 1024 .earlyPair (.coupled (214560834016) (33734587672)))
theorem certifiedThreeSubtree1414_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1414 ⟨176093659136, 178241142784, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1414_supported : certifiedThreeSubtree1414.supported := by
  norm_num [certifiedThreeSubtree1414, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1415 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214389886183) (33746598415))
theorem certifiedThreeSubtree1415_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1415 ⟨178241142784, 179314884608, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1415_supported : certifiedThreeSubtree1415.supported := by
  norm_num [certifiedThreeSubtree1415, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1416 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214657303510) (33741116656))
theorem certifiedThreeSubtree1416_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1416 ⟨179314884608, 180388626432, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1416_supported : certifiedThreeSubtree1416.supported := by
  norm_num [certifiedThreeSubtree1416, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1417 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214685760274) (33718159296))) (.leaf 1024 .earlyPair (.coupled (214809269273) (33701287843)))
theorem certifiedThreeSubtree1417_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1417 ⟨178241142784, 180388626432, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1417_supported : certifiedThreeSubtree1417.supported := by
  norm_num [certifiedThreeSubtree1417, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1418 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213927885120) (33760577775))
theorem certifiedThreeSubtree1418_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1418 ⟨171798691840, 172872433664, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1418_supported : certifiedThreeSubtree1418.supported := by
  norm_num [certifiedThreeSubtree1418, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1419 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214202508781) (33757513414))
theorem certifiedThreeSubtree1419_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1419 ⟨172872433664, 173946175488, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1419_supported : certifiedThreeSubtree1419.supported := by
  norm_num [certifiedThreeSubtree1419, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1420 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214226997223) (33733848741))) (.leaf 1024 .earlyPair (.coupled (214357650625) (33719119340)))
theorem certifiedThreeSubtree1420_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1420 ⟨171798691840, 173946175488, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1420_supported : certifiedThreeSubtree1420.supported := by
  norm_num [certifiedThreeSubtree1420, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
