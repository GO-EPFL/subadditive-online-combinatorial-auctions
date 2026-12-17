import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree896 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213640556295) (33854754491))
theorem certifiedThreeSubtree896_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree896 ⟨176093659136, 177167400960, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree896_supported : certifiedThreeSubtree896.supported := by
  norm_num [certifiedThreeSubtree896, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree897 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213691904903) (33859309093))
theorem certifiedThreeSubtree897_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree897 ⟨177167400960, 178241142784, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree897_supported : certifiedThreeSubtree897.supported := by
  norm_num [certifiedThreeSubtree897, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree898 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213770046495) (33840067395))
theorem certifiedThreeSubtree898_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree898 ⟨177167400960, 178241142784, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree898_supported : certifiedThreeSubtree898.supported := by
  norm_num [certifiedThreeSubtree898, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree899 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213664270626) (33882964224))
theorem certifiedThreeSubtree899_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree899 ⟨178241142784, 179314884608, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree899_supported : certifiedThreeSubtree899.supported := by
  norm_num [certifiedThreeSubtree899, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree900 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213742384519) (33863655074))
theorem certifiedThreeSubtree900_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree900 ⟨178241142784, 179314884608, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree900_supported : certifiedThreeSubtree900.supported := by
  norm_num [certifiedThreeSubtree900, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree901 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213792001022) (33867794165))
theorem certifiedThreeSubtree901_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree901 ⟨179314884608, 180388626432, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree901_supported : certifiedThreeSubtree901.supported := by
  norm_num [certifiedThreeSubtree901, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree902 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213869716688) (33848333426))
theorem certifiedThreeSubtree902_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree902 ⟨179314884608, 180388626432, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree902_supported : certifiedThreeSubtree902.supported := by
  norm_num [certifiedThreeSubtree902, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree903 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213820312139) (33844303349))
theorem certifiedThreeSubtree903_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree903 ⟨178241142784, 179314884608, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree903_supported : certifiedThreeSubtree903.supported := by
  norm_num [certifiedThreeSubtree903, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree904 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213898054288) (33824909412))
theorem certifiedThreeSubtree904_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree904 ⟨178241142784, 179314884608, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree904_supported : certifiedThreeSubtree904.supported := by
  norm_num [certifiedThreeSubtree904, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree905 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213947248460) (33828831127))
theorem certifiedThreeSubtree905_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree905 ⟨179314884608, 180388626432, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree905_supported : certifiedThreeSubtree905.supported := by
  norm_num [certifiedThreeSubtree905, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree906 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214167903645) (33820477696))
theorem certifiedThreeSubtree906_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree906 ⟨179314884608, 180388626432, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree906_supported : certifiedThreeSubtree906.supported := by
  norm_num [certifiedThreeSubtree906, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree907 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284758789118) (71110017858))
theorem certifiedThreeSubtree907_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree907 ⟨180388626432, 182536110080, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree907_supported : certifiedThreeSubtree907.supported := by
  norm_num [certifiedThreeSubtree907, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree908 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284746462745) (71121048394))
theorem certifiedThreeSubtree908_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree908 ⟨180388626432, 181462368256, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree908_supported : certifiedThreeSubtree908.supported := by
  norm_num [certifiedThreeSubtree908, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree909 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284698272855) (71094207122))
theorem certifiedThreeSubtree909_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree909 ⟨181462368256, 182536110080, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree909_supported : certifiedThreeSubtree909.supported := by
  norm_num [certifiedThreeSubtree909, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree910 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284849930835) (71120127154))
theorem certifiedThreeSubtree910_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree910 ⟨182536110080, 183609851904, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree910_supported : certifiedThreeSubtree910.supported := by
  norm_num [certifiedThreeSubtree910, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree911 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284798792903) (71094026544))
theorem certifiedThreeSubtree911_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree911 ⟨183609851904, 184683593728, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree911_supported : certifiedThreeSubtree911.supported := by
  norm_num [certifiedThreeSubtree911, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree912 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284843747541) (71121911416))
theorem certifiedThreeSubtree912_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree912 ⟨182536110080, 183609851904, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree912_supported : certifiedThreeSubtree912.supported := by
  norm_num [certifiedThreeSubtree912, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
