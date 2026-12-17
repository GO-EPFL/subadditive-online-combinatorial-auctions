import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree704 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (283946648993) (71157928214))
theorem certifiedThreeSubtree704_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree704 ⟨163208757248, 164282499072, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree704_supported : certifiedThreeSubtree704.supported := by
  norm_num [certifiedThreeSubtree704, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree705 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284171607616) (71197944345))
theorem certifiedThreeSubtree705_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree705 ⟨164282499072, 165356240896, 178241142784, 179314884608⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree705_supported : certifiedThreeSubtree705.supported := by
  norm_num [certifiedThreeSubtree705, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree706 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284075294190) (71171412746))
theorem certifiedThreeSubtree706_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree706 ⟨164282499072, 165356240896, 179314884608, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree706_supported : certifiedThreeSubtree706.supported := by
  norm_num [certifiedThreeSubtree706, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree707 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284087250196) (71166995926))
theorem certifiedThreeSubtree707_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree707 ⟨165356240896, 166429982720, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree707_supported : certifiedThreeSubtree707.supported := by
  norm_num [certifiedThreeSubtree707, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree708 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284309534174) (71199420973))
theorem certifiedThreeSubtree708_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree708 ⟨166429982720, 167503724544, 176093659136, 177167400960⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree708_supported : certifiedThreeSubtree708.supported := by
  norm_num [certifiedThreeSubtree708, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree709 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284212552975) (71178594276))
theorem certifiedThreeSubtree709_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree709 ⟨166429982720, 167503724544, 177167400960, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree709_supported : certifiedThreeSubtree709.supported := by
  norm_num [certifiedThreeSubtree709, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree710 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284144565404) (71177091358))
theorem certifiedThreeSubtree710_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree710 ⟨165356240896, 166429982720, 178241142784, 179314884608⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree710_supported : certifiedThreeSubtree710.supported := by
  norm_num [certifiedThreeSubtree710, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree711 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (212916031147) (33833110397))
theorem certifiedThreeSubtree711_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree711 ⟨165356240896, 166429982720, 179314884608, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree711_supported : certifiedThreeSubtree711.supported := by
  norm_num [certifiedThreeSubtree711, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree712 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (212976891125) (33840096781))
theorem certifiedThreeSubtree712_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree712 ⟨166429982720, 167503724544, 178241142784, 179314884608⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree712_supported : certifiedThreeSubtree712.supported := by
  norm_num [certifiedThreeSubtree712, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree713 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213057705509) (33822113564))
theorem certifiedThreeSubtree713_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree713 ⟨166429982720, 167503724544, 179314884608, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree713_supported : certifiedThreeSubtree713.supported := by
  norm_num [certifiedThreeSubtree713, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree714 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284221381600) (71164675399))
theorem certifiedThreeSubtree714_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree714 ⟨167503724544, 168577466368, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree714_supported : certifiedThreeSubtree714.supported := by
  norm_num [certifiedThreeSubtree714, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree715 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284190658439) (71144703840))
theorem certifiedThreeSubtree715_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree715 ⟨168577466368, 169651208192, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree715_supported : certifiedThreeSubtree715.supported := by
  norm_num [certifiedThreeSubtree715, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree716 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284222703068) (71171832772))
theorem certifiedThreeSubtree716_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree716 ⟨167503724544, 168577466368, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree716_supported : certifiedThreeSubtree716.supported := by
  norm_num [certifiedThreeSubtree716, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree717 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284247142391) (71155481942))
theorem certifiedThreeSubtree717_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree717 ⟨168577466368, 169651208192, 173946175488, 175019917312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree717_supported : certifiedThreeSubtree717.supported := by
  norm_num [certifiedThreeSubtree717, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree718 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284344711268) (71185579568))
theorem certifiedThreeSubtree718_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree718 ⟨168577466368, 169651208192, 175019917312, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree718_supported : certifiedThreeSubtree718.supported := by
  norm_num [certifiedThreeSubtree718, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree719 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284353076061) (71174632995))
theorem certifiedThreeSubtree719_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree719 ⟨169651208192, 170724950016, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree719_supported : certifiedThreeSubtree719.supported := by
  norm_num [certifiedThreeSubtree719, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree720 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284374872959) (71157813440))
theorem certifiedThreeSubtree720_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree720 ⟨170724950016, 171798691840, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree720_supported : certifiedThreeSubtree720.supported := by
  norm_num [certifiedThreeSubtree720, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
