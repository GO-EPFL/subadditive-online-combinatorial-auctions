import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree863 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284436866346) (71160666742))
theorem certifiedThreeSubtree863_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree863 ⟨171798691840, 172872433664, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree863_supported : certifiedThreeSubtree863.supported := by
  norm_num [certifiedThreeSubtree863, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree864 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284497622565) (71159551040))
theorem certifiedThreeSubtree864_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree864 ⟨172872433664, 173946175488, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree864_supported : certifiedThreeSubtree864.supported := by
  norm_num [certifiedThreeSubtree864, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree865 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284587183043) (71193533314))) (.leaf 1024 .earlyPair (.coupled (213350816456) (33889978280)))
theorem certifiedThreeSubtree865_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree865 ⟨172872433664, 173946175488, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree865_supported : certifiedThreeSubtree865.supported := by
  norm_num [certifiedThreeSubtree865, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree866 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284460802019) (71132679801))
theorem certifiedThreeSubtree866_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree866 ⟨173946175488, 175019917312, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree866_supported : certifiedThreeSubtree866.supported := by
  norm_num [certifiedThreeSubtree866, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree867 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284557149559) (71162121604))
theorem certifiedThreeSubtree867_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree867 ⟨173946175488, 175019917312, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree867_supported : certifiedThreeSubtree867.supported := by
  norm_num [certifiedThreeSubtree867, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree868 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284615455180) (71163232787))
theorem certifiedThreeSubtree868_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree868 ⟨175019917312, 176093659136, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree868_supported : certifiedThreeSubtree868.supported := by
  norm_num [certifiedThreeSubtree868, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree869 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284705528762) (71193232503))) (.leaf 1024 .earlyPair (.coupled (213459175039) (33900739597)))
theorem certifiedThreeSubtree869_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree869 ⟨175019917312, 176093659136, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree869_supported : certifiedThreeSubtree869.supported := by
  norm_num [certifiedThreeSubtree869, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree870 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284646967773) (71190626141))) (.leaf 1024 .earlyPair (.coupled (213405442504) (33895467392)))
theorem certifiedThreeSubtree870_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree870 ⟨173946175488, 175019917312, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree870_supported : certifiedThreeSubtree870.supported := by
  norm_num [certifiedThreeSubtree870, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree871 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213377056249) (33882687422))
theorem certifiedThreeSubtree871_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree871 ⟨173946175488, 175019917312, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree871_supported : certifiedThreeSubtree871.supported := by
  norm_num [certifiedThreeSubtree871, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree872 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213430606526) (33887892718))
theorem certifiedThreeSubtree872_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree872 ⟨175019917312, 176093659136, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree872_supported : certifiedThreeSubtree872.supported := by
  norm_num [certifiedThreeSubtree872, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree873 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213509565644) (33868963582))
theorem certifiedThreeSubtree873_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree873 ⟨175019917312, 176093659136, 170724950016, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree873_supported : certifiedThreeSubtree873.supported := by
  norm_num [certifiedThreeSubtree873, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree874 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284522541675) (71123719300))
theorem certifiedThreeSubtree874_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree874 ⟨176093659136, 177167400960, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree874_supported : certifiedThreeSubtree874.supported := by
  norm_num [certifiedThreeSubtree874, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree875 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284674824721) (71155256422))
theorem certifiedThreeSubtree875_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree875 ⟨177167400960, 178241142784, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree875_supported : certifiedThreeSubtree875.supported := by
  norm_num [certifiedThreeSubtree875, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree876 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284576777405) (71132251658))
theorem certifiedThreeSubtree876_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree876 ⟨176093659136, 177167400960, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree876_supported : certifiedThreeSubtree876.supported := by
  norm_num [certifiedThreeSubtree876, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree877 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284672547124) (71161475749))
theorem certifiedThreeSubtree877_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree877 ⟨176093659136, 177167400960, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree877_supported : certifiedThreeSubtree877.supported := by
  norm_num [certifiedThreeSubtree877, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree878 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284728433057) (71163738202))
theorem certifiedThreeSubtree878_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree878 ⟨177167400960, 178241142784, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree878_supported : certifiedThreeSubtree878.supported := by
  norm_num [certifiedThreeSubtree878, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
