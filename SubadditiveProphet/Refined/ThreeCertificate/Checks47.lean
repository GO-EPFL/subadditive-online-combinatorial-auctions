import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree879 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284623636707) (71139383278))
theorem certifiedThreeSubtree879_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree879 ⟨177167400960, 177704271872, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree879_supported : certifiedThreeSubtree879.supported := by
  norm_num [certifiedThreeSubtree879, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree880 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213563983884) (33910640701))
theorem certifiedThreeSubtree880_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree880 ⟨177704271872, 178241142784, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree880_supported : certifiedThreeSubtree880.supported := by
  norm_num [certifiedThreeSubtree880, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree881 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284687916196) (71134286973))
theorem certifiedThreeSubtree881_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree881 ⟨178241142784, 179314884608, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree881_supported : certifiedThreeSubtree881.supported := by
  norm_num [certifiedThreeSubtree881, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree882 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284783120494) (71163226856))
theorem certifiedThreeSubtree882_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree882 ⟨178241142784, 179314884608, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree882_supported : certifiedThreeSubtree882.supported := by
  norm_num [certifiedThreeSubtree882, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree883 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284836616809) (71161378590))
theorem certifiedThreeSubtree883_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree883 ⟨179314884608, 180388626432, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree883_supported : certifiedThreeSubtree883.supported := by
  norm_num [certifiedThreeSubtree883, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree884 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284732271658) (71139610063))
theorem certifiedThreeSubtree884_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree884 ⟨179314884608, 179851755520, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree884_supported : certifiedThreeSubtree884.supported := by
  norm_num [certifiedThreeSubtree884, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree885 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284805991705) (71155413847))
theorem certifiedThreeSubtree885_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree885 ⟨179851755520, 180388626432, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree885_supported : certifiedThreeSubtree885.supported := by
  norm_num [certifiedThreeSubtree885, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree886 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284678550987) (71141445189))
theorem certifiedThreeSubtree886_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree886 ⟨178241142784, 178778013696, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree886_supported : certifiedThreeSubtree886.supported := by
  norm_num [certifiedThreeSubtree886, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree887 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213615072301) (33915273137))
theorem certifiedThreeSubtree887_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree887 ⟨178778013696, 179314884608, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree887_supported : certifiedThreeSubtree887.supported := by
  norm_num [certifiedThreeSubtree887, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree888 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213560413020) (33887868022))) (.leaf 1024 .earlyPair (.coupled (213693517622) (33896038619)))
theorem certifiedThreeSubtree888_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree888 ⟨178241142784, 179314884608, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree888_supported : certifiedThreeSubtree888.supported := by
  norm_num [certifiedThreeSubtree888, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree889 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213610851769) (33892334349))) (.leaf 1024 .earlyPair (.coupled (213743520107) (33900350544)))
theorem certifiedThreeSubtree889_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree889 ⟨179314884608, 180388626432, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree889_supported : certifiedThreeSubtree889.supported := by
  norm_num [certifiedThreeSubtree889, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree890 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213714100535) (33887212977))
theorem certifiedThreeSubtree890_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree890 ⟨179314884608, 180388626432, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree890_supported : certifiedThreeSubtree890.supported := by
  norm_num [certifiedThreeSubtree890, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree891 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284762873802) (71196276924))) (.leaf 1024 .earlyPair (.coupled (213512020110) (33905796789)))
theorem certifiedThreeSubtree891_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree891 ⟨176093659136, 177167400960, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree891_supported : certifiedThreeSubtree891.supported := by
  norm_num [certifiedThreeSubtree891, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree892 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213456915221) (33878303782))) (.leaf 1024 .earlyPair (.coupled (213590904801) (33886787054)))
theorem certifiedThreeSubtree892_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree892 ⟨176093659136, 177167400960, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree892_supported : certifiedThreeSubtree892.supported := by
  norm_num [certifiedThreeSubtree892, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree893 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213509102810) (33883191771))) (.leaf 1024 .earlyPair (.coupled (213642647793) (33891518059)))
theorem certifiedThreeSubtree893_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree893 ⟨177167400960, 178241142784, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree893_supported : certifiedThreeSubtree893.supported := by
  norm_num [certifiedThreeSubtree893, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree894 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213613575426) (33878507547))
theorem certifiedThreeSubtree894_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree894 ⟨177167400960, 178241142784, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree894_supported : certifiedThreeSubtree894.supported := by
  norm_num [certifiedThreeSubtree894, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree895 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213562009073) (33873841268))
theorem certifiedThreeSubtree895_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree895 ⟨176093659136, 177167400960, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree895_supported : certifiedThreeSubtree895.supported := by
  norm_num [certifiedThreeSubtree895, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
