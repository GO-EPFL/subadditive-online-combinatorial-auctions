import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree721 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284471836259) (71187630670))
theorem certifiedThreeSubtree721_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree721 ⟨170724950016, 171798691840, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree721_supported : certifiedThreeSubtree721.supported := by
  norm_num [certifiedThreeSubtree721, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree722 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284408898786) (71185180973))
theorem certifiedThreeSubtree722_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree722 ⟨169651208192, 170724950016, 173946175488, 175019917312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree722_supported : certifiedThreeSubtree722.supported := by
  norm_num [certifiedThreeSubtree722, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree723 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213153878246) (33859687482))
theorem certifiedThreeSubtree723_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree723 ⟨169651208192, 170724950016, 175019917312, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree723_supported : certifiedThreeSubtree723.supported := by
  norm_num [certifiedThreeSubtree723, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree724 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213211031817) (33865768018))
theorem certifiedThreeSubtree724_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree724 ⟨170724950016, 171798691840, 173946175488, 175019917312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree724_supported : certifiedThreeSubtree724.supported := by
  norm_num [certifiedThreeSubtree724, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree725 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213290899730) (33847303072))
theorem certifiedThreeSubtree725_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree725 ⟨170724950016, 171798691840, 175019917312, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree725_supported : certifiedThreeSubtree725.supported := by
  norm_num [certifiedThreeSubtree725, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree726 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284279265446) (71180915949))
theorem certifiedThreeSubtree726_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree726 ⟨167503724544, 168577466368, 176093659136, 177167400960⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree726_supported : certifiedThreeSubtree726.supported := by
  norm_num [certifiedThreeSubtree726, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree727 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213036814487) (33846853797))
theorem certifiedThreeSubtree727_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree727 ⟨167503724544, 168577466368, 177167400960, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree727_supported : certifiedThreeSubtree727.supported := by
  norm_num [certifiedThreeSubtree727, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree728 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213095807985) (33853383358))
theorem certifiedThreeSubtree728_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree728 ⟨168577466368, 169651208192, 176093659136, 177167400960⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree728_supported : certifiedThreeSubtree728.supported := by
  norm_num [certifiedThreeSubtree728, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree729 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213176144314) (33835157052))
theorem certifiedThreeSubtree729_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree729 ⟨168577466368, 169651208192, 177167400960, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree729_supported : certifiedThreeSubtree729.supported := by
  norm_num [certifiedThreeSubtree729, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree730 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213117388633) (33828748456))
theorem certifiedThreeSubtree730_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree730 ⟨167503724544, 168577466368, 178241142784, 179314884608⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree730_supported : certifiedThreeSubtree730.supported := by
  norm_num [certifiedThreeSubtree730, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree731 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213341077651) (33822241254))
theorem certifiedThreeSubtree731_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree731 ⟨167503724544, 168577466368, 179314884608, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree731_supported : certifiedThreeSubtree731.supported := by
  norm_num [certifiedThreeSubtree731, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree732 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213399602879) (33828493428))) (.leaf 1024 .earlyPair (.coupled (213479505593) (33810144093)))
theorem certifiedThreeSubtree732_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree732 ⟨168577466368, 169651208192, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree732_supported : certifiedThreeSubtree732.supported := by
  norm_num [certifiedThreeSubtree732, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree733 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213233979200) (33841341269))
theorem certifiedThreeSubtree733_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree733 ⟨169651208192, 170724950016, 176093659136, 177167400960⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree733_supported : certifiedThreeSubtree733.supported := by
  norm_num [certifiedThreeSubtree733, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree734 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213313879997) (33822946723))
theorem certifiedThreeSubtree734_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree734 ⟨169651208192, 170724950016, 177167400960, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree734_supported : certifiedThreeSubtree734.supported := by
  norm_num [certifiedThreeSubtree734, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree735 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213370569190) (33828790460))
theorem certifiedThreeSubtree735_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree735 ⟨170724950016, 171798691840, 176093659136, 177167400960⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree735_supported : certifiedThreeSubtree735.supported := by
  norm_num [certifiedThreeSubtree735, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree736 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213593346681) (33821745679))
theorem certifiedThreeSubtree736_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree736 ⟨170724950016, 171798691840, 177167400960, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree736_supported : certifiedThreeSubtree736.supported := by
  norm_num [certifiedThreeSubtree736, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree737 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213536880803) (33816054896))) (.leaf 1024 .earlyPair (.coupled (213616353510) (33797539777)))
theorem certifiedThreeSubtree737_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree737 ⟨169651208192, 170724950016, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree737_supported : certifiedThreeSubtree737.supported := by
  norm_num [certifiedThreeSubtree737, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
