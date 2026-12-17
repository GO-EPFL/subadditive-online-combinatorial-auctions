import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree965 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213751957588) (33903680689))
theorem certifiedThreeSubtree965_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree965 ⟨185757335552, 186294206464, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree965_supported : certifiedThreeSubtree965.supported := by
  norm_num [certifiedThreeSubtree965, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree966 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213812786751) (33895267836))
theorem certifiedThreeSubtree966_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree966 ⟨186294206464, 186831077376, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree966_supported : certifiedThreeSubtree966.supported := by
  norm_num [certifiedThreeSubtree966, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree967 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213972495616) (33894885887))) (.leaf 1024 .earlyPair (.coupled (214102438749) (33901906294)))
theorem certifiedThreeSubtree967_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree967 ⟨185757335552, 186831077376, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree967_supported : certifiedThreeSubtree967.supported := by
  norm_num [certifiedThreeSubtree967, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree968 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213927369637) (33891748503))) (.leaf 1024 .earlyPair (.coupled (214057723226) (33898915314)))
theorem certifiedThreeSubtree968_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree968 ⟨184683593728, 185757335552, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree968_supported : certifiedThreeSubtree968.supported := by
  norm_num [certifiedThreeSubtree968, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree969 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214027334507) (33885445745))
theorem certifiedThreeSubtree969_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree969 ⟨184683593728, 185757335552, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree969_supported : certifiedThreeSubtree969.supported := by
  norm_num [certifiedThreeSubtree969, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree970 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214071890144) (33888378810))
theorem certifiedThreeSubtree970_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree970 ⟨185757335552, 186831077376, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree970_supported : certifiedThreeSubtree970.supported := by
  norm_num [certifiedThreeSubtree970, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree971 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214148377740) (33868284347))
theorem certifiedThreeSubtree971_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree971 ⟨185757335552, 186831077376, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree971_supported : certifiedThreeSubtree971.supported := by
  norm_num [certifiedThreeSubtree971, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree972 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214016791511) (33897826051))) (.leaf 1024 .earlyPair (.coupled (214146327982) (33904701231)))
theorem certifiedThreeSubtree972_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree972 ⟨186831077376, 187904819200, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree972_supported : certifiedThreeSubtree972.supported := by
  norm_num [certifiedThreeSubtree972, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree973 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214115621388) (33891116538))
theorem certifiedThreeSubtree973_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree973 ⟨186831077376, 187904819200, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree973_supported : certifiedThreeSubtree973.supported := by
  norm_num [certifiedThreeSubtree973, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree974 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214136675231) (33880391760))) (.leaf 1024 .earlyPair (.coupled (214265620531) (33887029962)))
theorem certifiedThreeSubtree974_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree974 ⟨187904819200, 188978561024, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree974_supported : certifiedThreeSubtree974.supported := by
  norm_num [certifiedThreeSubtree974, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree975 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214234627584) (33873362281))
theorem certifiedThreeSubtree975_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree975 ⟨187904819200, 188978561024, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree975_supported : certifiedThreeSubtree975.supported := by
  norm_num [certifiedThreeSubtree975, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree976 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214191911325) (33870919733))
theorem certifiedThreeSubtree976_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree976 ⟨186831077376, 187904819200, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree976_supported : certifiedThreeSubtree976.supported := by
  norm_num [certifiedThreeSubtree976, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree977 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214268027572) (33850685627))
theorem certifiedThreeSubtree977_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree977 ⟨186831077376, 187904819200, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree977_supported : certifiedThreeSubtree977.supported := by
  norm_num [certifiedThreeSubtree977, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree978 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214310549496) (33853027394))
theorem certifiedThreeSubtree978_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree978 ⟨187904819200, 188978561024, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree978_supported : certifiedThreeSubtree978.supported := by
  norm_num [certifiedThreeSubtree978, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree979 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214386300005) (33832656098))
theorem certifiedThreeSubtree979_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree979 ⟨187904819200, 188978561024, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree979_supported : certifiedThreeSubtree979.supported := by
  norm_num [certifiedThreeSubtree979, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree980 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284784805992) (71138704651))
theorem certifiedThreeSubtree980_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree980 ⟨180388626432, 180925497344, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree980_supported : certifiedThreeSubtree980.supported := by
  norm_num [certifiedThreeSubtree980, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
