import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree669 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283830686469) (71171133020))) (.leaf 1024 .earlyPair (.separate (283618956625) (71109529665)))
theorem certifiedThreeSubtree669_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree669 ⟨158913789952, 161061273600, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree669_supported : certifiedThreeSubtree669.supported := by
  norm_num [certifiedThreeSubtree669, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree670 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283984611542) (71190843551))) (.leaf 1024 .earlyPair (.separate (283769457744) (71114766136)))
theorem certifiedThreeSubtree670_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree670 ⟨161061273600, 163208757248, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree670_supported : certifiedThreeSubtree670.supported := by
  norm_num [certifiedThreeSubtree670, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree671 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (283795523869) (71141023974))) (.leaf 1024 .earlyPair (.separate (283969788215) (71176712951)))
theorem certifiedThreeSubtree671_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree671 ⟨161061273600, 163208757248, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree671_supported : certifiedThreeSubtree671.supported := by
  norm_num [certifiedThreeSubtree671, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree672 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283336136074) (71096054081))) (.leaf 1024 .bestConstant (.separate (283541834687) (71159169701)))
theorem certifiedThreeSubtree672_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree672 ⟨154618822656, 156766306304, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree672_supported : certifiedThreeSubtree672.supported := by
  norm_num [certifiedThreeSubtree672, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree673 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (283704047965) (71170311031))
theorem certifiedThreeSubtree673_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree673 ⟨156766306304, 158913789952, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree673_supported : certifiedThreeSubtree673.supported := by
  norm_num [certifiedThreeSubtree673, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree674 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283485142204) (71123428273))) (.leaf 1024 .bestConstant (.separate (283666138841) (71156084787)))
theorem certifiedThreeSubtree674_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree674 ⟨156766306304, 158913789952, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree674_supported : certifiedThreeSubtree674.supported := by
  norm_num [certifiedThreeSubtree674, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree675 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283551286281) (71168522014))
theorem certifiedThreeSubtree675_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree675 ⟨154618822656, 156766306304, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree675_supported : certifiedThreeSubtree675.supported := by
  norm_num [certifiedThreeSubtree675, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree676 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (283526332491) (71168943697))
theorem certifiedThreeSubtree676_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree676 ⟨154618822656, 155692564480, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree676_supported : certifiedThreeSubtree676.supported := by
  norm_num [certifiedThreeSubtree676, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree677 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283514476132) (71155955555))
theorem certifiedThreeSubtree677_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree677 ⟨155692564480, 156766306304, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree677_supported : certifiedThreeSubtree677.supported := by
  norm_num [certifiedThreeSubtree677, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree678 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (283688278575) (71186212848))
theorem certifiedThreeSubtree678_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree678 ⟨156766306304, 157840048128, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree678_supported : certifiedThreeSubtree678.supported := by
  norm_num [certifiedThreeSubtree678, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree679 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283672972892) (71165321944))
theorem certifiedThreeSubtree679_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree679 ⟨157840048128, 158913789952, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree679_supported : certifiedThreeSubtree679.supported := by
  norm_num [certifiedThreeSubtree679, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree680 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283695258934) (71193510032))
theorem certifiedThreeSubtree680_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree680 ⟨156766306304, 157840048128, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree680_supported : certifiedThreeSubtree680.supported := by
  norm_num [certifiedThreeSubtree680, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree681 : ProposedSubdivision := .leaf 2048 .bestConstant (.coupled (212574437473) (33799621370))
theorem certifiedThreeSubtree681_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree681 ⟨157840048128, 158913789952, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree681_supported : certifiedThreeSubtree681.supported := by
  norm_num [certifiedThreeSubtree681, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree682 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (283643030079) (71131595210))) (.leaf 1024 .earlyPair (.separate (283820634163) (71171500281)))
theorem certifiedThreeSubtree682_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree682 ⟨158913789952, 161061273600, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree682_supported : certifiedThreeSubtree682.supported := by
  norm_num [certifiedThreeSubtree682, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree683 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283844784411) (71194362645))
theorem certifiedThreeSubtree683_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree683 ⟨158913789952, 159987531776, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree683_supported : certifiedThreeSubtree683.supported := by
  norm_num [certifiedThreeSubtree683, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree684 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (283826081315) (71176708059))
theorem certifiedThreeSubtree684_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree684 ⟨159987531776, 161061273600, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree684_supported : certifiedThreeSubtree684.supported := by
  norm_num [certifiedThreeSubtree684, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree685 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (283800829047) (71149548325))
theorem certifiedThreeSubtree685_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree685 ⟨161061273600, 162135015424, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree685_supported : certifiedThreeSubtree685.supported := by
  norm_num [certifiedThreeSubtree685, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree686 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (283973876455) (71187075663))
theorem certifiedThreeSubtree686_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree686 ⟨162135015424, 163208757248, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree686_supported : certifiedThreeSubtree686.supported := by
  norm_num [certifiedThreeSubtree686, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
