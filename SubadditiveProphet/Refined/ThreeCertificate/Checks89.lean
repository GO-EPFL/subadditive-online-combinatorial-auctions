import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1602 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (220756433289) (32815275998))) (.leaf 256 .earlyPair (.coupled (221017736788) (32723784517)))) (.leaf 512 .earlyPair (.coupled (220945685263) (32723475099)))) (.split (.leaf 512 .earlyPair (.coupled (221089637765) (32648885156))) (.leaf 512 .earlyPair (.coupled (221456235859) (32536525739))))
theorem certifiedThreeSubtree1602_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1602 ⟨188978561024, 197568495616, 223338299392, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1602_supported : certifiedThreeSubtree1602.supported := by
  norm_num [certifiedThreeSubtree1602, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1603 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (221303504446) (32609249329))) (.leaf 256 .earlyPair (.coupled (222212130537) (32526268100)))) (.split (.leaf 256 .earlyPair (.coupled (222372802006) (32455431785))) (.leaf 256 .earlyPair (.coupled (222709028116) (32334360609))))
theorem certifiedThreeSubtree1603_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1603 ⟨197568495616, 206158430208, 223338299392, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1603_supported : certifiedThreeSubtree1603.supported := by
  norm_num [certifiedThreeSubtree1603, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1604 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219996949399) (32877786379))) (.leaf 512 .earlyPair (.coupled (220423370361) (32781378627)))) (.split (.leaf 256 .earlyPair (.coupled (221093509061) (32740605378))) (.leaf 256 .earlyPair (.coupled (221511660804) (32640515801))))
theorem certifiedThreeSubtree1604_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1604 ⟨171798691840, 180388626432, 240518168576, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1604_supported : certifiedThreeSubtree1604.supported := by
  norm_num [certifiedThreeSubtree1604, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1605 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220832123990) (32680016411))) (.leaf 256 .earlyPair (.coupled (221788834496) (32610848145)))) (.split (.leaf 256 .earlyPair (.coupled (221912634991) (32535695124))) (.leaf 256 .earlyPair (.coupled (222297112451) (32426400095))))
theorem certifiedThreeSubtree1605_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1605 ⟨180388626432, 188978561024, 240518168576, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1605_supported : certifiedThreeSubtree1605.supported := by
  norm_num [certifiedThreeSubtree1605, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1606 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (221615984638) (32563047224))) (.leaf 256 .earlyPair (.coupled (222026380926) (32460200152)))) (.split (.leaf 256 .earlyPair (.coupled (222129862012) (32384352491))) (.leaf 256 .earlyPair (.coupled (222532860620) (32278891943))))) (.split (.split (.leaf 256 .earlyPair (.coupled (222420043516) (32352813384))) (.leaf 256 .earlyPair (.coupled (222797626604) (32241132111)))) (.split (.leaf 128 .earlyPair (.coupled (224045379888) (32240256574))) (.leaf 128 .earlyPair (.coupled (224960011183) (32234938101)))))
theorem certifiedThreeSubtree1606_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1606 ⟨171798691840, 188978561024, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1606_supported : certifiedThreeSubtree1606.supported := by
  norm_num [certifiedThreeSubtree1606, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1607 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (222164270356) (32499661874))) (.leaf 256 .earlyPair (.coupled (222524061829) (32384302344)))) (.split (.leaf 256 .earlyPair (.coupled (222665732260) (32312871901))) (.leaf 256 .earlyPair (.coupled (223019094842) (32195337263))))) (.split (.split (.leaf 256 .earlyPair (.coupled (222868795875) (32264992677))) (.leaf 256 .earlyPair (.coupled (223199024405) (32141942936)))) (.split (.leaf 256 .earlyPair (.coupled (223357764763) (32074009539))) (.leaf 128 .earlyPair (.coupled (225367928060) (32126212209)))))
theorem certifiedThreeSubtree1607_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1607 ⟨188978561024, 206158430208, 240518168576, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1607_supported : certifiedThreeSubtree1607.supported := by
  norm_num [certifiedThreeSubtree1607, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1608 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (223159744681) (32125386751))) (.leaf 128 .earlyPair (.coupled (225184461026) (32184247019)))) (.leaf 256 .earlyPair (.coupled (224844214715) (32056062043)))) (.split (.leaf 256 .earlyPair (.coupled (225025622158) (31997056230))) (.leaf 256 .earlyPair (.coupled (225496434820) (31801633214))))
theorem certifiedThreeSubtree1608_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1608 ⟨188978561024, 206158430208, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1608_supported : certifiedThreeSubtree1608.supported := by
  norm_num [certifiedThreeSubtree1608, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1609 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285707243582) (71043386907))
theorem certifiedThreeSubtree1609_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1609 ⟨206158430208, 206695301120, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1609_supported : certifiedThreeSubtree1609.supported := by
  norm_num [certifiedThreeSubtree1609, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1610 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285764174859) (71051501867))
theorem certifiedThreeSubtree1610_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1610 ⟨206695301120, 207232172032, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1610_supported : certifiedThreeSubtree1610.supported := by
  norm_num [certifiedThreeSubtree1610, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1611 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214460698735) (33929960193))
theorem certifiedThreeSubtree1611_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1611 ⟨206158430208, 206695301120, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1611_supported : certifiedThreeSubtree1611.supported := by
  norm_num [certifiedThreeSubtree1611, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1612 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214512322994) (33918889597))
theorem certifiedThreeSubtree1612_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1612 ⟨206695301120, 207232172032, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1612_supported : certifiedThreeSubtree1612.supported := by
  norm_num [certifiedThreeSubtree1612, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1613 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214490316244) (33929551927))
theorem certifiedThreeSubtree1613_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1613 ⟨207232172032, 207769042944, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1613_supported : certifiedThreeSubtree1613.supported := by
  norm_num [certifiedThreeSubtree1613, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1614 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214541487398) (33918352509))
theorem certifiedThreeSubtree1614_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1614 ⟨207769042944, 208305913856, 137438953472, 138512695296⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1614_supported : certifiedThreeSubtree1614.supported := by
  norm_num [certifiedThreeSubtree1614, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1615 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214707385456) (33918222726))) (.leaf 1024 .earlyPair (.coupled (214829863821) (33922540778)))
theorem certifiedThreeSubtree1615_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1615 ⟨207232172032, 208305913856, 138512695296, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1615_supported : certifiedThreeSubtree1615.supported := by
  norm_num [certifiedThreeSubtree1615, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1616 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214534191229) (33908221575))
theorem certifiedThreeSubtree1616_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1616 ⟨206158430208, 206695301120, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1616_supported : certifiedThreeSubtree1616.supported := by
  norm_num [certifiedThreeSubtree1616, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1617 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214800743803) (33923191790))
theorem certifiedThreeSubtree1617_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1617 ⟨206695301120, 207232172032, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1617_supported : certifiedThreeSubtree1617.supported := by
  norm_num [certifiedThreeSubtree1617, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1618 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214751236121) (33896958704))) (.leaf 1024 .earlyPair (.coupled (214873894313) (33901321158)))
theorem certifiedThreeSubtree1618_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1618 ⟨206158430208, 207232172032, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1618_supported : certifiedThreeSubtree1618.supported := by
  norm_num [certifiedThreeSubtree1618, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1619 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214780531126) (33896346021))) (.leaf 1024 .earlyPair (.coupled (214902848662) (33900583410)))
theorem certifiedThreeSubtree1619_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1619 ⟨207232172032, 208305913856, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1619_supported : certifiedThreeSubtree1619.supported := by
  norm_num [certifiedThreeSubtree1619, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
