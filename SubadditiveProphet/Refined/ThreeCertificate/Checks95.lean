import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1705 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216911390932) (33523235016))) (.leaf 1024 .earlyPair (.coupled (217048363077) (33476490801)))
theorem certifiedThreeSubtree1705_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1705 ⟨216895848448, 219043332096, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1705_supported : certifiedThreeSubtree1705.supported := by
  norm_num [certifiedThreeSubtree1705, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1706 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216811076004) (33562022523))) (.leaf 1024 .earlyPair (.coupled (216948043282) (33515068921)))
theorem certifiedThreeSubtree1706_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1706 ⟨219043332096, 221190815744, 146028888064, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1706_supported : certifiedThreeSubtree1706.supported := by
  norm_num [certifiedThreeSubtree1706, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1707 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216982063873) (33506342972))) (.leaf 512 .earlyPair (.coupled (217404544482) (33478229910)))
theorem certifiedThreeSubtree1707_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1707 ⟨221190815744, 223338299392, 146028888064, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1707_supported : certifiedThreeSubtree1707.supported := by
  norm_num [certifiedThreeSubtree1707, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1708 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217084512274) (33468047755))) (.leaf 512 .earlyPair (.coupled (217506828232) (33440161843)))
theorem certifiedThreeSubtree1708_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1708 ⟨219043332096, 221190815744, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1708_supported : certifiedThreeSubtree1708.supported := by
  norm_num [certifiedThreeSubtree1708, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1709 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (217450517782) (33441765361))
theorem certifiedThreeSubtree1709_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1709 ⟨221190815744, 223338299392, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1709_supported : certifiedThreeSubtree1709.supported := by
  norm_num [certifiedThreeSubtree1709, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1710 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215950254672) (33649019370))) (.leaf 1024 .earlyPair (.coupled (216047936897) (33624739794)))
theorem certifiedThreeSubtree1710_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1710 ⟨206158430208, 208305913856, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1710_supported : certifiedThreeSubtree1710.supported := by
  norm_num [certifiedThreeSubtree1710, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1711 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216092073761) (33604348203))) (.leaf 1024 .earlyPair (.coupled (216189180570) (33579863170)))
theorem certifiedThreeSubtree1711_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1711 ⟨206158430208, 208305913856, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1711_supported : certifiedThreeSubtree1711.supported := by
  norm_num [certifiedThreeSubtree1711, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1712 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216144475947) (33600122228))) (.leaf 1024 .earlyPair (.coupled (216239883698) (33575171384)))
theorem certifiedThreeSubtree1712_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1712 ⟨208305913856, 210453397504, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1712_supported : certifiedThreeSubtree1712.supported := by
  norm_num [certifiedThreeSubtree1712, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1713 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216571605389) (33575102779))) (.leaf 512 .earlyPair (.coupled (216809361584) (33580281251)))
theorem certifiedThreeSubtree1713_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1713 ⟨208305913856, 210453397504, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1713_supported : certifiedThreeSubtree1713.supported := by
  norm_num [certifiedThreeSubtree1713, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1714 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216519724045) (33579751558))) (.leaf 512 .earlyPair (.coupled (216758729667) (33585382368)))) (.leaf 1024 .earlyPair (.coupled (216687706671) (33555386603)))
theorem certifiedThreeSubtree1714_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1714 ⟨206158430208, 208305913856, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1714_supported : certifiedThreeSubtree1714.supported := by
  norm_num [certifiedThreeSubtree1714, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1715 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216737926601) (33550141078))) (.leaf 1024 .earlyPair (.coupled (216877009094) (33504554148)))
theorem certifiedThreeSubtree1715_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1715 ⟨208305913856, 210453397504, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1715_supported : certifiedThreeSubtree1715.supported := by
  norm_num [certifiedThreeSubtree1715, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1716 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216620684768) (33569842716))) (.leaf 512 .earlyPair (.coupled (216857213151) (33574575165)))) (.leaf 1024 .earlyPair (.coupled (216785376282) (33544294701)))
theorem certifiedThreeSubtree1716_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1716 ⟨210453397504, 212600881152, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1716_supported : certifiedThreeSubtree1716.supported := by
  norm_num [certifiedThreeSubtree1716, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1717 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216830084774) (33537855996))) (.leaf 1024 .earlyPair (.coupled (216968092086) (33491680388)))
theorem certifiedThreeSubtree1717_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1717 ⟨212600881152, 214748364800, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1717_supported : certifiedThreeSubtree1717.supported := by
  norm_num [certifiedThreeSubtree1717, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1718 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216923916066) (33498410885))) (.leaf 1024 .earlyPair (.coupled (217061930275) (33452448637)))
theorem certifiedThreeSubtree1718_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1718 ⟨210453397504, 212600881152, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1718_supported : certifiedThreeSubtree1718.supported := by
  norm_num [certifiedThreeSubtree1718, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1719 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217105581868) (33445429560))) (.leaf 512 .earlyPair (.coupled (217528602874) (33418532042)))
theorem certifiedThreeSubtree1719_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1719 ⟨212600881152, 214748364800, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1719_supported : certifiedThreeSubtree1719.supported := by
  norm_num [certifiedThreeSubtree1719, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1720 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216827342270) (33510101800))) (.leaf 1024 .earlyPair (.coupled (216966435743) (33464732033)))
theorem certifiedThreeSubtree1720_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1720 ⟨206158430208, 208305913856, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1720_supported : certifiedThreeSubtree1720.supported := by
  norm_num [certifiedThreeSubtree1720, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1721 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217015557806) (33458885565))) (.leaf 1024 .earlyPair (.coupled (217153577084) (33413137153)))
theorem certifiedThreeSubtree1721_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1721 ⟨208305913856, 210453397504, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1721_supported : certifiedThreeSubtree1721.supported := by
  norm_num [certifiedThreeSubtree1721, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1722 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217104991621) (33419279128))) (.leaf 512 .earlyPair (.coupled (217528767402) (33393404686)))
theorem certifiedThreeSubtree1722_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1722 ⟨206158430208, 208305913856, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1722_supported : certifiedThreeSubtree1722.supported := by
  norm_num [certifiedThreeSubtree1722, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
