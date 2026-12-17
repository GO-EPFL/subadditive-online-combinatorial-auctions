import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1563 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215716087746) (33441851561))) (.leaf 1024 .earlyPair (.coupled (215975654093) (33409921404)))
theorem certifiedThreeSubtree1563_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1563 ⟨163208757248, 167503724544, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1563_supported : certifiedThreeSubtree1563.supported := by
  norm_num [certifiedThreeSubtree1563, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1564 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215932516357) (33455648809))) (.leaf 1024 .earlyPair (.coupled (216183694141) (33421344917)))
theorem certifiedThreeSubtree1564_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1564 ⟨167503724544, 171798691840, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1564_supported : certifiedThreeSubtree1564.supported := by
  norm_num [certifiedThreeSubtree1564, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1565 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216514169608) (33397858718))) (.leaf 512 .earlyPair (.coupled (216762440464) (33362262650)))
theorem certifiedThreeSubtree1565_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1565 ⟨167503724544, 171798691840, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1565_supported : certifiedThreeSubtree1565.supported := by
  norm_num [certifiedThreeSubtree1565, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1566 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216300703156) (33385950982))) (.leaf 512 .earlyPair (.coupled (216557250801) (33352676519)))) (.split (.leaf 512 .earlyPair (.coupled (216597686712) (33307374195))) (.leaf 512 .earlyPair (.coupled (216851363868) (33273013879))))
theorem certifiedThreeSubtree1566_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1566 ⟨163208757248, 167503724544, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1566_supported : certifiedThreeSubtree1566.supported := by
  norm_num [certifiedThreeSubtree1566, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1567 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216808212216) (33317696518))) (.leaf 512 .earlyPair (.coupled (217053715955) (33281060552)))) (.split (.leaf 512 .earlyPair (.coupled (217099540629) (33236985244))) (.leaf 512 .earlyPair (.coupled (217342342644) (33199336603))))
theorem certifiedThreeSubtree1567_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1567 ⟨167503724544, 171798691840, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1567_supported : certifiedThreeSubtree1567.supported := by
  norm_num [certifiedThreeSubtree1567, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1568 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (215831587363) (33352561461))) (.leaf 512 .bestConstant (.coupled (216105447324) (33324177240)))) (.split (.leaf 512 .bestConstant (.coupled (216134828628) (33277333943))) (.leaf 512 .bestConstant (.coupled (216405596870) (33247765875))))
theorem certifiedThreeSubtree1568_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1568 ⟨154618822656, 158913789952, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1568_supported : certifiedThreeSubtree1568.supported := by
  norm_num [certifiedThreeSubtree1568, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1569 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (216373353783) (33293955233))) (.leaf 512 .earlyPair (.coupled (216635448169) (33261949613)))) (.split (.leaf 256 .bestConstant (.coupled (217238604081) (33259849283))) (.leaf 256 .earlyPair (.coupled (217763111875) (33284884098))))
theorem certifiedThreeSubtree1569_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1569 ⟨158913789952, 163208757248, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1569_supported : certifiedThreeSubtree1569.supported := by
  norm_num [certifiedThreeSubtree1569, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1570 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (217003051656) (33245436514))) (.leaf 256 .bestConstant (.coupled (217534470084) (33272747608)))) (.leaf 512 .bestConstant (.coupled (217403265561) (33218167818)))) (.split (.leaf 512 .bestConstant (.coupled (217629672862) (33229453531))) (.leaf 512 .bestConstant (.coupled (217918565784) (33149154422))))
theorem certifiedThreeSubtree1570_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1570 ⟨154618822656, 163208757248, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1570_supported : certifiedThreeSubtree1570.supported := by
  norm_num [certifiedThreeSubtree1570, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1571 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216891866902) (33228212672))) (.leaf 256 .earlyPair (.coupled (217977964639) (33293964096)))) (.split (.leaf 256 .earlyPair (.coupled (217751097230) (33191037946))) (.leaf 256 .earlyPair (.coupled (218266170090) (33212515311))))
theorem certifiedThreeSubtree1571_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1571 ⟨163208757248, 167503724544, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1571_supported : certifiedThreeSubtree1571.supported := by
  norm_num [certifiedThreeSubtree1571, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1572 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (217956169069) (33197786161))) (.leaf 256 .earlyPair (.coupled (218464938770) (33217171438)))) (.leaf 512 .earlyPair (.coupled (218325417060) (33159850802)))
theorem certifiedThreeSubtree1572_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1572 ⟨167503724544, 171798691840, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1572_supported : certifiedThreeSubtree1572.supported := by
  norm_num [certifiedThreeSubtree1572, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1573 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218128598834) (33155934163))) (.leaf 512 .earlyPair (.coupled (218412195631) (33073649337)))) (.split (.leaf 512 .earlyPair (.coupled (218606512988) (33076157401))) (.leaf 512 .earlyPair (.coupled (218885123190) (32992020899))))
theorem certifiedThreeSubtree1573_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1573 ⟨163208757248, 171798691840, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1573_supported : certifiedThreeSubtree1573.supported := by
  norm_num [certifiedThreeSubtree1573, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1574 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (215281543428) (33291391903))) (.leaf 256 .bestConstant (.coupled (215850701743) (33332028024)))) (.leaf 512 .bestConstant (.coupled (215734824180) (33282450346)))) (.split (.leaf 512 .bestConstant (.coupled (216026937016) (33310576665))) (.leaf 512 .bestConstant (.coupled (216334070937) (33238240512))))
theorem certifiedThreeSubtree1574_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1574 ⟨137438953472, 146028888064, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1574_supported : certifiedThreeSubtree1574.supported := by
  norm_num [certifiedThreeSubtree1574, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1575 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (216045490736) (33211991184))) (.leaf 256 .bestConstant (.coupled (216919337337) (33186178391)))) (.split (.leaf 512 .bestConstant (.coupled (216638035329) (33165182244))) (.leaf 256 .bestConstant (.coupled (217504961351) (33135862047))))
theorem certifiedThreeSubtree1575_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1575 ⟨137438953472, 146028888064, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1575_supported : certifiedThreeSubtree1575.supported := by
  norm_num [certifiedThreeSubtree1575, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1576 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (216607175501) (33260967735))) (.leaf 512 .bestConstant (.coupled (216907858344) (33186142537)))) (.split (.leaf 512 .bestConstant (.coupled (217162794252) (33203766682))) (.leaf 512 .bestConstant (.coupled (217457414319) (33126620016))))
theorem certifiedThreeSubtree1576_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1576 ⟨146028888064, 154618822656, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1576_supported : certifiedThreeSubtree1576.supported := by
  norm_num [certifiedThreeSubtree1576, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1577 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.coupled (217771704056) (33154534096))) (.leaf 256 .bestConstant (.coupled (218065968329) (33078035436)))) (.split (.leaf 256 .bestConstant (.coupled (218315027650) (33091827505))) (.leaf 256 .bestConstant (.coupled (218603527827) (33013136767))))
theorem certifiedThreeSubtree1577_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1577 ⟨146028888064, 154618822656, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1577_supported : certifiedThreeSubtree1577.supported := by
  norm_num [certifiedThreeSubtree1577, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1578 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (217070317366) (33142396376))) (.leaf 512 .bestConstant (.coupled (217644464283) (33087864998)))) (.split (.leaf 256 .bestConstant (.coupled (218228047230) (33037472660))) (.leaf 256 .bestConstant (.coupled (218789858163) (32977398548))))
theorem certifiedThreeSubtree1578_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1578 ⟨137438953472, 146028888064, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1578_supported : certifiedThreeSubtree1578.supported := by
  norm_num [certifiedThreeSubtree1578, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1579 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (218194718025) (33026101398))) (.leaf 512 .bestConstant (.coupled (218722198765) (32957524236)))) (.split (.leaf 256 .bestConstant (.coupled (219328533576) (32910432377))) (.leaf 256 .bestConstant (.coupled (219845142294) (32836970476))))
theorem certifiedThreeSubtree1579_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1579 ⟨146028888064, 154618822656, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1579_supported : certifiedThreeSubtree1579.supported := by
  norm_num [certifiedThreeSubtree1579, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1580 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (217694962427) (33139416369))) (.leaf 256 .bestConstant (.coupled (218549886357) (33102527954)))) (.split (.leaf 512 .bestConstant (.coupled (218204768472) (33068329357))) (.leaf 256 .bestConstant (.coupled (219054072255) (33028546870))))
theorem certifiedThreeSubtree1580_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1580 ⟨154618822656, 163208757248, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1580_supported : certifiedThreeSubtree1580.supported := by
  norm_num [certifiedThreeSubtree1580, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1581 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (218668589324) (33046157856))) (.leaf 512 .bestConstant (.coupled (219163451834) (32968774335)))
theorem certifiedThreeSubtree1581_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1581 ⟨154618822656, 163208757248, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1581_supported : certifiedThreeSubtree1581.supported := by
  norm_num [certifiedThreeSubtree1581, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
