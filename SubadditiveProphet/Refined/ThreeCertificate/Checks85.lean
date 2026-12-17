import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1527 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212550722357) (33607232225))) (.leaf 1024 .bestConstant (.coupled (212719661333) (33575718889)))
theorem certifiedThreeSubtree1527_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1527 ⟨141733920768, 143881404416, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1527_supported : certifiedThreeSubtree1527.supported := by
  norm_num [certifiedThreeSubtree1527, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1528 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212877343895) (33596925627))) (.leaf 1024 .bestConstant (.coupled (213044231915) (33564602183)))
theorem certifiedThreeSubtree1528_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1528 ⟨143881404416, 146028888064, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1528_supported : certifiedThreeSubtree1528.supported := by
  norm_num [certifiedThreeSubtree1528, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1529 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212220079504) (33560454599))) (.leaf 512 .bestConstant (.coupled (212677174189) (33555019413)))
theorem certifiedThreeSubtree1529_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1529 ⟨137438953472, 139586437120, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1529_supported : certifiedThreeSubtree1529.supported := by
  norm_num [certifiedThreeSubtree1529, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1530 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212557682588) (33553452430))) (.leaf 512 .bestConstant (.coupled (213012502085) (33546892000)))
theorem certifiedThreeSubtree1530_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1530 ⟨139586437120, 141733920768, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1530_supported : certifiedThreeSubtree1530.supported := by
  norm_num [certifiedThreeSubtree1530, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1531 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212786456421) (33544700894))) (.leaf 1024 .bestConstant (.coupled (213117922853) (33535111287)))
theorem certifiedThreeSubtree1531_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1531 ⟨137438953472, 141733920768, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1531_supported : certifiedThreeSubtree1531.supported := by
  norm_num [certifiedThreeSubtree1531, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1532 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (213173347831) (33568424093))) (.leaf 512 .bestConstant (.coupled (213340274405) (33536303144)))) (.split (.leaf 512 .bestConstant (.coupled (213495762592) (33556237559))) (.leaf 512 .bestConstant (.coupled (213660691192) (33523329757))))
theorem certifiedThreeSubtree1532_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1532 ⟨141733920768, 146028888064, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1532_supported : certifiedThreeSubtree1532.supported := by
  norm_num [certifiedThreeSubtree1532, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1533 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213441961107) (33523110479))) (.leaf 1024 .bestConstant (.coupled (213758766425) (33508773442)))
theorem certifiedThreeSubtree1533_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1533 ⟨141733920768, 146028888064, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1533_supported : certifiedThreeSubtree1533.supported := by
  norm_num [certifiedThreeSubtree1533, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1534 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212864080619) (33649726148))) (.leaf 1024 .bestConstant (.coupled (213030798589) (33617092233)))
theorem certifiedThreeSubtree1534_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1534 ⟨146028888064, 148176371712, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1534_supported : certifiedThreeSubtree1534.supported := by
  norm_num [certifiedThreeSubtree1534, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1535 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213180091884) (33636237775))) (.leaf 1024 .bestConstant (.coupled (213344837745) (33602828299)))
theorem certifiedThreeSubtree1535_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1535 ⟨148176371712, 150323855360, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1535_supported : certifiedThreeSubtree1535.supported := by
  norm_num [certifiedThreeSubtree1535, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1536 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213196604132) (33584220556))) (.leaf 512 .bestConstant (.coupled (213647072290) (33575155199)))
theorem certifiedThreeSubtree1536_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1536 ⟨146028888064, 148176371712, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1536_supported : certifiedThreeSubtree1536.supported := by
  norm_num [certifiedThreeSubtree1536, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1537 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213508695632) (33569191495))) (.leaf 512 .bestConstant (.coupled (213957120006) (33559108550)))
theorem certifiedThreeSubtree1537_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1537 ⟨148176371712, 150323855360, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1537_supported : certifiedThreeSubtree1537.supported := by
  norm_num [certifiedThreeSubtree1537, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1538 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213488996834) (33620443726))) (.leaf 1024 .bestConstant (.coupled (213651832534) (33586285530)))
theorem certifiedThreeSubtree1538_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1538 ⟨150323855360, 152471339008, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1538_supported : certifiedThreeSubtree1538.supported := by
  norm_num [certifiedThreeSubtree1538, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1539 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213790978547) (33602414942))) (.leaf 1024 .bestConstant (.coupled (213951963659) (33567533942)))
theorem certifiedThreeSubtree1539_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1539 ⟨152471339008, 154618822656, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1539_supported : certifiedThreeSubtree1539.supported := by
  norm_num [certifiedThreeSubtree1539, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1540 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214099260448) (33575533535))) (.leaf 512 .bestConstant (.coupled (214260250500) (33540840219)))) (.split (.leaf 512 .bestConstant (.coupled (214397453139) (33555813636))) (.leaf 512 .bestConstant (.coupled (214556639807) (33520418115))))
theorem certifiedThreeSubtree1540_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1540 ⟨150323855360, 154618822656, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1540_supported : certifiedThreeSubtree1540.supported := by
  norm_num [certifiedThreeSubtree1540, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1541 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213744841985) (33560340810))) (.leaf 1024 .bestConstant (.coupled (214051421162) (33542984367)))
theorem certifiedThreeSubtree1541_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1541 ⟨146028888064, 150323855360, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1541_supported : certifiedThreeSubtree1541.supported := by
  norm_num [certifiedThreeSubtree1541, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1542 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214068526650) (33492172349))) (.leaf 1024 .bestConstant (.coupled (214371422652) (33473376653)))
theorem certifiedThreeSubtree1542_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1542 ⟨146028888064, 150323855360, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1542_supported : certifiedThreeSubtree1542.supported := by
  norm_num [certifiedThreeSubtree1542, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1543 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214351195666) (33523450619))) (.leaf 1024 .bestConstant (.coupled (214644337493) (33501805802)))
theorem certifiedThreeSubtree1543_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1543 ⟨150323855360, 154618822656, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1543_supported : certifiedThreeSubtree1543.supported := by
  norm_num [certifiedThreeSubtree1543, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
