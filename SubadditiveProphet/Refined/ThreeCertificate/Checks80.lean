import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1438 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214576875106) (33758629263))
theorem certifiedThreeSubtree1438_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1438 ⟨182536110080, 183609851904, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1438_supported : certifiedThreeSubtree1438.supported := by
  norm_num [certifiedThreeSubtree1438, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1439 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214697043926) (33740910571))
theorem certifiedThreeSubtree1439_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1439 ⟨183609851904, 184683593728, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1439_supported : certifiedThreeSubtree1439.supported := by
  norm_num [certifiedThreeSubtree1439, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1440 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214871218128) (33729240337))) (.leaf 1024 .earlyPair (.coupled (214990643936) (33711193962)))
theorem certifiedThreeSubtree1440_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1440 ⟨182536110080, 184683593728, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1440_supported : certifiedThreeSubtree1440.supported := by
  norm_num [certifiedThreeSubtree1440, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1441 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214780152000) (33724087770))) (.leaf 1024 .earlyPair (.coupled (214901604870) (33706623907)))
theorem certifiedThreeSubtree1441_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1441 ⟨180388626432, 182536110080, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1441_supported : certifiedThreeSubtree1441.supported := by
  norm_num [certifiedThreeSubtree1441, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1442 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214931377555) (33683979851))) (.leaf 1024 .earlyPair (.coupled (215052101348) (33666241694)))
theorem certifiedThreeSubtree1442_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1442 ⟨180388626432, 182536110080, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1442_supported : certifiedThreeSubtree1442.supported := by
  norm_num [certifiedThreeSubtree1442, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1443 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215021678263) (33688731471))) (.leaf 1024 .earlyPair (.coupled (215140388096) (33670416676)))
theorem certifiedThreeSubtree1443_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1443 ⟨182536110080, 184683593728, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1443_supported : certifiedThreeSubtree1443.supported := by
  norm_num [certifiedThreeSubtree1443, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1444 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215171456589) (33648079704))) (.leaf 1024 .earlyPair (.coupled (215289458902) (33629500068)))
theorem certifiedThreeSubtree1444_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1444 ⟨182536110080, 184683593728, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1444_supported : certifiedThreeSubtree1444.supported := by
  norm_num [certifiedThreeSubtree1444, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1445 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214959001320) (33733629434))) (.leaf 1024 .earlyPair (.coupled (215076428390) (33715010225)))
theorem certifiedThreeSubtree1445_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1445 ⟨184683593728, 186831077376, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1445_supported : certifiedThreeSubtree1445.supported := by
  norm_num [certifiedThreeSubtree1445, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1446 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215108711034) (33692726785))) (.leaf 1024 .earlyPair (.coupled (215225434904) (33673844936)))
theorem certifiedThreeSubtree1446_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1446 ⟨184683593728, 186831077376, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1446_supported : certifiedThreeSubtree1446.supported := by
  norm_num [certifiedThreeSubtree1446, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1447 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215192517003) (33695977843))) (.leaf 1024 .earlyPair (.coupled (215307282332) (33676538244)))
theorem certifiedThreeSubtree1447_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1447 ⟨186831077376, 188978561024, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1447_supported : certifiedThreeSubtree1447.supported := by
  norm_num [certifiedThreeSubtree1447, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1448 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215340830811) (33654554429))) (.leaf 1024 .earlyPair (.coupled (215454913655) (33634861246)))
theorem certifiedThreeSubtree1448_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1448 ⟨186831077376, 188978561024, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1448_supported : certifiedThreeSubtree1448.supported := by
  norm_num [certifiedThreeSubtree1448, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1449 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215257749842) (33651685755))) (.leaf 1024 .earlyPair (.coupled (215373778920) (33632544707)))
theorem certifiedThreeSubtree1449_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1449 ⟨184683593728, 186831077376, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1449_supported : certifiedThreeSubtree1449.supported := by
  norm_num [certifiedThreeSubtree1449, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1450 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215406123770) (33610508880))) (.leaf 512 .earlyPair (.coupled (215945597392) (33642814783)))
theorem certifiedThreeSubtree1450_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1450 ⟨184683593728, 186831077376, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1450_supported : certifiedThreeSubtree1450.supported := by
  norm_num [certifiedThreeSubtree1450, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1451 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215488490271) (33612999572))) (.leaf 512 .earlyPair (.coupled (216026502375) (33644651891)))
theorem certifiedThreeSubtree1451_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1451 ⟨186831077376, 188978561024, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1451_supported : certifiedThreeSubtree1451.supported := by
  norm_num [certifiedThreeSubtree1451, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1452 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (215921418225) (33592530876))) (.leaf 512 .earlyPair (.coupled (216172725838) (33602542454)))
theorem certifiedThreeSubtree1452_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1452 ⟨186831077376, 188978561024, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1452_supported : certifiedThreeSubtree1452.supported := by
  norm_num [certifiedThreeSubtree1452, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1453 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215081910169) (33643724419))) (.leaf 1024 .earlyPair (.coupled (215201913541) (33625715648)))
theorem certifiedThreeSubtree1453_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1453 ⟨180388626432, 182536110080, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1453_supported : certifiedThreeSubtree1453.supported := by
  norm_num [certifiedThreeSubtree1453, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1454 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (215517651839) (33625007053))) (.leaf 512 .earlyPair (.coupled (215774242442) (33636966773)))
theorem certifiedThreeSubtree1454_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1454 ⟨180388626432, 182536110080, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1454_supported : certifiedThreeSubtree1454.supported := by
  norm_num [certifiedThreeSubtree1454, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
