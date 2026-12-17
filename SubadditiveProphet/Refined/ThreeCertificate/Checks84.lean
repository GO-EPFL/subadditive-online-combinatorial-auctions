import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1508 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217638638360) (33291357934))) (.leaf 512 .earlyPair (.coupled (218117950516) (33260498761)))
theorem certifiedThreeSubtree1508_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1508 ⟨197568495616, 201863462912, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1508_supported : certifiedThreeSubtree1508.supported := by
  norm_num [certifiedThreeSubtree1508, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1509 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217750305950) (33280374931))) (.leaf 512 .earlyPair (.coupled (218223137080) (33247543726)))
theorem certifiedThreeSubtree1509_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1509 ⟨201863462912, 206158430208, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1509_supported : certifiedThreeSubtree1509.supported := by
  norm_num [certifiedThreeSubtree1509, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1510 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (218307767688) (33208617965))) (.leaf 512 .earlyPair (.coupled (218493308718) (33155519985)))
theorem certifiedThreeSubtree1510_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1510 ⟨201863462912, 206158430208, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1510_supported : certifiedThreeSubtree1510.supported := by
  norm_num [certifiedThreeSubtree1510, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1511 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217099794896) (33393121058))) (.leaf 1024 .earlyPair (.coupled (217310047023) (33347210345)))
theorem certifiedThreeSubtree1511_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1511 ⟨188978561024, 193273528320, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1511_supported : certifiedThreeSubtree1511.supported := by
  norm_num [certifiedThreeSubtree1511, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1512 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217380992871) (33306001796))) (.leaf 512 .earlyPair (.coupled (217873781701) (33279270710)))
theorem certifiedThreeSubtree1512_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1512 ⟨188978561024, 193273528320, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1512_supported : certifiedThreeSubtree1512.supported := by
  norm_num [certifiedThreeSubtree1512, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1513 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217515619540) (33299924398))) (.leaf 512 .earlyPair (.coupled (218001581448) (33271097746)))
theorem certifiedThreeSubtree1513_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1513 ⟨193273528320, 197568495616, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1513_supported : certifiedThreeSubtree1513.supported := by
  norm_num [certifiedThreeSubtree1513, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1514 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (218077065342) (33230980561))) (.leaf 512 .earlyPair (.coupled (218275835317) (33181384815)))
theorem certifiedThreeSubtree1514_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1514 ⟨193273528320, 197568495616, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1514_supported : certifiedThreeSubtree1514.supported := by
  norm_num [certifiedThreeSubtree1514, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1515 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217944565523) (33238536048))) (.leaf 512 .earlyPair (.coupled (218150199618) (33190774977)))) (.split (.leaf 512 .earlyPair (.coupled (218220962274) (33150479678))) (.leaf 512 .earlyPair (.coupled (218424390018) (33101926038))))
theorem certifiedThreeSubtree1515_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1515 ⟨188978561024, 193273528320, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1515_supported : certifiedThreeSubtree1515.supported := by
  norm_num [certifiedThreeSubtree1515, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1516 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218351289637) (33141699153))) (.leaf 512 .earlyPair (.coupled (218547929271) (33091345208)))) (.split (.leaf 512 .earlyPair (.coupled (218623337416) (33052085344))) (.leaf 256 .earlyPair (.coupled (219665509881) (33098008586))))
theorem certifiedThreeSubtree1516_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1516 ⟨193273528320, 197568495616, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1516_supported : certifiedThreeSubtree1516.supported := by
  norm_num [certifiedThreeSubtree1516, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1517 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218198048555) (33220984302))) (.leaf 512 .earlyPair (.coupled (218390123467) (33169610371)))) (.split (.leaf 512 .earlyPair (.coupled (218470184226) (33130519828))) (.leaf 512 .earlyPair (.coupled (218660201817) (33078420775))))
theorem certifiedThreeSubtree1517_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1517 ⟨197568495616, 201863462912, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1517_supported : certifiedThreeSubtree1517.supported := by
  norm_num [certifiedThreeSubtree1517, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1518 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218577894913) (33117010862))) (.leaf 512 .earlyPair (.coupled (218761448727) (33063219641)))) (.split (.leaf 512 .earlyPair (.coupled (218845974857) (33025121792))) (.leaf 256 .earlyPair (.coupled (219879199324) (33066915240))))
theorem certifiedThreeSubtree1518_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1518 ⟨201863462912, 206158430208, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1518_supported : certifiedThreeSubtree1518.supported := by
  norm_num [certifiedThreeSubtree1518, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1519 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (219075200793) (33095113653))) (.split (.leaf 256 .earlyPair (.coupled (219576853931) (32986840753))) (.leaf 256 .earlyPair (.coupled (220043370854) (32991181228))))
theorem certifiedThreeSubtree1519_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1519 ⟨197568495616, 201863462912, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1519_supported : certifiedThreeSubtree1519.supported := by
  norm_num [certifiedThreeSubtree1519, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1520 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (219681000427) (32970708591))) (.leaf 256 .earlyPair (.coupled (220142938008) (32973457458)))) (.leaf 512 .earlyPair (.coupled (219988174254) (32911241142)))
theorem certifiedThreeSubtree1520_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1520 ⟨201863462912, 206158430208, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1520_supported : certifiedThreeSubtree1520.supported := by
  norm_num [certifiedThreeSubtree1520, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1521 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.separate (282630182939) (71160964098))) (.leaf 512 .bestConstant (.coupled (211743503176) (33670459184)))) (.split (.leaf 512 .bestConstant (.coupled (211614664603) (33611999235))) (.leaf 512 .bestConstant (.coupled (211918586230) (33641151997))))
theorem certifiedThreeSubtree1521_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1521 ⟨137438953472, 139586437120, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1521_supported : certifiedThreeSubtree1521.supported := by
  norm_num [certifiedThreeSubtree1521, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1522 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211788087432) (33638357223))) (.leaf 512 .bestConstant (.coupled (212089520433) (33666671344)))) (.leaf 1024 .bestConstant (.coupled (212044500125) (33645470033)))
theorem certifiedThreeSubtree1522_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1522 ⟨139586437120, 141733920768, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1522_supported : certifiedThreeSubtree1522.supported := by
  norm_num [certifiedThreeSubtree1522, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1523 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211874586265) (33620337553))) (.leaf 1024 .bestConstant (.coupled (212047832509) (33590533257)))
theorem certifiedThreeSubtree1523_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1523 ⟨137438953472, 139586437120, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1523_supported : certifiedThreeSubtree1523.supported := by
  norm_num [certifiedThreeSubtree1523, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1524 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212216539189) (33615062995))) (.leaf 1024 .bestConstant (.coupled (212387596726) (33584389005)))
theorem certifiedThreeSubtree1524_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1524 ⟨139586437120, 141733920768, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1524_supported : certifiedThreeSubtree1524.supported := by
  norm_num [certifiedThreeSubtree1524, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1525 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (212129736219) (33633301602))) (.leaf 512 .bestConstant (.coupled (212427630497) (33660270395)))) (.leaf 1024 .bestConstant (.coupled (212380828745) (33638490097)))
theorem certifiedThreeSubtree1525_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1525 ⟨141733920768, 143881404416, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1525_supported : certifiedThreeSubtree1525.supported := by
  norm_num [certifiedThreeSubtree1525, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1526 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (212463584497) (33625675787))) (.leaf 512 .bestConstant (.coupled (212758046845) (33651339008)))) (.leaf 1024 .bestConstant (.coupled (212709527339) (33629004642)))
theorem certifiedThreeSubtree1526_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1526 ⟨143881404416, 146028888064, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1526_supported : certifiedThreeSubtree1526.supported := by
  norm_num [certifiedThreeSubtree1526, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
