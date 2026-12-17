import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree788 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213765338976) (33652768653))) (.leaf 1024 .bestConstant (.coupled (213926193741) (33617596860)))
theorem certifiedThreeSubtree788_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree788 ⟨154618822656, 156766306304, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree788_supported : certifiedThreeSubtree788.supported := by
  norm_num [certifiedThreeSubtree788, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree789 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (214057536582) (33631848045))) (.leaf 1024 .bestConstant (.coupled (214216610364) (33595984020)))
theorem certifiedThreeSubtree789_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree789 ⟨156766306304, 158913789952, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree789_supported : certifiedThreeSubtree789.supported := by
  norm_num [certifiedThreeSubtree789, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree790 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (213964928323) (33651024239))) (.leaf 512 .earlyPair (.coupled (214241532662) (33670223805)))) (.leaf 1024 .earlyPair (.coupled (214185064026) (33645184785)))
theorem certifiedThreeSubtree790_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree790 ⟨158913789952, 161061273600, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree790_supported : certifiedThreeSubtree790.supported := by
  norm_num [certifiedThreeSubtree790, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree791 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (214250111841) (33628151131))) (.leaf 512 .earlyPair (.coupled (214523902373) (33646266369)))) (.leaf 1024 .earlyPair (.coupled (214466071676) (33620812066)))
theorem certifiedThreeSubtree791_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree791 ⟨161061273600, 163208757248, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree791_supported : certifiedThreeSubtree791.supported := by
  norm_num [certifiedThreeSubtree791, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree792 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214343211521) (33608842920))) (.leaf 1024 .earlyPair (.coupled (214500559125) (33572310553)))
theorem certifiedThreeSubtree792_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree792 ⟨158913789952, 161061273600, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree792_supported : certifiedThreeSubtree792.supported := by
  norm_num [certifiedThreeSubtree792, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree793 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214622525280) (33583816152))) (.leaf 1024 .earlyPair (.coupled (214778199558) (33546638445)))
theorem certifiedThreeSubtree793_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree793 ⟨161061273600, 163208757248, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree793_supported : certifiedThreeSubtree793.supported := by
  norm_num [certifiedThreeSubtree793, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree794 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213609808706) (33726491007))) (.leaf 1024 .earlyPair (.coupled (213750311461) (33714729239)))
theorem certifiedThreeSubtree794_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree794 ⟨163208757248, 165356240896, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree794_supported : certifiedThreeSubtree794.supported := by
  norm_num [certifiedThreeSubtree794, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree795 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213769348593) (33690252994))) (.leaf 1024 .earlyPair (.coupled (213908985216) (33678156329)))
theorem certifiedThreeSubtree795_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree795 ⟨163208757248, 165356240896, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree795_supported : certifiedThreeSubtree795.supported := by
  norm_num [certifiedThreeSubtree795, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree796 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213889222531) (33702458345))) (.leaf 1024 .earlyPair (.coupled (214026561523) (33689686040)))
theorem certifiedThreeSubtree796_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree796 ⟨165356240896, 167503724544, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree796_supported : certifiedThreeSubtree796.supported := by
  norm_num [certifiedThreeSubtree796, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree797 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214047043496) (33665556370))) (.leaf 1024 .earlyPair (.coupled (214183542850) (33652460691)))
theorem certifiedThreeSubtree797_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree797 ⟨165356240896, 167503724544, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree797_supported : certifiedThreeSubtree797.supported := by
  norm_num [certifiedThreeSubtree797, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree798 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213928082411) (33653820571))) (.leaf 512 .earlyPair (.coupled (214486832068) (33694765502)))
theorem certifiedThreeSubtree798_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree798 ⟨163208757248, 165356240896, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree798_supported : certifiedThreeSubtree798.supported := by
  norm_num [certifiedThreeSubtree798, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree799 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (214371886297) (33640157188))) (.leaf 512 .earlyPair (.coupled (214643789430) (33657627301)))
theorem certifiedThreeSubtree799_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree799 ⟨163208757248, 165356240896, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree799_supported : certifiedThreeSubtree799.supported := by
  norm_num [certifiedThreeSubtree799, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree800 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (214489972309) (33651286395))) (.leaf 512 .earlyPair (.coupled (214760024569) (33668122120)))) (.leaf 1024 .earlyPair (.coupled (214700781188) (33642142073)))
theorem certifiedThreeSubtree800_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree800 ⟨165356240896, 167503724544, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree800_supported : certifiedThreeSubtree800.supported := by
  norm_num [certifiedThreeSubtree800, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree801 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214162347780) (33676419888))) (.leaf 1024 .earlyPair (.coupled (214296600185) (33662667321)))
theorem certifiedThreeSubtree801_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree801 ⟨167503724544, 169651208192, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree801_supported : certifiedThreeSubtree801.supported := by
  norm_num [certifiedThreeSubtree801, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree802 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (214604421934) (33661553659))) (.leaf 512 .earlyPair (.coupled (214872658899) (33677765464)))
theorem certifiedThreeSubtree802_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree802 ⟨167503724544, 169651208192, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree802_supported : certifiedThreeSubtree802.supported := by
  norm_num [certifiedThreeSubtree802, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree803 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214624469962) (33687472373))
theorem certifiedThreeSubtree803_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree803 ⟨169651208192, 171798691840, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree803_supported : certifiedThreeSubtree803.supported := by
  norm_num [certifiedThreeSubtree803, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree804 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (214869706647) (33632713864))) (.leaf 512 .earlyPair (.coupled (215135362158) (33647922348)))
theorem certifiedThreeSubtree804_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree804 ⟨169651208192, 171798691840, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree804_supported : certifiedThreeSubtree804.supported := by
  norm_num [certifiedThreeSubtree804, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
