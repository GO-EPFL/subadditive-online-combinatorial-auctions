import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1723 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217576888130) (33386864744))) (.leaf 512 .earlyPair (.coupled (217713763199) (33340880762)))
theorem certifiedThreeSubtree1723_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1723 ⟨208305913856, 210453397504, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1723_supported : certifiedThreeSubtree1723.supported := by
  norm_num [certifiedThreeSubtree1723, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1724 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217199423188) (33406409797))) (.leaf 512 .earlyPair (.coupled (217622280450) (33379745648)))
theorem certifiedThreeSubtree1724_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1724 ⟨210453397504, 212600881152, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1724_supported : certifiedThreeSubtree1724.supported := by
  norm_num [certifiedThreeSubtree1724, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1725 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (217576381743) (33383173733))
theorem certifiedThreeSubtree1725_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1725 ⟨212600881152, 214748364800, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1725_supported : certifiedThreeSubtree1725.supported := by
  norm_num [certifiedThreeSubtree1725, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1726 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217670081648) (33344542528))) (.leaf 1024 .earlyPair (.coupled (217846880500) (33289650963)))
theorem certifiedThreeSubtree1726_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1726 ⟨210453397504, 214748364800, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1726_supported : certifiedThreeSubtree1726.supported := by
  norm_num [certifiedThreeSubtree1726, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1727 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217009565259) (33484371003))) (.leaf 1024 .earlyPair (.coupled (217146540454) (33437836569)))
theorem certifiedThreeSubtree1727_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1727 ⟨214748364800, 216895848448, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1727_supported : certifiedThreeSubtree1727.supported := by
  norm_num [certifiedThreeSubtree1727, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1728 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217471107486) (33448979816))) (.leaf 512 .earlyPair (.coupled (217606982940) (33402019632)))
theorem certifiedThreeSubtree1728_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1728 ⟨216895848448, 219043332096, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1728_supported : certifiedThreeSubtree1728.supported := by
  norm_num [certifiedThreeSubtree1728, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1729 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217480501063) (33421727748))) (.leaf 1024 .earlyPair (.coupled (217652998817) (33365857478)))
theorem certifiedThreeSubtree1729_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1729 ⟨214748364800, 219043332096, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1729_supported : certifiedThreeSubtree1729.supported := by
  norm_num [certifiedThreeSubtree1729, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1730 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217552824703) (33403848325))) (.leaf 1024 .earlyPair (.coupled (217719170455) (33346359651)))
theorem certifiedThreeSubtree1730_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1730 ⟨219043332096, 223338299392, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1730_supported : certifiedThreeSubtree1730.supported := by
  norm_num [certifiedThreeSubtree1730, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1731 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (218107433805) (33327743985))) (.leaf 512 .earlyPair (.coupled (218271895460) (33269451605)))
theorem certifiedThreeSubtree1731_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1731 ⟨219043332096, 223338299392, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1731_supported : certifiedThreeSubtree1731.supported := by
  norm_num [certifiedThreeSubtree1731, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1732 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217751023197) (33327791980))) (.leaf 512 .earlyPair (.coupled (218207414162) (33290179816)))
theorem certifiedThreeSubtree1732_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1732 ⟨214748364800, 219043332096, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1732_supported : certifiedThreeSubtree1732.supported := by
  norm_num [certifiedThreeSubtree1732, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1733 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (218305240912) (33252542115))) (.leaf 512 .earlyPair (.coupled (218473909139) (33195196575)))
theorem certifiedThreeSubtree1733_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1733 ⟨214748364800, 219043332096, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1733_supported : certifiedThreeSubtree1733.supported := by
  norm_num [certifiedThreeSubtree1733, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1734 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218373972712) (33232360096))) (.leaf 512 .earlyPair (.coupled (218536619050) (33173457802)))) (.leaf 1024 .earlyPair (.coupled (218958115251) (33188334864)))
theorem certifiedThreeSubtree1734_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1734 ⟨219043332096, 223338299392, 163208757248, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1734_supported : certifiedThreeSubtree1734.supported := by
  norm_num [certifiedThreeSubtree1734, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1735 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216604091096) (33639371449))) (.leaf 1024 .earlyPair (.coupled (216741043430) (33592000229)))
theorem certifiedThreeSubtree1735_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1735 ⟨223338299392, 225485783040, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1735_supported : certifiedThreeSubtree1735.supported := by
  norm_num [certifiedThreeSubtree1735, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1736 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (216825557018) (33603787265))
theorem certifiedThreeSubtree1736_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1736 ⟨225485783040, 227633266688, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1736_supported : certifiedThreeSubtree1736.supported := by
  norm_num [certifiedThreeSubtree1736, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1737 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216877504564) (33544564131))) (.leaf 512 .earlyPair (.coupled (217300148158) (33516224651)))
theorem certifiedThreeSubtree1737_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1737 ⟨223338299392, 225485783040, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1737_supported : certifiedThreeSubtree1737.supported := by
  norm_num [certifiedThreeSubtree1737, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1738 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (217239571331) (33517381218))
theorem certifiedThreeSubtree1738_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1738 ⟨225485783040, 227633266688, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1738_supported : certifiedThreeSubtree1738.supported := by
  norm_num [certifiedThreeSubtree1738, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1739 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217130963877) (33555081580))) (.leaf 1024 .earlyPair (.coupled (217289004197) (33495690437)))
theorem certifiedThreeSubtree1739_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1739 ⟨227633266688, 231928233984, 137438953472, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1739_supported : certifiedThreeSubtree1739.supported := by
  norm_num [certifiedThreeSubtree1739, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1740 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217399670124) (33458463568))) (.leaf 512 .earlyPair (.coupled (217842506151) (33417112436)))
theorem certifiedThreeSubtree1740_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1740 ⟨227633266688, 231928233984, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1740_supported : certifiedThreeSubtree1740.supported := by
  norm_num [certifiedThreeSubtree1740, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1741 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217346094561) (33479609399))) (.leaf 1024 .earlyPair (.coupled (217508263598) (33421166631)))
theorem certifiedThreeSubtree1741_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1741 ⟨223338299392, 227633266688, 146028888064, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1741_supported : certifiedThreeSubtree1741.supported := by
  norm_num [certifiedThreeSubtree1741, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1742 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217614769009) (33383798890))) (.leaf 512 .earlyPair (.coupled (218061384826) (33343421591)))
theorem certifiedThreeSubtree1742_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1742 ⟨223338299392, 227633266688, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1742_supported : certifiedThreeSubtree1742.supported := by
  norm_num [certifiedThreeSubtree1742, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
