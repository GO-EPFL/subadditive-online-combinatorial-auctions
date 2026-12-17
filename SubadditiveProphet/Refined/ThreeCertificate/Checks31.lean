import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree591 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282933585650) (70977724854))) (.split (.leaf 512 .earlyPair (.separate (283111498932) (70929811762))) (.leaf 512 .earlyPair (.separate (283532852432) (71056396577))))
theorem certifiedThreeSubtree591_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree591 ⟨154618822656, 163208757248, 154618822656, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree591_supported : certifiedThreeSubtree591.supported := by
  norm_num [certifiedThreeSubtree591, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree592 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283200239774) (71021141706))) (.split (.leaf 256 .bestConstant (.separate (283544182885) (71152039255))) (.leaf 512 .bestConstant (.separate (283142523557) (71007577664))))
theorem certifiedThreeSubtree592_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree592 ⟨154618822656, 158913789952, 163208757248, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree592_supported : certifiedThreeSubtree592.supported := by
  norm_num [certifiedThreeSubtree592, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree593 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283557825844) (71066246991))
theorem certifiedThreeSubtree593_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree593 ⟨158913789952, 163208757248, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree593_supported : certifiedThreeSubtree593.supported := by
  norm_num [certifiedThreeSubtree593, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree594 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283514496509) (71078035406))) (.leaf 1024 .earlyPair (.separate (283485658933) (71046586809)))
theorem certifiedThreeSubtree594_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree594 ⟨158913789952, 163208757248, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree594_supported : certifiedThreeSubtree594.supported := by
  norm_num [certifiedThreeSubtree594, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree595 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283843454422) (71069941591))) (.split (.leaf 512 .earlyPair (.separate (283412804125) (70981759351))) (.leaf 512 .earlyPair (.separate (283766812101) (71048821497))))
theorem certifiedThreeSubtree595_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree595 ⟨163208757248, 167503724544, 154618822656, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree595_supported : certifiedThreeSubtree595.supported := by
  norm_num [certifiedThreeSubtree595, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree596 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283706188979) (70991761054))) (.leaf 512 .earlyPair (.separate (284046893606) (71068833004)))
theorem certifiedThreeSubtree596_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree596 ⟨167503724544, 171798691840, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree596_supported : certifiedThreeSubtree596.supported := by
  norm_num [certifiedThreeSubtree596, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree597 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284111541392) (71113620883))) (.leaf 1024 .earlyPair (.separate (284055822242) (71073941955)))
theorem certifiedThreeSubtree597_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree597 ⟨167503724544, 171798691840, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree597_supported : certifiedThreeSubtree597.supported := by
  norm_num [certifiedThreeSubtree597, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree598 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283823692799) (71105951673))) (.leaf 1024 .earlyPair (.separate (283781215054) (71064533407)))
theorem certifiedThreeSubtree598_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree598 ⟨163208757248, 167503724544, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree598_supported : certifiedThreeSubtree598.supported := by
  norm_num [certifiedThreeSubtree598, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree599 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283838697854) (71113578346))
theorem certifiedThreeSubtree599_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree599 ⟨163208757248, 165356240896, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree599_supported : certifiedThreeSubtree599.supported := by
  norm_num [certifiedThreeSubtree599, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree600 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (283900326194) (71083488579))) (.leaf 1024 .earlyPair (.separate (284100350342) (71144026747)))
theorem certifiedThreeSubtree600_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree600 ⟨165356240896, 167503724544, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree600_supported : certifiedThreeSubtree600.supported := by
  norm_num [certifiedThreeSubtree600, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree601 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284230036928) (71140426170))) (.leaf 1024 .earlyPair (.separate (284038639890) (71094484312)))
theorem certifiedThreeSubtree601_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree601 ⟨167503724544, 169651208192, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree601_supported : certifiedThreeSubtree601.supported := by
  norm_num [certifiedThreeSubtree601, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree602 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284171815288) (71095517262))
theorem certifiedThreeSubtree602_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree602 ⟨169651208192, 171798691840, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree602_supported : certifiedThreeSubtree602.supported := by
  norm_num [certifiedThreeSubtree602, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree603 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284350260096) (71160562797))) (.leaf 1024 .earlyPair (.separate (284122861592) (71082981723)))
theorem certifiedThreeSubtree603_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree603 ⟨169651208192, 171798691840, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree603_supported : certifiedThreeSubtree603.supported := by
  norm_num [certifiedThreeSubtree603, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree604 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284237364234) (71154911662))
theorem certifiedThreeSubtree604_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree604 ⟨167503724544, 169651208192, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree604_supported : certifiedThreeSubtree604.supported := by
  norm_num [certifiedThreeSubtree604, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree605 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284023720754) (71104438454))) (.leaf 1024 .earlyPair (.separate (284189467152) (71135570733)))
theorem certifiedThreeSubtree605_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree605 ⟨167503724544, 169651208192, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree605_supported : certifiedThreeSubtree605.supported := by
  norm_num [certifiedThreeSubtree605, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree606 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284156625878) (71112497262))) (.leaf 1024 .earlyPair (.separate (284319207134) (71142455382)))
theorem certifiedThreeSubtree606_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree606 ⟨169651208192, 171798691840, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree606_supported : certifiedThreeSubtree606.supported := by
  norm_num [certifiedThreeSubtree606, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree607 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284353029908) (71172578230))
theorem certifiedThreeSubtree607_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree607 ⟨169651208192, 170724950016, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree607_supported : certifiedThreeSubtree607.supported := by
  norm_num [certifiedThreeSubtree607, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree608 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284319126798) (71148941312))
theorem certifiedThreeSubtree608_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree608 ⟨170724950016, 171798691840, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree608_supported : certifiedThreeSubtree608.supported := by
  norm_num [certifiedThreeSubtree608, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree609 : ProposedSubdivision := .split (.leaf 256 .bestConstant (.separate (282121909438) (71003192377))) (.leaf 512 .bestConstant (.separate (282221794703) (70988569940)))
theorem certifiedThreeSubtree609_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree609 ⟨137438953472, 146028888064, 171798691840, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree609_supported : certifiedThreeSubtree609.supported := by
  norm_num [certifiedThreeSubtree609, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree610 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (282419024240) (71083788675))) (.leaf 512 .bestConstant (.separate (282085207718) (70991672578)))) (.split (.leaf 512 .bestConstant (.separate (282505561919) (71036132046))) (.split (.leaf 256 .bestConstant (.separate (282833703192) (71165562473))) (.leaf 512 .bestConstant (.separate (282472421154) (71032665131)))))
theorem certifiedThreeSubtree610_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree610 ⟨137438953472, 146028888064, 180388626432, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree610_supported : certifiedThreeSubtree610.supported := by
  norm_num [certifiedThreeSubtree610, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree611 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282466347175) (70956944826))) (.leaf 512 .bestConstant (.separate (282901390140) (71088405980)))
theorem certifiedThreeSubtree611_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree611 ⟨146028888064, 150323855360, 171798691840, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree611_supported : certifiedThreeSubtree611.supported := by
  norm_num [certifiedThreeSubtree611, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree612 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (283183941724) (71098455494))) (.leaf 512 .bestConstant (.separate (282797079915) (70971065873)))) (.split (.leaf 512 .bestConstant (.separate (282829579452) (71025080505))) (.leaf 512 .bestConstant (.separate (283220239776) (71098257803))))
theorem certifiedThreeSubtree612_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree612 ⟨150323855360, 154618822656, 171798691840, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree612_supported : certifiedThreeSubtree612.supported := by
  norm_num [certifiedThreeSubtree612, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
