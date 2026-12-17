import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree570 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217022804355) (33613833893))) (.leaf 512 .earlyPair (.coupled (217150319016) (33546632854)))) (.split (.leaf 512 .earlyPair (.coupled (217284602753) (33511748249))) (.leaf 256 .earlyPair (.coupled (218290699687) (33541088611))))
theorem certifiedThreeSubtree570_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree570 ⟨253403070464, 257698037760, 103079215104, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree570_supported : certifiedThreeSubtree570.supported := by
  norm_num [certifiedThreeSubtree570, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree571 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217285627426) (33543126979))) (.leaf 512 .earlyPair (.coupled (217416961964) (33476802491)))) (.split (.leaf 512 .earlyPair (.coupled (217547384507) (33441795219))) (.leaf 256 .earlyPair (.coupled (218554713117) (33471716116))))
theorem certifiedThreeSubtree571_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree571 ⟨249108103168, 253403070464, 111669149696, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree571_supported : certifiedThreeSubtree571.supported := by
  norm_num [certifiedThreeSubtree571, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree572 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (218120139106) (33445245506))) (.leaf 256 .earlyPair (.coupled (218548982680) (33437783190)))) (.leaf 512 .earlyPair (.coupled (218391247030) (33372016143)))
theorem certifiedThreeSubtree572_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree572 ⟨253403070464, 257698037760, 111669149696, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree572_supported : certifiedThreeSubtree572.supported := by
  norm_num [certifiedThreeSubtree572, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree573 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216972053553) (33581594327))) (.leaf 512 .earlyPair (.coupled (217401903346) (33536654901)))
theorem certifiedThreeSubtree573_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree573 ⟨240518168576, 244813135872, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree573_supported : certifiedThreeSubtree573.supported := by
  norm_num [certifiedThreeSubtree573, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree574 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217524516606) (33500634044))) (.leaf 512 .earlyPair (.coupled (217665240598) (33436597225)))
theorem certifiedThreeSubtree574_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree574 ⟨240518168576, 244813135872, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree574_supported : certifiedThreeSubtree574.supported := by
  norm_num [certifiedThreeSubtree574, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree575 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217540669285) (33472170329))) (.leaf 512 .earlyPair (.coupled (217675858048) (33406725997)))) (.split (.leaf 512 .earlyPair (.coupled (217802369865) (33371594415))) (.leaf 256 .earlyPair (.coupled (218810972571) (33402101482))))
theorem certifiedThreeSubtree575_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree575 ⟨244813135872, 249108103168, 120259084288, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree575_supported : certifiedThreeSubtree575.supported := by
  norm_num [certifiedThreeSubtree575, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree576 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217787827979) (33400960302))) (.leaf 512 .earlyPair (.coupled (217926907061) (33336400014)))) (.split (.leaf 512 .earlyPair (.coupled (218049456342) (33301142340))) (.leaf 256 .earlyPair (.coupled (219059377789) (33332241414))))
theorem certifiedThreeSubtree576_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree576 ⟨240518168576, 244813135872, 128849018880, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree576_supported : certifiedThreeSubtree576.supported := by
  norm_num [certifiedThreeSubtree576, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree577 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (218636453922) (33306693077))) (.leaf 256 .earlyPair (.coupled (219069078203) (33300272799)))) (.leaf 512 .earlyPair (.coupled (218911153291) (33235011482)))
theorem certifiedThreeSubtree577_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree577 ⟨244813135872, 249108103168, 128849018880, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree577_supported : certifiedThreeSubtree577.supported := by
  norm_num [certifiedThreeSubtree577, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree578 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (218382203288) (33376091003))) (.leaf 256 .earlyPair (.coupled (218812915429) (33369148155)))) (.leaf 512 .earlyPair (.coupled (218655091904) (33303632907)))) (.split (.leaf 512 .earlyPair (.coupled (218647102529) (33268632852))) (.leaf 512 .earlyPair (.coupled (218901476487) (33165187569))))
theorem certifiedThreeSubtree578_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree578 ⟨249108103168, 257698037760, 120259084288, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree578_supported : certifiedThreeSubtree578.supported := by
  norm_num [certifiedThreeSubtree578, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree579 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218910820256) (33200972425))) (.leaf 512 .earlyPair (.coupled (219165044469) (33098241517)))) (.leaf 512 .earlyPair (.coupled (219535295255) (33112492664)))
theorem certifiedThreeSubtree579_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree579 ⟨249108103168, 257698037760, 128849018880, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree579_supported : certifiedThreeSubtree579.supported := by
  norm_num [certifiedThreeSubtree579, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree580 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (217850359455) (33514159651))) (.leaf 256 .earlyPair (.coupled (218277376316) (33506180843)))) (.leaf 512 .earlyPair (.coupled (218119715829) (33440164124)))) (.split (.leaf 512 .earlyPair (.coupled (218099669844) (33403255542))) (.leaf 512 .earlyPair (.coupled (218357842627) (33298386537))))
theorem certifiedThreeSubtree580_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree580 ⟨257698037760, 266287972352, 103079215104, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree580_supported : certifiedThreeSubtree580.supported := by
  norm_num [certifiedThreeSubtree580, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree581 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218375681851) (33336059741))) (.leaf 512 .earlyPair (.coupled (218630188403) (33231901764)))) (.leaf 512 .earlyPair (.coupled (219004168258) (33244612984)))
theorem certifiedThreeSubtree581_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree581 ⟨257698037760, 266287972352, 111669149696, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree581_supported : certifiedThreeSubtree581.supported := by
  norm_num [certifiedThreeSubtree581, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree582 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218759651252) (33310336793))) (.leaf 512 .earlyPair (.coupled (219068905641) (33161582059)))) (.split (.leaf 512 .earlyPair (.coupled (219285998842) (33097455134))) (.leaf 256 .earlyPair (.coupled (220189705876) (32980185471))))
theorem certifiedThreeSubtree582_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree582 ⟨266287972352, 274877906944, 103079215104, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree582_supported : certifiedThreeSubtree582.supported := by
  norm_num [certifiedThreeSubtree582, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree583 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219265300563) (33178665649))) (.leaf 512 .earlyPair (.coupled (219519260690) (33033109351)))) (.split (.leaf 512 .earlyPair (.coupled (219769129710) (32968542993))) (.leaf 256 .earlyPair (.coupled (220611802723) (32854473287))))
theorem certifiedThreeSubtree583_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree583 ⟨257698037760, 266287972352, 120259084288, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree583_supported : certifiedThreeSubtree583.supported := by
  norm_num [certifiedThreeSubtree583, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree584 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (220392869460) (32917436438))) (.leaf 256 .earlyPair (.coupled (220723263070) (32765578073)))) (.split (.leaf 256 .earlyPair (.coupled (220915700740) (32704142035))) (.leaf 256 .earlyPair (.coupled (221254024101) (32551137882))))
theorem certifiedThreeSubtree584_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree584 ⟨266287972352, 274877906944, 120259084288, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree584_supported : certifiedThreeSubtree584.supported := by
  norm_num [certifiedThreeSubtree584, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree585 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (281761952566) (70821480508))) (.leaf 256 .bestConstant (.separate (281159565532) (70680310634)))) (.split (.leaf 256 .bestConstant (.separate (282046496921) (70775993467))) (.split (.leaf 128 .bestConstant (.separate (282726003796) (71009430811))) (.leaf 256 .bestConstant (.separate (282020979837) (70757011410)))))
theorem certifiedThreeSubtree585_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree585 ⟨137438953472, 154618822656, 137438953472, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree585_supported : certifiedThreeSubtree585.supported := by
  norm_num [certifiedThreeSubtree585, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree586 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (281816819537) (70896054290))) (.leaf 256 .bestConstant (.separate (281179636373) (70651307337)))) (.split (.leaf 256 .bestConstant (.separate (281193918120) (70731547919))) (.leaf 256 .bestConstant (.separate (282104722760) (70929247651))))
theorem certifiedThreeSubtree586_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree586 ⟨137438953472, 146028888064, 154618822656, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree586_supported : certifiedThreeSubtree586.supported := by
  norm_num [certifiedThreeSubtree586, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree587 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (282070972207) (70858899673))) (.leaf 256 .bestConstant (.separate (282916286380) (71014309891)))) (.split (.leaf 512 .bestConstant (.separate (282184489041) (70898818071))) (.split (.leaf 256 .bestConstant (.separate (283195112664) (71087873712))) (.leaf 512 .bestConstant (.separate (282844967092) (70986068606)))))
theorem certifiedThreeSubtree587_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree587 ⟨146028888064, 154618822656, 154618822656, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree587_supported : certifiedThreeSubtree587.supported := by
  norm_num [certifiedThreeSubtree587, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree588 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (281955051422) (70666168767))) (.leaf 256 .bestConstant (.separate (282764079521) (70850732785)))) (.split (.leaf 256 .bestConstant (.separate (282847976325) (70928978401))) (.leaf 512 .bestConstant (.separate (282846546297) (70878122338))))
theorem certifiedThreeSubtree588_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree588 ⟨154618822656, 163208757248, 137438953472, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree588_supported : certifiedThreeSubtree588.supported := by
  norm_num [certifiedThreeSubtree588, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree589 : ProposedSubdivision := .split (.leaf 256 .earlyPair (.separate (283530970093) (70986101216))) (.leaf 512 .earlyPair (.separate (283471879600) (70929129462)))
theorem certifiedThreeSubtree589_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree589 ⟨163208757248, 171798691840, 137438953472, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree589_supported : certifiedThreeSubtree589.supported := by
  norm_num [certifiedThreeSubtree589, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree590 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (283793116767) (71052531354))) (.leaf 512 .earlyPair (.separate (283428020132) (70945780254)))) (.split (.leaf 512 .earlyPair (.separate (283722890671) (70968946293))) (.split (.leaf 256 .earlyPair (.separate (284081093526) (71100711936))) (.leaf 512 .earlyPair (.separate (283641854336) (70947935724)))))
theorem certifiedThreeSubtree590_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree590 ⟨163208757248, 171798691840, 146028888064, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree590_supported : certifiedThreeSubtree590.supported := by
  norm_num [certifiedThreeSubtree590, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
