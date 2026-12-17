import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree613 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282452527282) (70978547840))) (.leaf 512 .bestConstant (.separate (282858081490) (71063412766)))
theorem certifiedThreeSubtree613_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree613 ⟨146028888064, 150323855360, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree613_supported : certifiedThreeSubtree613.supported := by
  norm_num [certifiedThreeSubtree613, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree614 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282882547727) (71109176779))) (.leaf 1024 .bestConstant (.separate (282891740316) (71091676179)))
theorem certifiedThreeSubtree614_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree614 ⟨146028888064, 150323855360, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree614_supported : certifiedThreeSubtree614.supported := by
  norm_num [certifiedThreeSubtree614, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree615 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283253183540) (71155325826))) (.leaf 1024 .bestConstant (.separate (283247631171) (71119670251)))
theorem certifiedThreeSubtree615_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree615 ⟨150323855360, 154618822656, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree615_supported : certifiedThreeSubtree615.supported := by
  norm_num [certifiedThreeSubtree615, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree616 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283382486280) (71168170034))) (.leaf 1024 .bestConstant (.separate (283200756089) (71130679356)))
theorem certifiedThreeSubtree616_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree616 ⟨150323855360, 152471339008, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree616_supported : certifiedThreeSubtree616.supported := by
  norm_num [certifiedThreeSubtree616, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree617 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (283374097712) (71140486028))
theorem certifiedThreeSubtree617_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree617 ⟨152471339008, 154618822656, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree617_supported : certifiedThreeSubtree617.supported := by
  norm_num [certifiedThreeSubtree617, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree618 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283543125722) (71197220437))) (.leaf 1024 .bestConstant (.separate (283340819180) (71135101777)))
theorem certifiedThreeSubtree618_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree618 ⟨152471339008, 154618822656, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree618_supported : certifiedThreeSubtree618.supported := by
  norm_num [certifiedThreeSubtree618, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree619 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (282407784629) (71100570163))) (.leaf 512 .bestConstant (.separate (282062520790) (70976244304)))) (.split (.leaf 512 .bestConstant (.separate (282069369449) (71028672580))) (.leaf 512 .bestConstant (.separate (282499802984) (71110456671))))
theorem certifiedThreeSubtree619_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree619 ⟨137438953472, 141733920768, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree619_supported : certifiedThreeSubtree619.supported := by
  norm_num [certifiedThreeSubtree619, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree620 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282488193537) (71070276472))) (.leaf 1024 .bestConstant (.separate (282512616059) (71050910705)))
theorem certifiedThreeSubtree620_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree620 ⟨141733920768, 146028888064, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree620_supported : certifiedThreeSubtree620.supported := by
  norm_num [certifiedThreeSubtree620, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree621 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (282529151704) (71098375921))
theorem certifiedThreeSubtree621_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree621 ⟨141733920768, 143881404416, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree621_supported : certifiedThreeSubtree621.supported := by
  norm_num [certifiedThreeSubtree621, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree622 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283036301712) (71181818226))) (.leaf 1024 .bestConstant (.separate (282858231744) (71145902914)))
theorem certifiedThreeSubtree622_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree622 ⟨143881404416, 146028888064, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree622_supported : certifiedThreeSubtree622.supported := by
  norm_num [certifiedThreeSubtree622, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree623 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282117193510) (71053885419))) (.leaf 1024 .bestConstant (.separate (282541528080) (71139816818)))
theorem certifiedThreeSubtree623_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree623 ⟨137438953472, 141733920768, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree623_supported : certifiedThreeSubtree623.supported := by
  norm_num [certifiedThreeSubtree623, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree624 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (282354960257) (71132312520))
theorem certifiedThreeSubtree624_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree624 ⟨137438953472, 139586437120, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree624_supported : certifiedThreeSubtree624.supported := by
  norm_num [certifiedThreeSubtree624, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree625 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (282676035746) (71168787768))
theorem certifiedThreeSubtree625_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree625 ⟨139586437120, 141733920768, 201863462912, 204010946560⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree625_supported : certifiedThreeSubtree625.supported := by
  norm_num [certifiedThreeSubtree625, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree626 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282447456527) (71105882551))) (.leaf 1024 .bestConstant (.separate (282654633479) (71124852479)))
theorem certifiedThreeSubtree626_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree626 ⟨139586437120, 141733920768, 204010946560, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree626_supported : certifiedThreeSubtree626.supported := by
  norm_num [certifiedThreeSubtree626, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree627 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (282663225451) (71120980681))
theorem certifiedThreeSubtree627_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree627 ⟨141733920768, 143881404416, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree627_supported : certifiedThreeSubtree627.supported := by
  norm_num [certifiedThreeSubtree627, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree628 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282825682112) (71186637969))) (.leaf 1024 .bestConstant (.separate (282640696304) (71117778006)))
theorem certifiedThreeSubtree628_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree628 ⟨141733920768, 143881404416, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree628_supported : certifiedThreeSubtree628.supported := by
  norm_num [certifiedThreeSubtree628, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree629 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283022033030) (71197297677))) (.leaf 1024 .bestConstant (.separate (282833240616) (71131540217)))
theorem certifiedThreeSubtree629_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree629 ⟨143881404416, 146028888064, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree629_supported : certifiedThreeSubtree629.supported := by
  norm_num [certifiedThreeSubtree629, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree630 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282842913970) (71156385475))) (.leaf 1024 .bestConstant (.separate (283042535272) (71183007340)))
theorem certifiedThreeSubtree630_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree630 ⟨143881404416, 146028888064, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree630_supported : certifiedThreeSubtree630.supported := by
  norm_num [certifiedThreeSubtree630, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree631 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282648187084) (71136561373))) (.leaf 1024 .bestConstant (.separate (282851554031) (71154686839)))
theorem certifiedThreeSubtree631_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree631 ⟨141733920768, 143881404416, 201863462912, 204010946560⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree631_supported : certifiedThreeSubtree631.supported := by
  norm_num [certifiedThreeSubtree631, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree632 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282859155562) (71143164877))) (.leaf 512 .bestConstant (.coupled (212255987970) (33691066853)))
theorem certifiedThreeSubtree632_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree632 ⟨141733920768, 143881404416, 204010946560, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree632_supported : certifiedThreeSubtree632.supported := by
  norm_num [certifiedThreeSubtree632, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
