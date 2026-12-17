import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree129 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285394965706) (71004815136))) (.leaf 1024 .earlyPair (.separate (285515952948) (71024172950)))
theorem certifiedThreeSubtree129_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree129 ⟨201863462912, 204010946560, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree129_supported : certifiedThreeSubtree129.supported := by
  norm_num [certifiedThreeSubtree129, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree130 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285380174726) (71002478494))
theorem certifiedThreeSubtree130_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree130 ⟨201863462912, 202937204736, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree130_supported : certifiedThreeSubtree130.supported := by
  norm_num [certifiedThreeSubtree130, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree131 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285500287363) (71024699729))
theorem certifiedThreeSubtree131_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree131 ⟨202937204736, 204010946560, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree131_supported : certifiedThreeSubtree131.supported := by
  norm_num [certifiedThreeSubtree131, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree132 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285439000303) (70990336915))
theorem certifiedThreeSubtree132_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree132 ⟨204010946560, 205084688384, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree132_supported : certifiedThreeSubtree132.supported := by
  norm_num [certifiedThreeSubtree132, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree133 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285556567104) (71010153996))
theorem certifiedThreeSubtree133_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree133 ⟨205084688384, 206158430208, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree133_supported : certifiedThreeSubtree133.supported := by
  norm_num [certifiedThreeSubtree133, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree134 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285681607716) (71053319556))
theorem certifiedThreeSubtree134_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree134 ⟨204010946560, 205084688384, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree134_supported : certifiedThreeSubtree134.supported := by
  norm_num [certifiedThreeSubtree134, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree135 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285575179122) (71023424750))
theorem certifiedThreeSubtree135_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree135 ⟨204010946560, 205084688384, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree135_supported : certifiedThreeSubtree135.supported := by
  norm_num [certifiedThreeSubtree135, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree136 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285602510398) (71017215706))
theorem certifiedThreeSubtree136_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree136 ⟨205084688384, 206158430208, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree136_supported : certifiedThreeSubtree136.supported := by
  norm_num [certifiedThreeSubtree136, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree137 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285691796704) (71043758592))
theorem certifiedThreeSubtree137_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree137 ⟨205084688384, 206158430208, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree137_supported : certifiedThreeSubtree137.supported := by
  norm_num [certifiedThreeSubtree137, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree138 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (282725528497) (70118922504))) (.split (.leaf 128 .earlyPair (.separate (282756095973) (70237645031))) (.leaf 128 .earlyPair (.separate (283940417297) (70410829291))))) (.split (.split (.leaf 128 .earlyPair (.separate (283366766062) (70184851765))) (.leaf 128 .earlyPair (.separate (284363415708) (70323375578)))) (.split (.leaf 256 .earlyPair (.separate (283388631085) (70178582379))) (.leaf 256 .earlyPair (.separate (284318303229) (70302928550)))))
theorem certifiedThreeSubtree138_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree138 ⟨206158430208, 240518168576, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree138_supported : certifiedThreeSubtree138.supported := by
  norm_num [certifiedThreeSubtree138, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree139 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (282865084381) (70254933121))) (.leaf 256 .earlyPair (.separate (283971938698) (70429566928)))) (.split (.leaf 512 .earlyPair (.separate (283709790422) (70467947765))) (.split (.leaf 256 .earlyPair (.separate (284418131694) (70503256942))) (.split (.leaf 128 .earlyPair (.separate (285229923192) (70754303354))) (.leaf 256 .earlyPair (.separate (284129275271) (70418442904))))))
theorem certifiedThreeSubtree139_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree139 ⟨206158430208, 223338299392, 34359738368, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree139_supported : certifiedThreeSubtree139.supported := by
  norm_num [certifiedThreeSubtree139, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree140 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284156503125) (70372195272))) (.split (.leaf 256 .earlyPair (.separate (284722274488) (70371940531))) (.split (.leaf 128 .earlyPair (.separate (285556452528) (70636688856))) (.leaf 256 .earlyPair (.separate (284369949612) (70281214710)))))
theorem certifiedThreeSubtree140_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree140 ⟨223338299392, 240518168576, 34359738368, 51539607552⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree140_supported : certifiedThreeSubtree140.supported := by
  norm_num [certifiedThreeSubtree140, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree141 : ProposedSubdivision := .split (.split (.leaf 128 .earlyPair (.separate (285426829097) (70707503625))) (.leaf 256 .earlyPair (.separate (284282330048) (70358951188)))) (.split (.leaf 256 .earlyPair (.separate (284592012373) (70498455742))) (.leaf 256 .earlyPair (.separate (285026809919) (70552679699))))
theorem certifiedThreeSubtree141_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree141 ⟨223338299392, 231928233984, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree141_supported : certifiedThreeSubtree141.supported := by
  norm_num [certifiedThreeSubtree141, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree142 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (284704452236) (70423269971))) (.leaf 256 .earlyPair (.separate (285100084371) (70469977543)))) (.split (.leaf 256 .earlyPair (.separate (285434852895) (70608859004))) (.leaf 512 .earlyPair (.separate (285023076808) (70450759383))))
theorem certifiedThreeSubtree142_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree142 ⟨231928233984, 240518168576, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree142_supported : certifiedThreeSubtree142.supported := by
  norm_num [certifiedThreeSubtree142, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree143 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (283634910171) (70037984807))) (.leaf 256 .earlyPair (.separate (284403703218) (70113026938)))) (.split (.leaf 512 .earlyPair (.separate (284336909471) (70201260343))) (.split (.leaf 256 .earlyPair (.separate (284770226115) (70169160830))) (.leaf 256 .earlyPair (.separate (285486698551) (70351417833)))))
theorem certifiedThreeSubtree143_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree143 ⟨240518168576, 257698037760, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree143_supported : certifiedThreeSubtree143.supported := by
  norm_num [certifiedThreeSubtree143, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree144 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285071524909) (70163188140))) (.split (.leaf 128 .earlyPair (.separate (286183674575) (70301789244))) (.leaf 256 .earlyPair (.separate (285272747816) (70077189800))))) (.split (.split (.leaf 256 .earlyPair (.separate (285408176884) (70220382384))) (.split (.leaf 128 .earlyPair (.separate (286267722290) (70516456704))) (.leaf 256 .earlyPair (.separate (284956536551) (70120094569))))) (.split (.leaf 256 .earlyPair (.separate (285955612434) (70249044282))) (.leaf 512 .earlyPair (.separate (285830926726) (70218510659)))))
theorem certifiedThreeSubtree144_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree144 ⟨257698037760, 274877906944, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree144_supported : certifiedThreeSubtree144.supported := by
  norm_num [certifiedThreeSubtree144, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree145 : ProposedSubdivision := .split (.split (.split (.leaf 128 .earlyPair (.separate (285621368764) (70557311392))) (.leaf 256 .earlyPair (.separate (284394541228) (70185879587)))) (.leaf 512 .earlyPair (.separate (285427727513) (70443355203)))) (.split (.leaf 512 .earlyPair (.separate (285394598067) (70326091083))) (.split (.leaf 256 .earlyPair (.separate (285445438111) (70402543887))) (.leaf 256 .earlyPair (.separate (285756199267) (70434718264)))))
theorem certifiedThreeSubtree145_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree145 ⟨240518168576, 257698037760, 34359738368, 51539607552⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree145_supported : certifiedThreeSubtree145.supported := by
  norm_num [certifiedThreeSubtree145, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree146 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285470313366) (70512335076))) (.leaf 256 .earlyPair (.separate (285816155782) (70555921126)))) (.split (.leaf 512 .earlyPair (.separate (285381105965) (70490504358))) (.leaf 512 .earlyPair (.separate (285715464371) (70528950167))))
theorem certifiedThreeSubtree146_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree146 ⟨240518168576, 249108103168, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree146_supported : certifiedThreeSubtree146.supported := by
  norm_num [certifiedThreeSubtree146, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree147 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (286138563209) (70582944482))) (.leaf 512 .earlyPair (.separate (285643621750) (70405261970)))) (.split (.leaf 512 .earlyPair (.separate (286027061710) (70561709550))) (.leaf 512 .earlyPair (.separate (286316750860) (70582041728))))
theorem certifiedThreeSubtree147_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree147 ⟨249108103168, 257698037760, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree147_supported : certifiedThreeSubtree147.supported := by
  norm_num [certifiedThreeSubtree147, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
