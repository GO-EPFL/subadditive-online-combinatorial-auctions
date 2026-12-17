import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree549 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216539211854) (33787024994))) (.leaf 512 .earlyPair (.coupled (216654714716) (33719432999)))
theorem certifiedThreeSubtree549_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree549 ⟨257698037760, 261993005056, 90194313216, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree549_supported : certifiedThreeSubtree549.supported := by
  norm_num [certifiedThreeSubtree549, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree550 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216563407973) (33754511154))) (.leaf 512 .earlyPair (.coupled (216672915836) (33685566961)))) (.split (.leaf 512 .earlyPair (.coupled (216767153586) (33650923431))) (.leaf 256 .earlyPair (.coupled (217741721938) (33679118747))))
theorem certifiedThreeSubtree550_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree550 ⟨261993005056, 266287972352, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree550_supported : certifiedThreeSubtree550.supported := by
  norm_num [certifiedThreeSubtree550, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree551 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216752297837) (33684294295))) (.leaf 512 .earlyPair (.coupled (216876025214) (33616220103)))) (.split (.leaf 512 .earlyPair (.coupled (217014122615) (33581456706))) (.leaf 256 .earlyPair (.coupled (218019028304) (33610221923))))
theorem certifiedThreeSubtree551_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree551 ⟨257698037760, 261993005056, 94489280512, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree551_supported : certifiedThreeSubtree551.supported := by
  norm_num [certifiedThreeSubtree551, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree552 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (217572958229) (33582836199))) (.leaf 256 .earlyPair (.coupled (217998188685) (33574343688)))) (.leaf 512 .earlyPair (.coupled (217841394587) (33508079364)))
theorem certifiedThreeSubtree552_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree552 ⟨261993005056, 266287972352, 94489280512, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree552_supported : certifiedThreeSubtree552.supported := by
  norm_num [certifiedThreeSubtree552, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree553 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217321671095) (33681260978))) (.leaf 512 .earlyPair (.coupled (217572873706) (33575764174)))) (.leaf 1024 .earlyPair (.coupled (217700102152) (33572863059)))
theorem certifiedThreeSubtree553_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree553 ⟨266287972352, 274877906944, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree553_supported : certifiedThreeSubtree553.supported := by
  norm_num [certifiedThreeSubtree553, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree554 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217837109753) (33470222525))) (.leaf 512 .earlyPair (.coupled (218101202291) (33364644024)))) (.leaf 512 .earlyPair (.coupled (218531326352) (33375838928)))
theorem certifiedThreeSubtree554_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree554 ⟨266287972352, 274877906944, 94489280512, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree554_supported : certifiedThreeSubtree554.supported := by
  norm_num [certifiedThreeSubtree554, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree555 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286525546943) (70829401921))) (.leaf 512 .earlyPair (.coupled (215904117722) (33928451155)))
theorem certifiedThreeSubtree555_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree555 ⟨240518168576, 242665652224, 103079215104, 105226698752⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree555_supported : certifiedThreeSubtree555.supported := by
  norm_num [certifiedThreeSubtree555, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree556 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215830536243) (33896839038))
theorem certifiedThreeSubtree556_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree556 ⟨240518168576, 242665652224, 105226698752, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree556_supported : certifiedThreeSubtree556.supported := by
  norm_num [certifiedThreeSubtree556, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree557 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215844024140) (33885344541))) (.leaf 1024 .earlyPair (.coupled (215979908165) (33836007282)))
theorem certifiedThreeSubtree557_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree557 ⟨242665652224, 244813135872, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree557_supported : certifiedThreeSubtree557.supported := by
  norm_num [certifiedThreeSubtree557, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree558 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215966897517) (33847757302))) (.leaf 1024 .earlyPair (.coupled (216102798184) (33798622970)))
theorem certifiedThreeSubtree558_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree558 ⟨240518168576, 242665652224, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree558_supported : certifiedThreeSubtree558.supported := by
  norm_num [certifiedThreeSubtree558, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree559 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216115338635) (33786620190))) (.leaf 512 .earlyPair (.coupled (216538279906) (33756022087)))
theorem certifiedThreeSubtree559_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree559 ⟨242665652224, 244813135872, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree559_supported : certifiedThreeSubtree559.supported := by
  norm_num [certifiedThreeSubtree559, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree560 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215990467229) (33823736170))) (.leaf 512 .earlyPair (.coupled (216413561121) (33792921319)))
theorem certifiedThreeSubtree560_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree560 ⟨244813135872, 246960619520, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree560_supported : certifiedThreeSubtree560.supported := by
  norm_num [certifiedThreeSubtree560, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree561 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216330824249) (33791059890))
theorem certifiedThreeSubtree561_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree561 ⟨246960619520, 249108103168, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree561_supported : certifiedThreeSubtree561.supported := by
  norm_num [certifiedThreeSubtree561, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree562 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216457549452) (33754370981))) (.leaf 1024 .earlyPair (.coupled (216597762645) (33690677010)))
theorem certifiedThreeSubtree562_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree562 ⟨244813135872, 249108103168, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree562_supported : certifiedThreeSubtree562.supported := by
  norm_num [certifiedThreeSubtree562, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree563 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216238242111) (33749437506))) (.leaf 512 .earlyPair (.coupled (216661029013) (33719056799)))
theorem certifiedThreeSubtree563_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree563 ⟨240518168576, 242665652224, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree563_supported : certifiedThreeSubtree563.supported := by
  norm_num [certifiedThreeSubtree563, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree564 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216582315035) (33717616791))
theorem certifiedThreeSubtree564_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree564 ⟨242665652224, 244813135872, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree564_supported : certifiedThreeSubtree564.supported := by
  norm_num [certifiedThreeSubtree564, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree565 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216705107872) (33680796837))) (.leaf 1024 .earlyPair (.coupled (216849261831) (33618020275)))
theorem certifiedThreeSubtree565_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree565 ⟨240518168576, 244813135872, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree565_supported : certifiedThreeSubtree565.supported := by
  norm_num [certifiedThreeSubtree565, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree566 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216724493845) (33654380995))) (.leaf 512 .earlyPair (.coupled (217150749742) (33608504022)))
theorem certifiedThreeSubtree566_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree566 ⟨244813135872, 249108103168, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree566_supported : certifiedThreeSubtree566.supported := by
  norm_num [certifiedThreeSubtree566, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree567 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217277310021) (33572611393))) (.leaf 512 .earlyPair (.coupled (217414127252) (33507680104)))
theorem certifiedThreeSubtree567_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree567 ⟨244813135872, 249108103168, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree567_supported : certifiedThreeSubtree567.supported := by
  norm_num [certifiedThreeSubtree567, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree568 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216469081126) (33726908802))) (.leaf 512 .earlyPair (.coupled (216891779429) (33680099571)))
theorem certifiedThreeSubtree568_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree568 ⟨249108103168, 253403070464, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree568_supported : certifiedThreeSubtree568.supported := by
  norm_num [certifiedThreeSubtree568, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree569 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217022235371) (33644333266))) (.leaf 512 .earlyPair (.coupled (217155182323) (33578511442)))
theorem certifiedThreeSubtree569_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree569 ⟨249108103168, 253403070464, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree569_supported : certifiedThreeSubtree569.supported := by
  norm_num [certifiedThreeSubtree569, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
