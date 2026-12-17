import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree172 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286190128000) (70745814282))) (.split (.leaf 512 .earlyPair (.separate (286204872017) (70782373103))) (.leaf 512 .earlyPair (.separate (286372705753) (70801519616))))
theorem certifiedThreeSubtree172_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree172 ⟨236223201280, 240518168576, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree172_supported : certifiedThreeSubtree172.supported := by
  norm_num [certifiedThreeSubtree172, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree173 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286197247891) (70833024874))) (.leaf 1024 .earlyPair (.separate (285979166047) (70746857828)))
theorem certifiedThreeSubtree173_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree173 ⟨231928233984, 236223201280, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree173_supported : certifiedThreeSubtree173.supported := by
  norm_num [certifiedThreeSubtree173, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree174 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286145379280) (70819559131))
theorem certifiedThreeSubtree174_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree174 ⟨231928233984, 234075717632, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree174_supported : certifiedThreeSubtree174.supported := by
  norm_num [certifiedThreeSubtree174, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree175 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286453302945) (70865846341))) (.leaf 1024 .earlyPair (.separate (286228505672) (70808089396)))
theorem certifiedThreeSubtree175_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree175 ⟨234075717632, 236223201280, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree175_supported : certifiedThreeSubtree175.supported := by
  norm_num [certifiedThreeSubtree175, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree176 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286150014011) (70770384924))) (.leaf 1024 .earlyPair (.separate (286315202428) (70787181833)))
theorem certifiedThreeSubtree176_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree176 ⟨236223201280, 240518168576, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree176_supported : certifiedThreeSubtree176.supported := by
  norm_num [certifiedThreeSubtree176, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree177 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286290250894) (70811614298))
theorem certifiedThreeSubtree177_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree177 ⟨236223201280, 238370684928, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree177_supported : certifiedThreeSubtree177.supported := by
  norm_num [certifiedThreeSubtree177, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree178 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286452834791) (70830616072))
theorem certifiedThreeSubtree178_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree178 ⟨238370684928, 240518168576, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree178_supported : certifiedThreeSubtree178.supported := by
  norm_num [certifiedThreeSubtree178, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree179 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285118591295) (70825237154))) (.split (.leaf 256 .earlyPair (.separate (285510918860) (70959593522))) (.leaf 512 .earlyPair (.separate (284965995699) (70786801651))))
theorem certifiedThreeSubtree179_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree179 ⟨206158430208, 210453397504, 103079215104, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree179_supported : certifiedThreeSubtree179.supported := by
  norm_num [certifiedThreeSubtree179, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree180 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285624158256) (70924019018))) (.leaf 512 .earlyPair (.separate (285068423419) (70764559023)))) (.split (.leaf 512 .earlyPair (.separate (285203045667) (70820753787))) (.leaf 512 .earlyPair (.separate (285433175604) (70865480639))))
theorem certifiedThreeSubtree180_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree180 ⟨210453397504, 214748364800, 103079215104, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree180_supported : certifiedThreeSubtree180.supported := by
  norm_num [certifiedThreeSubtree180, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree181 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285094079724) (70851828103))) (.leaf 512 .earlyPair (.separate (285334449732) (70890590510)))
theorem certifiedThreeSubtree181_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree181 ⟨206158430208, 210453397504, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree181_supported : certifiedThreeSubtree181.supported := by
  norm_num [certifiedThreeSubtree181, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree182 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285462617095) (70955426961))) (.leaf 1024 .earlyPair (.separate (285305795612) (70888806201)))
theorem certifiedThreeSubtree182_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree182 ⟨206158430208, 210453397504, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree182_supported : certifiedThreeSubtree182.supported := by
  norm_num [certifiedThreeSubtree182, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree183 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285567860371) (70922969710))) (.leaf 1024 .earlyPair (.separate (285400698895) (70857349339)))
theorem certifiedThreeSubtree183_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree183 ⟨210453397504, 214748364800, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree183_supported : certifiedThreeSubtree183.supported := by
  norm_num [certifiedThreeSubtree183, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree184 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285535738934) (70922231091))
theorem certifiedThreeSubtree184_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree184 ⟨210453397504, 212600881152, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree184_supported : certifiedThreeSubtree184.supported := by
  norm_num [certifiedThreeSubtree184, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree185 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285562317083) (70907849749))
theorem certifiedThreeSubtree185_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree185 ⟨212600881152, 214748364800, 115964116992, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree185_supported : certifiedThreeSubtree185.supported := by
  norm_num [certifiedThreeSubtree185, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree186 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285295290834) (70794799977))) (.leaf 512 .earlyPair (.separate (285515425156) (70827747806)))
theorem certifiedThreeSubtree186_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree186 ⟨214748364800, 219043332096, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree186_supported : certifiedThreeSubtree186.supported := by
  norm_num [certifiedThreeSubtree186, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree187 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285656535263) (70896818558))) (.leaf 1024 .earlyPair (.separate (285479266054) (70824896838)))
theorem certifiedThreeSubtree187_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree187 ⟨214748364800, 219043332096, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree187_supported : certifiedThreeSubtree187.supported := by
  norm_num [certifiedThreeSubtree187, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree188 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285728969721) (70866115813))) (.leaf 1024 .earlyPair (.separate (285541813961) (70787555247)))
theorem certifiedThreeSubtree188_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree188 ⟨219043332096, 223338299392, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree188_supported : certifiedThreeSubtree188.supported := by
  norm_num [certifiedThreeSubtree188, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree189 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285689584507) (70855100908))
theorem certifiedThreeSubtree189_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree189 ⟨219043332096, 221190815744, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree189_supported : certifiedThreeSubtree189.supported := by
  norm_num [certifiedThreeSubtree189, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree190 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285696640308) (70833522411))
theorem certifiedThreeSubtree190_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree190 ⟨221190815744, 223338299392, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree190_supported : certifiedThreeSubtree190.supported := by
  norm_num [certifiedThreeSubtree190, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree191 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285620714262) (70894506872))
theorem certifiedThreeSubtree191_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree191 ⟨214748364800, 216895848448, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree191_supported : certifiedThreeSubtree191.supported := by
  norm_num [certifiedThreeSubtree191, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree192 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285637421308) (70872877407))
theorem certifiedThreeSubtree192_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree192 ⟨216895848448, 219043332096, 111669149696, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree192_supported : certifiedThreeSubtree192.supported := by
  norm_num [certifiedThreeSubtree192, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
