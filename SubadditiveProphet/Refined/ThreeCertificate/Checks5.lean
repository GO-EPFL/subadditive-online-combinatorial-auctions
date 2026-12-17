import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree107 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284503168037) (70882461487))) (.split (.leaf 256 .earlyPair (.separate (284881869259) (71004488163))) (.leaf 512 .earlyPair (.separate (284382788872) (70847571002))))
theorem certifiedThreeSubtree107_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree107 ⟨188978561024, 193273528320, 120259084288, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree107_supported : certifiedThreeSubtree107.supported := by
  norm_num [certifiedThreeSubtree107, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree108 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285066342847) (71008903735))) (.leaf 512 .earlyPair (.separate (284555385884) (70843963347)))) (.split (.leaf 512 .earlyPair (.separate (284663237271) (70897654563))) (.leaf 512 .earlyPair (.separate (284935922818) (70952189312))))
theorem certifiedThreeSubtree108_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree108 ⟨193273528320, 197568495616, 120259084288, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree108_supported : certifiedThreeSubtree108.supported := by
  norm_num [certifiedThreeSubtree108, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree109 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284483669013) (70912666698))) (.leaf 512 .earlyPair (.separate (284767704844) (70957331311)))
theorem certifiedThreeSubtree109_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree109 ⟨188978561024, 193273528320, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree109_supported : certifiedThreeSubtree109.supported := by
  norm_num [certifiedThreeSubtree109, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree110 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284868765930) (71023799113))) (.leaf 1024 .earlyPair (.separate (284755871104) (70962902826)))
theorem certifiedThreeSubtree110_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree110 ⟨188978561024, 193273528320, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree110_supported : certifiedThreeSubtree110.supported := by
  norm_num [certifiedThreeSubtree110, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree111 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285043928408) (71007003484))) (.leaf 1024 .earlyPair (.separate (284919640666) (70949156527)))
theorem certifiedThreeSubtree111_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree111 ⟨193273528320, 197568495616, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree111_supported : certifiedThreeSubtree111.supported := by
  norm_num [certifiedThreeSubtree111, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree112 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285028081366) (71014254967))
theorem certifiedThreeSubtree112_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree112 ⟨193273528320, 195421011968, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree112_supported : certifiedThreeSubtree112.supported := by
  norm_num [certifiedThreeSubtree112, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree113 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285096572810) (71006267360))
theorem certifiedThreeSubtree113_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree113 ⟨195421011968, 197568495616, 133143986176, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree113_supported : certifiedThreeSubtree113.supported := by
  norm_num [certifiedThreeSubtree113, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree114 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284824556897) (70884528809))) (.leaf 512 .earlyPair (.separate (285086191129) (70932657740)))
theorem certifiedThreeSubtree114_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree114 ⟨197568495616, 201863462912, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree114_supported : certifiedThreeSubtree114.supported := by
  norm_num [certifiedThreeSubtree114, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree115 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285201024936) (70992251060))) (.leaf 1024 .earlyPair (.separate (285065627566) (70935431175)))
theorem certifiedThreeSubtree115_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree115 ⟨197568495616, 201863462912, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree115_supported : certifiedThreeSubtree115.supported := by
  norm_num [certifiedThreeSubtree115, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree116 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285340459956) (70979386584))) (.leaf 1024 .earlyPair (.separate (285194222379) (70910571589)))
theorem certifiedThreeSubtree116_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree116 ⟨201863462912, 206158430208, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree116_supported : certifiedThreeSubtree116.supported := by
  norm_num [certifiedThreeSubtree116, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree117 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285316167474) (70976245106))
theorem certifiedThreeSubtree117_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree117 ⟨201863462912, 204010946560, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree117_supported : certifiedThreeSubtree117.supported := by
  norm_num [certifiedThreeSubtree117, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree118 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285363192178) (70963840938))
theorem certifiedThreeSubtree118_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree118 ⟨204010946560, 206158430208, 124554051584, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree118_supported : certifiedThreeSubtree118.supported := by
  norm_num [certifiedThreeSubtree118, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree119 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285180874675) (70995534101))
theorem certifiedThreeSubtree119_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree119 ⟨197568495616, 199715979264, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree119_supported : certifiedThreeSubtree119.supported := by
  norm_num [certifiedThreeSubtree119, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree120 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285238498802) (70986363671))
theorem certifiedThreeSubtree120_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree120 ⟨199715979264, 201863462912, 128849018880, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree120_supported : certifiedThreeSubtree120.supported := by
  norm_num [certifiedThreeSubtree120, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree121 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285280005395) (71010840701))
theorem certifiedThreeSubtree121_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree121 ⟨197568495616, 199715979264, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree121_supported : certifiedThreeSubtree121.supported := by
  norm_num [certifiedThreeSubtree121, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree122 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285470958622) (71072083846))) (.leaf 1024 .earlyPair (.separate (285205565921) (70993757156)))
theorem certifiedThreeSubtree122_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree122 ⟨197568495616, 199715979264, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree122_supported : certifiedThreeSubtree122.supported := by
  norm_num [certifiedThreeSubtree122, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree123 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285540372314) (71068376666))) (.leaf 1024 .earlyPair (.separate (285272229442) (70979807448)))
theorem certifiedThreeSubtree123_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree123 ⟨199715979264, 201863462912, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree123_supported : certifiedThreeSubtree123.supported := by
  norm_num [certifiedThreeSubtree123, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree124 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285330920925) (71014286329))) (.leaf 1024 .earlyPair (.separate (285454501925) (71032691118)))
theorem certifiedThreeSubtree124_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree124 ⟨199715979264, 201863462912, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree124_supported : certifiedThreeSubtree124.supported := by
  norm_num [certifiedThreeSubtree124, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree125 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285412847072) (70990996608))
theorem certifiedThreeSubtree125_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree125 ⟨201863462912, 204010946560, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree125_supported : certifiedThreeSubtree125.supported := by
  norm_num [certifiedThreeSubtree125, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree126 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285605463963) (71058389337))) (.leaf 1024 .earlyPair (.separate (285334602150) (70970909224)))
theorem certifiedThreeSubtree126_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree126 ⟨201863462912, 204010946560, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree126_supported : certifiedThreeSubtree126.supported := by
  norm_num [certifiedThreeSubtree126, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree127 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285666279841) (71040640249))) (.leaf 1024 .earlyPair (.separate (285392729603) (70960931081)))
theorem certifiedThreeSubtree127_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree127 ⟨204010946560, 206158430208, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree127_supported : certifiedThreeSubtree127.supported := by
  norm_num [certifiedThreeSubtree127, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree128 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285454752428) (70989157204))) (.leaf 1024 .earlyPair (.separate (285573178023) (71012920260)))
theorem certifiedThreeSubtree128_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree128 ⟨204010946560, 206158430208, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree128_supported : certifiedThreeSubtree128.supported := by
  norm_num [certifiedThreeSubtree128, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
