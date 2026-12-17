import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1135 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285486898061) (71041855498))
theorem certifiedThreeSubtree1135_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1135 ⟨200789721088, 201863462912, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1135_supported : certifiedThreeSubtree1135.supported := by
  norm_num [certifiedThreeSubtree1135, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1136 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285577065592) (71068285682))
theorem certifiedThreeSubtree1136_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1136 ⟨200789721088, 201863462912, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1136_supported : certifiedThreeSubtree1136.supported := by
  norm_num [certifiedThreeSubtree1136, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1137 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285493970888) (71087554850))
theorem certifiedThreeSubtree1137_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1137 ⟨197568495616, 198642237440, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1137_supported : certifiedThreeSubtree1137.supported := by
  norm_num [certifiedThreeSubtree1137, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1138 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285389069287) (71058018557))
theorem certifiedThreeSubtree1138_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1138 ⟨197568495616, 198642237440, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1138_supported : certifiedThreeSubtree1138.supported := by
  norm_num [certifiedThreeSubtree1138, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1139 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285422749182) (71053334187))
theorem certifiedThreeSubtree1139_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1139 ⟨198642237440, 199715979264, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1139_supported : certifiedThreeSubtree1139.supported := by
  norm_num [certifiedThreeSubtree1139, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1140 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285513371530) (71080421429))
theorem certifiedThreeSubtree1140_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1140 ⟨198642237440, 199715979264, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1140_supported : certifiedThreeSubtree1140.supported := by
  norm_num [certifiedThreeSubtree1140, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1141 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285479922715) (71084791038))
theorem certifiedThreeSubtree1141_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1141 ⟨197568495616, 198642237440, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1141_supported : certifiedThreeSubtree1141.supported := by
  norm_num [certifiedThreeSubtree1141, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1142 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285379017214) (71065141983))
theorem certifiedThreeSubtree1142_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1142 ⟨197568495616, 198105366528, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1142_supported : certifiedThreeSubtree1142.supported := by
  norm_num [certifiedThreeSubtree1142, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1143 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285441256016) (71076117962))
theorem certifiedThreeSubtree1143_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1143 ⟨198105366528, 198642237440, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1143_supported : certifiedThreeSubtree1143.supported := by
  norm_num [certifiedThreeSubtree1143, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1144 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285412649211) (71058287288))
theorem certifiedThreeSubtree1144_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1144 ⟨198642237440, 199179108352, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1144_supported : certifiedThreeSubtree1144.supported := by
  norm_num [certifiedThreeSubtree1144, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1145 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285474236978) (71070585495))
theorem certifiedThreeSubtree1145_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1145 ⟨199179108352, 199715979264, 143881404416, 144955146240⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1145_supported : certifiedThreeSubtree1145.supported := by
  norm_num [certifiedThreeSubtree1145, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1146 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285503055636) (71085415575))
theorem certifiedThreeSubtree1146_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1146 ⟨198642237440, 199179108352, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1146_supported : certifiedThreeSubtree1146.supported := by
  norm_num [certifiedThreeSubtree1146, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1147 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285564418485) (71097215480))
theorem certifiedThreeSubtree1147_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1147 ⟨199179108352, 199715979264, 144955146240, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1147_supported : certifiedThreeSubtree1147.supported := by
  norm_num [certifiedThreeSubtree1147, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1148 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285545750611) (71076079202))
theorem certifiedThreeSubtree1148_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1148 ⟨199715979264, 200789721088, 141733920768, 142807662592⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1148_supported : certifiedThreeSubtree1148.supported := by
  norm_num [certifiedThreeSubtree1148, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1149 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285445209346) (71054572443))
theorem certifiedThreeSubtree1149_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1149 ⟨199715979264, 200252850176, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1149_supported : certifiedThreeSubtree1149.supported := by
  norm_num [certifiedThreeSubtree1149, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1150 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285506150150) (71063642939))
theorem certifiedThreeSubtree1150_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1150 ⟨200252850176, 200789721088, 142807662592, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1150_supported : certifiedThreeSubtree1150.supported := by
  norm_num [certifiedThreeSubtree1150, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
