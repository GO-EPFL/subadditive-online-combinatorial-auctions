import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1101 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214179342294) (33914697633))
theorem certifiedThreeSubtree1101_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1101 ⟨195957882880, 196494753792, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1101_supported : certifiedThreeSubtree1101.supported := by
  norm_num [certifiedThreeSubtree1101, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1102 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214160251546) (33925782681))
theorem certifiedThreeSubtree1102_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1102 ⟨196494753792, 197031624704, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1102_supported : certifiedThreeSubtree1102.supported := by
  norm_num [certifiedThreeSubtree1102, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1103 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214216089060) (33915919442))
theorem certifiedThreeSubtree1103_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1103 ⟨197031624704, 197568495616, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1103_supported : certifiedThreeSubtree1103.supported := by
  norm_num [certifiedThreeSubtree1103, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1104 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214235333933) (33904871677))
theorem certifiedThreeSubtree1104_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1104 ⟨196494753792, 197031624704, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1104_supported : certifiedThreeSubtree1104.supported := by
  norm_num [certifiedThreeSubtree1104, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1105 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214504997754) (33921286218))
theorem certifiedThreeSubtree1105_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1105 ⟨197031624704, 197568495616, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1105_supported : certifiedThreeSubtree1105.supported := by
  norm_num [certifiedThreeSubtree1105, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1106 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285325232681) (71110452069))
theorem certifiedThreeSubtree1106_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1106 ⟨193273528320, 193810399232, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1106_supported : certifiedThreeSubtree1106.supported := by
  norm_num [certifiedThreeSubtree1106, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1107 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285389882094) (71120467362))
theorem certifiedThreeSubtree1107_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1107 ⟨193810399232, 194347270144, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1107_supported : certifiedThreeSubtree1107.supported := by
  norm_num [certifiedThreeSubtree1107, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1108 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214046195169) (33921142821))
theorem certifiedThreeSubtree1108_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1108 ⟨193273528320, 193810399232, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1108_supported : certifiedThreeSubtree1108.supported := by
  norm_num [certifiedThreeSubtree1108, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1109 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214103494148) (33911702113))
theorem certifiedThreeSubtree1109_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1109 ⟨193810399232, 194347270144, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1109_supported : certifiedThreeSubtree1109.supported := by
  norm_num [certifiedThreeSubtree1109, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1110 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214085003709) (33922875071))
theorem certifiedThreeSubtree1110_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1110 ⟨194347270144, 194884141056, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1110_supported : certifiedThreeSubtree1110.supported := by
  norm_num [certifiedThreeSubtree1110, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1111 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214141812242) (33913292339))
theorem certifiedThreeSubtree1111_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1111 ⟨194884141056, 195421011968, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1111_supported : certifiedThreeSubtree1111.supported := by
  norm_num [certifiedThreeSubtree1111, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1112 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214160458507) (33902157146))
theorem certifiedThreeSubtree1112_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1112 ⟨194347270144, 194884141056, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1112_supported : certifiedThreeSubtree1112.supported := by
  norm_num [certifiedThreeSubtree1112, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1113 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214430851984) (33918905677))
theorem certifiedThreeSubtree1113_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1113 ⟨194884141056, 195421011968, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1113_supported : certifiedThreeSubtree1113.supported := by
  norm_num [certifiedThreeSubtree1113, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1114 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214121838893) (33900522751))
theorem certifiedThreeSubtree1114_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1114 ⟨193273528320, 193810399232, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1114_supported : certifiedThreeSubtree1114.supported := by
  norm_num [certifiedThreeSubtree1114, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1115 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214392602627) (33917440157))
theorem certifiedThreeSubtree1115_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1115 ⟨193810399232, 194347270144, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1115_supported : certifiedThreeSubtree1115.supported := by
  norm_num [certifiedThreeSubtree1115, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1116 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214340875789) (33890734702))) (.leaf 1024 .earlyPair (.coupled (214467869878) (33896672678)))
theorem certifiedThreeSubtree1116_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1116 ⟨193273528320, 194347270144, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1116_supported : certifiedThreeSubtree1116.supported := by
  norm_num [certifiedThreeSubtree1116, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1117 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214379318879) (33892240524))) (.leaf 1024 .earlyPair (.coupled (214505933344) (33898041692)))
theorem certifiedThreeSubtree1117_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1117 ⟨194347270144, 195421011968, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1117_supported : certifiedThreeSubtree1117.supported := by
  norm_num [certifiedThreeSubtree1117, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
