import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1118 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214474047536) (33884052877))
theorem certifiedThreeSubtree1118_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1118 ⟨194347270144, 195421011968, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1118_supported : certifiedThreeSubtree1118.supported := by
  norm_num [certifiedThreeSubtree1118, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1119 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214198288594) (33903606298))
theorem certifiedThreeSubtree1119_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1119 ⟨195421011968, 195957882880, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1119_supported : certifiedThreeSubtree1119.supported := by
  norm_num [certifiedThreeSubtree1119, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1120 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214468315447) (33920187212))
theorem certifiedThreeSubtree1120_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1120 ⟨195957882880, 196494753792, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1120_supported : certifiedThreeSubtree1120.supported := by
  norm_num [certifiedThreeSubtree1120, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1121 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214416974411) (33893562185))) (.leaf 1024 .earlyPair (.coupled (214543212712) (33899227575)))
theorem certifiedThreeSubtree1121_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1121 ⟨195421011968, 196494753792, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1121_supported : certifiedThreeSubtree1121.supported := by
  norm_num [certifiedThreeSubtree1121, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1122 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214453847130) (33894701142))) (.leaf 1024 .earlyPair (.coupled (214579712703) (33900231793)))
theorem certifiedThreeSubtree1122_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1122 ⟨196494753792, 197568495616, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1122_supported : certifiedThreeSubtree1122.supported := by
  norm_num [certifiedThreeSubtree1122, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1123 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214547542731) (33886141409))
theorem certifiedThreeSubtree1123_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1123 ⟨196494753792, 197568495616, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1123_supported : certifiedThreeSubtree1123.supported := by
  norm_num [certifiedThreeSubtree1123, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1124 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214511183999) (33885187664))
theorem certifiedThreeSubtree1124_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1124 ⟨195421011968, 196494753792, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1124_supported : certifiedThreeSubtree1124.supported := by
  norm_num [certifiedThreeSubtree1124, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1125 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214585797336) (33864171954))
theorem certifiedThreeSubtree1125_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1125 ⟨195421011968, 196494753792, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1125_supported : certifiedThreeSubtree1125.supported := by
  norm_num [certifiedThreeSubtree1125, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1126 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214621976241) (33865031917))
theorem certifiedThreeSubtree1126_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1126 ⟨196494753792, 197568495616, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1126_supported : certifiedThreeSubtree1126.supported := by
  norm_num [certifiedThreeSubtree1126, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1127 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214696249138) (33843890425))
theorem certifiedThreeSubtree1127_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1127 ⟨196494753792, 197568495616, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1127_supported : certifiedThreeSubtree1127.supported := by
  norm_num [certifiedThreeSubtree1127, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1128 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285262572118) (71021045146))) (.leaf 1024 .earlyPair (.separate (285388779847) (71047121334)))
theorem certifiedThreeSubtree1128_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1128 ⟨197568495616, 199715979264, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1128_supported : certifiedThreeSubtree1128.supported := by
  norm_num [certifiedThreeSubtree1128, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1129 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285249758998) (71023595922))
theorem certifiedThreeSubtree1129_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1129 ⟨197568495616, 198642237440, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1129_supported : certifiedThreeSubtree1129.supported := by
  norm_num [certifiedThreeSubtree1129, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1130 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285375059599) (71045987184))
theorem certifiedThreeSubtree1130_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1130 ⟨198642237440, 199715979264, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1130_supported : certifiedThreeSubtree1130.supported := by
  norm_num [certifiedThreeSubtree1130, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1131 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285317109439) (71015341423))
theorem certifiedThreeSubtree1131_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1131 ⟨199715979264, 200789721088, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1131_supported : certifiedThreeSubtree1131.supported := by
  norm_num [certifiedThreeSubtree1131, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1132 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285439799796) (71034543557))
theorem certifiedThreeSubtree1132_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1132 ⟨200789721088, 201863462912, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1132_supported : certifiedThreeSubtree1132.supported := by
  norm_num [certifiedThreeSubtree1132, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1133 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285560776179) (71074042546))
theorem certifiedThreeSubtree1133_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1133 ⟨199715979264, 200789721088, 139586437120, 140660178944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1133_supported : certifiedThreeSubtree1133.supported := by
  norm_num [certifiedThreeSubtree1133, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1134 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285455356896) (71049530913))
theorem certifiedThreeSubtree1134_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1134 ⟨199715979264, 200789721088, 140660178944, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1134_supported : certifiedThreeSubtree1134.supported := by
  norm_num [certifiedThreeSubtree1134, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
