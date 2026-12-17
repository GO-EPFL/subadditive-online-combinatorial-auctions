import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1234 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214657383880) (33865713075))
theorem certifiedThreeSubtree1234_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1234 ⟨197568495616, 198642237440, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1234_supported : certifiedThreeSubtree1234.supported := by
  norm_num [certifiedThreeSubtree1234, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1235 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214692024763) (33866216835))
theorem certifiedThreeSubtree1235_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1235 ⟨198642237440, 199715979264, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1235_supported : certifiedThreeSubtree1235.supported := by
  norm_num [certifiedThreeSubtree1235, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1236 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214765945729) (33844891285))
theorem certifiedThreeSubtree1236_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1236 ⟨198642237440, 199715979264, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1236_supported : certifiedThreeSubtree1236.supported := by
  norm_num [certifiedThreeSubtree1236, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1237 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214731479936) (33844479146))
theorem certifiedThreeSubtree1237_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1237 ⟨197568495616, 198642237440, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1237_supported : certifiedThreeSubtree1237.supported := by
  norm_num [certifiedThreeSubtree1237, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1238 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214805417328) (33823214073))
theorem certifiedThreeSubtree1238_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1238 ⟨197568495616, 198642237440, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1238_supported : certifiedThreeSubtree1238.supported := by
  norm_num [certifiedThreeSubtree1238, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1239 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214839709292) (33823535090))
theorem certifiedThreeSubtree1239_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1239 ⟨198642237440, 199715979264, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1239_supported : certifiedThreeSubtree1239.supported := by
  norm_num [certifiedThreeSubtree1239, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1240 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215056758695) (33812723287))
theorem certifiedThreeSubtree1240_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1240 ⟨198642237440, 199715979264, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1240_supported : certifiedThreeSubtree1240.supported := by
  norm_num [certifiedThreeSubtree1240, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1241 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214799651001) (33845128164))
theorem certifiedThreeSubtree1241_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1241 ⟨199715979264, 200789721088, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1241_supported : certifiedThreeSubtree1241.supported := by
  norm_num [certifiedThreeSubtree1241, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1242 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214873242412) (33823681666))
theorem certifiedThreeSubtree1242_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1242 ⟨199715979264, 200789721088, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1242_supported : certifiedThreeSubtree1242.supported := by
  norm_num [certifiedThreeSubtree1242, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1243 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214906020995) (33823655194))
theorem certifiedThreeSubtree1243_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1243 ⟨200789721088, 201863462912, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1243_supported : certifiedThreeSubtree1243.supported := by
  norm_num [certifiedThreeSubtree1243, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1244 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215122755628) (33812605285))
theorem certifiedThreeSubtree1244_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1244 ⟨200789721088, 201863462912, 151397597184, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1244_supported : certifiedThreeSubtree1244.supported := by
  norm_num [certifiedThreeSubtree1244, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1245 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215090133485) (33812750342))) (.leaf 1024 .earlyPair (.coupled (215163387507) (33791222358)))
theorem certifiedThreeSubtree1245_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1245 ⟨199715979264, 200789721088, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1245_supported : certifiedThreeSubtree1245.supported := by
  norm_num [certifiedThreeSubtree1245, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1246 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215155419550) (33798178017))
theorem certifiedThreeSubtree1246_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1246 ⟨200789721088, 201863462912, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1246_supported : certifiedThreeSubtree1246.supported := by
  norm_num [certifiedThreeSubtree1246, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1247 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214717831667) (33888243560))
theorem certifiedThreeSubtree1247_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1247 ⟨201863462912, 202937204736, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1247_supported : certifiedThreeSubtree1247.supported := by
  norm_num [certifiedThreeSubtree1247, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1248 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214791391785) (33866677281))
theorem certifiedThreeSubtree1248_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1248 ⟨201863462912, 202937204736, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1248_supported : certifiedThreeSubtree1248.supported := by
  norm_num [certifiedThreeSubtree1248, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1249 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214823010368) (33866484908))
theorem certifiedThreeSubtree1249_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1249 ⟨202937204736, 204010946560, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1249_supported : certifiedThreeSubtree1249.supported := by
  norm_num [certifiedThreeSubtree1249, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1250 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214896247637) (33844800829))
theorem certifiedThreeSubtree1250_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1250 ⟨202937204736, 204010946560, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1250_supported : certifiedThreeSubtree1250.supported := by
  norm_num [certifiedThreeSubtree1250, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
