import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1217 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214307089227) (33906856868))
theorem certifiedThreeSubtree1217_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1217 ⟨198642237440, 199179108352, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1217_supported : certifiedThreeSubtree1217.supported := by
  norm_num [certifiedThreeSubtree1217, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1218 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214576037702) (33922942267))
theorem certifiedThreeSubtree1218_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1218 ⟨199179108352, 199715979264, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1218_supported : certifiedThreeSubtree1218.supported := by
  norm_num [certifiedThreeSubtree1218, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1219 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214271599238) (33905954724))
theorem certifiedThreeSubtree1219_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1219 ⟨197568495616, 198105366528, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1219_supported : certifiedThreeSubtree1219.supported := by
  norm_num [certifiedThreeSubtree1219, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1220 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214540903650) (33922204091))
theorem certifiedThreeSubtree1220_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1220 ⟨198105366528, 198642237440, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1220_supported : certifiedThreeSubtree1220.supported := by
  norm_num [certifiedThreeSubtree1220, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1221 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214489941767) (33895658829))) (.leaf 1024 .earlyPair (.coupled (214615438001) (33901055724)))
theorem certifiedThreeSubtree1221_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1221 ⟨197568495616, 198642237440, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1221_supported : certifiedThreeSubtree1221.supported := by
  norm_num [certifiedThreeSubtree1221, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1222 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214525263044) (33896436593))) (.leaf 1024 .earlyPair (.coupled (214650393223) (33901700785)))
theorem certifiedThreeSubtree1222_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1222 ⟨198642237440, 199715979264, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1222_supported : certifiedThreeSubtree1222.supported := by
  norm_num [certifiedThreeSubtree1222, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1223 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214617945594) (33887511519))
theorem certifiedThreeSubtree1223_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1223 ⟨198642237440, 199715979264, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1223_supported : certifiedThreeSubtree1223.supported := by
  norm_num [certifiedThreeSubtree1223, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1224 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214341808495) (33907579484))
theorem certifiedThreeSubtree1224_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1224 ⟨199715979264, 200252850176, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1224_supported : certifiedThreeSubtree1224.supported := by
  norm_num [certifiedThreeSubtree1224, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1225 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214610404561) (33923502116))
theorem certifiedThreeSubtree1225_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1225 ⟨200252850176, 200789721088, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1225_supported : certifiedThreeSubtree1225.supported := by
  norm_num [certifiedThreeSubtree1225, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1226 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214559815499) (33897035865))) (.leaf 1024 .earlyPair (.coupled (214684582971) (33902168311)))
theorem certifiedThreeSubtree1226_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1226 ⟨199715979264, 200789721088, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1226_supported : certifiedThreeSubtree1226.supported := by
  norm_num [certifiedThreeSubtree1226, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1227 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214593603695) (33897458008))) (.leaf 1024 .earlyPair (.coupled (214718011698) (33902459728)))
theorem certifiedThreeSubtree1227_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1227 ⟨200789721088, 201863462912, 146028888064, 147102629888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1227_supported : certifiedThreeSubtree1227.supported := by
  norm_num [certifiedThreeSubtree1227, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1228 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214685292778) (33888174133))
theorem certifiedThreeSubtree1228_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1228 ⟨200789721088, 201863462912, 147102629888, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1228_supported : certifiedThreeSubtree1228.supported := by
  norm_num [certifiedThreeSubtree1228, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1229 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214651998917) (33887930566))
theorem certifiedThreeSubtree1229_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1229 ⟨199715979264, 200789721088, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1229_supported : certifiedThreeSubtree1229.supported := by
  norm_num [certifiedThreeSubtree1229, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1230 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214725903351) (33866544583))
theorem certifiedThreeSubtree1230_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1230 ⟨199715979264, 200789721088, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1230_supported : certifiedThreeSubtree1230.supported := by
  norm_num [certifiedThreeSubtree1230, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1231 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214759024263) (33866697598))
theorem certifiedThreeSubtree1231_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1231 ⟨200789721088, 201863462912, 148176371712, 149250113536⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1231_supported : certifiedThreeSubtree1231.supported := by
  norm_num [certifiedThreeSubtree1231, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1232 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214832600145) (33845191164))
theorem certifiedThreeSubtree1232_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1232 ⟨200789721088, 201863462912, 149250113536, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1232_supported : certifiedThreeSubtree1232.supported := by
  norm_num [certifiedThreeSubtree1232, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1233 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214583128416) (33886915584))
theorem certifiedThreeSubtree1233_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1233 ⟨197568495616, 198642237440, 150323855360, 151397597184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1233_supported : certifiedThreeSubtree1233.supported := by
  norm_num [certifiedThreeSubtree1233, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
