import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1353 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215341594764) (33733526561))
theorem certifiedThreeSubtree1353_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1353 ⟨199715979264, 200789721088, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1353_supported : certifiedThreeSubtree1353.supported := by
  norm_num [certifiedThreeSubtree1353, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1354 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215589093316) (33721587602))
theorem certifiedThreeSubtree1354_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1354 ⟨200789721088, 201863462912, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1354_supported : certifiedThreeSubtree1354.supported := by
  norm_num [certifiedThreeSubtree1354, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1355 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215275712267) (33734097711))
theorem certifiedThreeSubtree1355_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1355 ⟨197568495616, 198642237440, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1355_supported : certifiedThreeSubtree1355.supported := by
  norm_num [certifiedThreeSubtree1355, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1356 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215525003730) (33722728398))
theorem certifiedThreeSubtree1356_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1356 ⟨198642237440, 199715979264, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1356_supported : certifiedThreeSubtree1356.supported := by
  norm_num [certifiedThreeSubtree1356, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1357 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215564515256) (33701470312))) (.leaf 1024 .earlyPair (.coupled (215669875256) (33679375104)))
theorem certifiedThreeSubtree1357_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1357 ⟨197568495616, 199715979264, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1357_supported : certifiedThreeSubtree1357.supported := by
  norm_num [certifiedThreeSubtree1357, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1358 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215629769116) (33700492849))) (.leaf 1024 .earlyPair (.coupled (215733321212) (33677891792)))
theorem certifiedThreeSubtree1358_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1358 ⟨199715979264, 201863462912, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1358_supported : certifiedThreeSubtree1358.supported := by
  norm_num [certifiedThreeSubtree1358, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1359 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215774017995) (33656913104))) (.leaf 1024 .earlyPair (.coupled (215876956527) (33634089564)))
theorem certifiedThreeSubtree1359_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1359 ⟨199715979264, 201863462912, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1359_supported : certifiedThreeSubtree1359.supported := by
  norm_num [certifiedThreeSubtree1359, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1360 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215404498087) (33732281019))
theorem certifiedThreeSubtree1360_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1360 ⟨201863462912, 202937204736, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1360_supported : certifiedThreeSubtree1360.supported := by
  norm_num [certifiedThreeSubtree1360, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1361 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215650227628) (33719781213))
theorem certifiedThreeSubtree1361_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1361 ⟨202937204736, 204010946560, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1361_supported : certifiedThreeSubtree1361.supported := by
  norm_num [certifiedThreeSubtree1361, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1362 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215692056931) (33698847770))) (.leaf 1024 .earlyPair (.coupled (215793824165) (33675748859)))
theorem certifiedThreeSubtree1362_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1362 ⟨201863462912, 204010946560, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1362_supported : certifiedThreeSubtree1362.supported := by
  norm_num [certifiedThreeSubtree1362, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1363 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215751412381) (33696545053))) (.leaf 1024 .earlyPair (.coupled (215851417223) (33672956105)))
theorem certifiedThreeSubtree1363_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1363 ⟨204010946560, 206158430208, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1363_supported : certifiedThreeSubtree1363.supported := by
  norm_num [certifiedThreeSubtree1363, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1364 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215894407753) (33652295953))) (.leaf 1024 .earlyPair (.coupled (215993820162) (33628494099)))
theorem certifiedThreeSubtree1364_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1364 ⟨204010946560, 206158430208, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1364_supported : certifiedThreeSubtree1364.supported := by
  norm_num [certifiedThreeSubtree1364, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1365 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215835673042) (33654930395))) (.leaf 1024 .earlyPair (.coupled (215936837405) (33631613831)))
theorem certifiedThreeSubtree1365_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1365 ⟨201863462912, 204010946560, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1365_supported : certifiedThreeSubtree1365.supported := by
  norm_num [certifiedThreeSubtree1365, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1366 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215978703760) (33610909601))) (.leaf 1024 .earlyPair (.coupled (216079272277) (33587378288)))
theorem certifiedThreeSubtree1366_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1366 ⟨201863462912, 204010946560, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1366_supported : certifiedThreeSubtree1366.supported := by
  norm_num [certifiedThreeSubtree1366, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1367 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216036826853) (33607947108))) (.leaf 1024 .earlyPair (.coupled (216135653787) (33583935175)))
theorem certifiedThreeSubtree1367_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1367 ⟨204010946560, 206158430208, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1367_supported : certifiedThreeSubtree1367.supported := by
  norm_num [certifiedThreeSubtree1367, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1368 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216465010314) (33583780042))) (.leaf 512 .earlyPair (.coupled (216705287430) (33589869670)))
theorem certifiedThreeSubtree1368_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1368 ⟨204010946560, 206158430208, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1368_supported : certifiedThreeSubtree1368.supported := by
  norm_num [certifiedThreeSubtree1368, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1369 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215709409195) (33658234206))) (.leaf 1024 .earlyPair (.coupled (215814144744) (33635911585)))
theorem certifiedThreeSubtree1369_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1369 ⟨197568495616, 199715979264, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1369_supported : certifiedThreeSubtree1369.supported := by
  norm_num [certifiedThreeSubtree1369, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1370 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215853698946) (33614887044))) (.leaf 1024 .earlyPair (.coupled (215957817430) (33592340013)))
theorem certifiedThreeSubtree1370_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1370 ⟨197568495616, 199715979264, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1370_supported : certifiedThreeSubtree1370.supported := by
  norm_num [certifiedThreeSubtree1370, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
