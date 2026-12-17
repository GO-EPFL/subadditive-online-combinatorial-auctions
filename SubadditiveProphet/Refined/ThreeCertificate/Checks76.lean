import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1371 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215917672170) (33613226153))) (.leaf 1024 .earlyPair (.coupled (216020004367) (33590183075)))
theorem certifiedThreeSubtree1371_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1371 ⟨199715979264, 201863462912, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1371_supported : certifiedThreeSubtree1371.supported := by
  norm_num [certifiedThreeSubtree1371, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1372 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216346959948) (33589939246))) (.leaf 512 .earlyPair (.coupled (216589848403) (33596966535)))
theorem certifiedThreeSubtree1372_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1372 ⟨199715979264, 201863462912, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1372_supported : certifiedThreeSubtree1372.supported := by
  norm_num [certifiedThreeSubtree1372, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1373 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216283558524) (33592050968))) (.leaf 512 .earlyPair (.coupled (216527787824) (33599557404)))) (.split (.leaf 512 .earlyPair (.coupled (216426550497) (33548401590))) (.leaf 512 .earlyPair (.coupled (216670165298) (33555601406))))
theorem certifiedThreeSubtree1373_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1373 ⟨197568495616, 199715979264, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1373_supported : certifiedThreeSubtree1373.supported := by
  norm_num [certifiedThreeSubtree1373, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1374 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216489335647) (33545958280))) (.leaf 512 .earlyPair (.coupled (216731620114) (33552683590)))) (.leaf 1024 .earlyPair (.coupled (216661483641) (33523083345)))
theorem certifiedThreeSubtree1374_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1374 ⟨199715979264, 201863462912, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1374_supported : certifiedThreeSubtree1374.supported := by
  norm_num [certifiedThreeSubtree1374, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1375 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216407432940) (33587179073))) (.leaf 512 .earlyPair (.coupled (216649004180) (33593734151)))) (.split (.leaf 512 .earlyPair (.coupled (216549204166) (33542872278))) (.leaf 512 .earlyPair (.coupled (216790181660) (33549129944))))
theorem certifiedThreeSubtree1375_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1375 ⟨201863462912, 204010946560, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1375_supported : certifiedThreeSubtree1375.supported := by
  norm_num [certifiedThreeSubtree1375, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1376 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216606188548) (33539153098))) (.leaf 512 .earlyPair (.coupled (216845882013) (33544949807)))) (.leaf 1024 .earlyPair (.coupled (216774886059) (33515045152)))
theorem certifiedThreeSubtree1376_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1376 ⟨204010946560, 206158430208, 163208757248, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1376_supported : certifiedThreeSubtree1376.supported := by
  norm_num [certifiedThreeSubtree1376, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1377 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216719610204) (33519375345))) (.leaf 1024 .earlyPair (.coupled (216859825042) (33474619040)))
theorem certifiedThreeSubtree1377_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1377 ⟨201863462912, 204010946560, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1377_supported : certifiedThreeSubtree1377.supported := by
  norm_num [certifiedThreeSubtree1377, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1378 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216914534855) (33469979423))) (.leaf 1024 .earlyPair (.coupled (217053637637) (33424827236)))
theorem certifiedThreeSubtree1378_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1378 ⟨204010946560, 206158430208, 167503724544, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1378_supported : certifiedThreeSubtree1378.supported := by
  norm_num [certifiedThreeSubtree1378, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1379 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284526166736) (71190445119))) (.leaf 1024 .earlyPair (.coupled (213295290676) (33884270431)))
theorem certifiedThreeSubtree1379_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1379 ⟨171798691840, 172872433664, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1379_supported : certifiedThreeSubtree1379.supported := by
  norm_num [certifiedThreeSubtree1379, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1380 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213267275126) (33871626927))
theorem certifiedThreeSubtree1380_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1380 ⟨171798691840, 172872433664, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1380_supported : certifiedThreeSubtree1380.supported := by
  norm_num [certifiedThreeSubtree1380, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1381 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213322614497) (33877266115))
theorem certifiedThreeSubtree1381_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1381 ⟨172872433664, 173946175488, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1381_supported : certifiedThreeSubtree1381.supported := by
  norm_num [certifiedThreeSubtree1381, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1382 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213402023412) (33858566944))
theorem certifiedThreeSubtree1382_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1382 ⟨172872433664, 173946175488, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1382_supported : certifiedThreeSubtree1382.supported := by
  norm_num [certifiedThreeSubtree1382, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1383 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213346912355) (33853044342))
theorem certifiedThreeSubtree1383_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1383 ⟨171798691840, 172872433664, 173946175488, 175019917312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1383_supported : certifiedThreeSubtree1383.supported := by
  norm_num [certifiedThreeSubtree1383, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1384 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213426352814) (33834414768))
theorem certifiedThreeSubtree1384_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1384 ⟨171798691840, 172872433664, 175019917312, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1384_supported : certifiedThreeSubtree1384.supported := by
  norm_num [certifiedThreeSubtree1384, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1385 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213481237187) (33839821502))
theorem certifiedThreeSubtree1385_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1385 ⟨172872433664, 173946175488, 173946175488, 175019917312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1385_supported : certifiedThreeSubtree1385.supported := by
  norm_num [certifiedThreeSubtree1385, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1386 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213560256670) (33821030168))
theorem certifiedThreeSubtree1386_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1386 ⟨172872433664, 173946175488, 175019917312, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1386_supported : certifiedThreeSubtree1386.supported := by
  norm_num [certifiedThreeSubtree1386, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
