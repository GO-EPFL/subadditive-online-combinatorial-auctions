import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1387 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213456239118) (33863872752))
theorem certifiedThreeSubtree1387_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1387 ⟨173946175488, 175019917312, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1387_supported : certifiedThreeSubtree1387.supported := by
  norm_num [certifiedThreeSubtree1387, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1388 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213535228439) (33845012492))
theorem certifiedThreeSubtree1388_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1388 ⟨173946175488, 175019917312, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1388_supported : certifiedThreeSubtree1388.supported := by
  norm_num [certifiedThreeSubtree1388, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1389 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213588332796) (33849989572))
theorem certifiedThreeSubtree1389_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1389 ⟨175019917312, 176093659136, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1389_supported : certifiedThreeSubtree1389.supported := by
  norm_num [certifiedThreeSubtree1389, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1390 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213666908962) (33830970980))
theorem certifiedThreeSubtree1390_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1390 ⟨175019917312, 176093659136, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1390_supported : certifiedThreeSubtree1390.supported := by
  norm_num [certifiedThreeSubtree1390, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1391 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213614025145) (33826107022))
theorem certifiedThreeSubtree1391_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1391 ⟨173946175488, 175019917312, 173946175488, 175019917312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1391_supported : certifiedThreeSubtree1391.supported := by
  norm_num [certifiedThreeSubtree1391, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1392 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213835926133) (33818541697))
theorem certifiedThreeSubtree1392_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1392 ⟨173946175488, 175019917312, 175019917312, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1392_supported : certifiedThreeSubtree1392.supported := by
  norm_num [certifiedThreeSubtree1392, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1393 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213888598452) (33823258625))) (.leaf 1024 .earlyPair (.coupled (213966765325) (33804127644)))
theorem certifiedThreeSubtree1393_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1393 ⟨175019917312, 176093659136, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1393_supported : certifiedThreeSubtree1393.supported := by
  norm_num [certifiedThreeSubtree1393, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1394 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213648909533) (33827218342))) (.leaf 1024 .earlyPair (.coupled (213727928760) (33808471192)))
theorem certifiedThreeSubtree1394_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1394 ⟨171798691840, 172872433664, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1394_supported : certifiedThreeSubtree1394.supported := by
  norm_num [certifiedThreeSubtree1394, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1395 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213782371586) (33813613142))) (.leaf 1024 .earlyPair (.coupled (213860975236) (33794706535)))
theorem certifiedThreeSubtree1395_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1395 ⟨172872433664, 173946175488, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1395_supported : certifiedThreeSubtree1395.supported := by
  norm_num [certifiedThreeSubtree1395, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1396 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213771118490) (33798439446))
theorem certifiedThreeSubtree1396_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1396 ⟨171798691840, 172872433664, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1396_supported : certifiedThreeSubtree1396.supported := by
  norm_num [certifiedThreeSubtree1396, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1397 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213903411963) (33784387944))
theorem certifiedThreeSubtree1397_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1397 ⟨172872433664, 173946175488, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1397_supported : certifiedThreeSubtree1397.supported := by
  norm_num [certifiedThreeSubtree1397, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1398 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213878300723) (33808167014))
theorem certifiedThreeSubtree1398_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1398 ⟨173946175488, 175019917312, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1398_supported : certifiedThreeSubtree1398.supported := by
  norm_num [certifiedThreeSubtree1398, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1399 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214008401453) (33793471615))
theorem certifiedThreeSubtree1399_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1399 ⟨175019917312, 176093659136, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1399_supported : certifiedThreeSubtree1399.supported := by
  norm_num [certifiedThreeSubtree1399, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1400 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214034200467) (33769858409))
theorem certifiedThreeSubtree1400_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1400 ⟨173946175488, 175019917312, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1400_supported : certifiedThreeSubtree1400.supported := by
  norm_num [certifiedThreeSubtree1400, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1401 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214163502051) (33754858034))
theorem certifiedThreeSubtree1401_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1401 ⟨175019917312, 176093659136, 178241142784, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1401_supported : certifiedThreeSubtree1401.supported := by
  norm_num [certifiedThreeSubtree1401, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1402 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213718914093) (33835623854))
theorem certifiedThreeSubtree1402_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1402 ⟨176093659136, 177167400960, 171798691840, 172872433664⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1402_supported : certifiedThreeSubtree1402.supported := by
  norm_num [certifiedThreeSubtree1402, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1403 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213940394547) (33827765724))
theorem certifiedThreeSubtree1403_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1403 ⟨176093659136, 177167400960, 172872433664, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1403_supported : certifiedThreeSubtree1403.supported := by
  norm_num [certifiedThreeSubtree1403, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
