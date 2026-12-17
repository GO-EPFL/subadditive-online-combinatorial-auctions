import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1489 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216147835126) (33594289534))) (.leaf 512 .earlyPair (.coupled (216394819193) (33602775653)))) (.leaf 1024 .earlyPair (.coupled (216326490899) (33573737167)))
theorem certifiedThreeSubtree1489_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1489 ⟨193273528320, 195421011968, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1489_supported : certifiedThreeSubtree1489.supported := by
  norm_num [certifiedThreeSubtree1489, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1490 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216393984395) (33572287797))) (.leaf 1024 .earlyPair (.coupled (216536550425) (33528595509)))
theorem certifiedThreeSubtree1490_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1490 ⟨195421011968, 197568495616, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1490_supported : certifiedThreeSubtree1490.supported := by
  norm_num [certifiedThreeSubtree1490, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1491 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216469677717) (33530380526))) (.leaf 1024 .earlyPair (.coupled (216612269248) (33486917517)))
theorem certifiedThreeSubtree1491_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1491 ⟨193273528320, 195421011968, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1491_supported : certifiedThreeSubtree1491.supported := by
  norm_num [certifiedThreeSubtree1491, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1492 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216678530394) (33484800620))) (.leaf 1024 .earlyPair (.coupled (216819929247) (33440905210)))
theorem certifiedThreeSubtree1492_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1492 ⟨195421011968, 197568495616, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1492_supported : certifiedThreeSubtree1492.supported := by
  norm_num [certifiedThreeSubtree1492, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1493 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216326948798) (33531958868))) (.leaf 1024 .earlyPair (.coupled (216470799764) (33489177475)))
theorem certifiedThreeSubtree1493_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1493 ⟨188978561024, 191126044672, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1493_supported : certifiedThreeSubtree1493.supported := by
  norm_num [certifiedThreeSubtree1493, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1494 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216543037304) (33488379806))) (.leaf 1024 .earlyPair (.coupled (216685652740) (33445146652)))
theorem certifiedThreeSubtree1494_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1494 ⟨191126044672, 193273528320, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1494_supported : certifiedThreeSubtree1494.supported := by
  norm_num [certifiedThreeSubtree1494, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1495 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216614041517) (33446284289))) (.leaf 512 .earlyPair (.coupled (217041963904) (33423832526)))
theorem certifiedThreeSubtree1495_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1495 ⟨188978561024, 191126044672, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1495_supported : certifiedThreeSubtree1495.supported := by
  norm_num [certifiedThreeSubtree1495, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1496 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217113012401) (33422242633))) (.leaf 512 .earlyPair (.coupled (217254340134) (33378713819)))
theorem certifiedThreeSubtree1496_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1496 ⟨191126044672, 193273528320, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1496_supported : certifiedThreeSubtree1496.supported := by
  norm_num [certifiedThreeSubtree1496, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1497 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216754270447) (33443350320))) (.leaf 512 .earlyPair (.coupled (217181080677) (33420001305)))
theorem certifiedThreeSubtree1497_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1497 ⟨193273528320, 195421011968, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1497_supported : certifiedThreeSubtree1497.supported := by
  norm_num [certifiedThreeSubtree1497, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1498 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217246203064) (33417118274))) (.leaf 512 .earlyPair (.coupled (217386352052) (33372943102)))
theorem certifiedThreeSubtree1498_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1498 ⟨195421011968, 197568495616, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1498_supported : certifiedThreeSubtree1498.supported := by
  norm_num [certifiedThreeSubtree1498, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1499 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217236737145) (33388326659))) (.leaf 1024 .earlyPair (.coupled (217439963385) (33340506023)))
theorem certifiedThreeSubtree1499_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1499 ⟨193273528320, 197568495616, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1499_supported : certifiedThreeSubtree1499.supported := by
  norm_num [certifiedThreeSubtree1499, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1500 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216600474598) (33526159875))) (.leaf 1024 .earlyPair (.coupled (216741854795) (33482038872)))
theorem certifiedThreeSubtree1500_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1500 ⟨197568495616, 199715979264, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1500_supported : certifiedThreeSubtree1500.supported := by
  norm_num [certifiedThreeSubtree1500, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1501 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216802275542) (33478641908))) (.leaf 1024 .earlyPair (.coupled (216942504189) (33434107110)))
theorem certifiedThreeSubtree1501_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1501 ⟨199715979264, 201863462912, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1501_supported : certifiedThreeSubtree1501.supported := by
  norm_num [certifiedThreeSubtree1501, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1502 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216882662852) (33437820982))) (.leaf 512 .earlyPair (.coupled (217308412895) (33413603112)))
theorem certifiedThreeSubtree1502_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1502 ⟨197568495616, 199715979264, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1502_supported : certifiedThreeSubtree1502.supported := by
  norm_num [certifiedThreeSubtree1502, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1503 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217367742831) (33409465152))) (.leaf 512 .earlyPair (.coupled (217506758106) (33364665894)))
theorem certifiedThreeSubtree1503_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1503 ⟨199715979264, 201863462912, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1503_supported : certifiedThreeSubtree1503.supported := by
  norm_num [certifiedThreeSubtree1503, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1504 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216999485344) (33429772845))) (.leaf 512 .earlyPair (.coupled (217424224660) (33404713512)))
theorem certifiedThreeSubtree1504_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1504 ⟨201863462912, 204010946560, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1504_supported : certifiedThreeSubtree1504.supported := by
  norm_num [certifiedThreeSubtree1504, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1505 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217477889411) (33399357120))) (.leaf 512 .earlyPair (.coupled (217615814000) (33353955185)))
theorem certifiedThreeSubtree1505_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1505 ⟨204010946560, 206158430208, 171798691840, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1505_supported : certifiedThreeSubtree1505.supported := by
  norm_num [certifiedThreeSubtree1505, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1506 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217475791846) (33371212388))) (.leaf 1024 .earlyPair (.coupled (217665485049) (33319747284)))
theorem certifiedThreeSubtree1506_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1506 ⟨201863462912, 206158430208, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1506_supported : certifiedThreeSubtree1506.supported := by
  norm_num [certifiedThreeSubtree1506, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1507 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217361982611) (33380999048))) (.leaf 1024 .earlyPair (.coupled (217558358656) (33331327760)))
theorem certifiedThreeSubtree1507_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1507 ⟨197568495616, 201863462912, 180388626432, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1507_supported : certifiedThreeSubtree1507.supported := by
  norm_num [certifiedThreeSubtree1507, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
