import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1472 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216135256667) (33466329517))) (.leaf 1024 .earlyPair (.coupled (216378287001) (33429731323)))
theorem certifiedThreeSubtree1472_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1472 ⟨171798691840, 176093659136, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1472_supported : certifiedThreeSubtree1472.supported := by
  norm_num [certifiedThreeSubtree1472, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1473 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216324667165) (33473994398))) (.leaf 1024 .earlyPair (.coupled (216559779208) (33435177731)))
theorem certifiedThreeSubtree1473_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1473 ⟨176093659136, 180388626432, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1473_supported : certifiedThreeSubtree1473.supported := by
  norm_num [certifiedThreeSubtree1473, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1474 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216615978958) (33391509815))) (.leaf 1024 .earlyPair (.coupled (216848452480) (33351711762)))
theorem certifiedThreeSubtree1474_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1474 ⟨176093659136, 180388626432, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1474_supported : certifiedThreeSubtree1474.supported := by
  norm_num [certifiedThreeSubtree1474, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1475 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216004541581) (33526856337))) (.leaf 1024 .earlyPair (.coupled (216151064831) (33485512890)))
theorem certifiedThreeSubtree1475_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1475 ⟨180388626432, 182536110080, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1475_supported : certifiedThreeSubtree1475.supported := by
  norm_num [certifiedThreeSubtree1475, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1476 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216235691455) (33487478800))) (.leaf 512 .earlyPair (.coupled (216666125301) (33466639357)))
theorem certifiedThreeSubtree1476_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1476 ⟨182536110080, 184683593728, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1476_supported : certifiedThreeSubtree1476.supported := by
  norm_num [certifiedThreeSubtree1476, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1477 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216582128860) (33465160906))) (.leaf 512 .earlyPair (.coupled (216727251798) (33423474042)))) (.leaf 1024 .earlyPair (.coupled (216728499900) (33437776775)))
theorem certifiedThreeSubtree1477_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1477 ⟨180388626432, 184683593728, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1477_supported : certifiedThreeSubtree1477.supported := by
  norm_num [certifiedThreeSubtree1477, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1478 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216746982495) (33467418564))) (.leaf 512 .earlyPair (.coupled (216890784902) (33425017715)))) (.leaf 1024 .earlyPair (.coupled (216884761933) (33437616652)))
theorem certifiedThreeSubtree1478_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1478 ⟨184683593728, 188978561024, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1478_supported : certifiedThreeSubtree1478.supported := by
  norm_num [certifiedThreeSubtree1478, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1479 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216950882124) (33395304574))) (.leaf 1024 .earlyPair (.coupled (217168344509) (33351365737)))
theorem certifiedThreeSubtree1479_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1479 ⟨184683593728, 188978561024, 193273528320, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1479_supported : certifiedThreeSubtree1479.supported := by
  norm_num [certifiedThreeSubtree1479, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1480 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216789711015) (33394795904))) (.leaf 1024 .earlyPair (.coupled (217014577258) (33352893651)))
theorem certifiedThreeSubtree1480_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1480 ⟨180388626432, 184683593728, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1480_supported : certifiedThreeSubtree1480.supported := by
  norm_num [certifiedThreeSubtree1480, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1481 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217360505520) (33331065974))) (.leaf 512 .earlyPair (.coupled (217582833993) (33288042544)))
theorem certifiedThreeSubtree1481_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1481 ⟨180388626432, 184683593728, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1481_supported : certifiedThreeSubtree1481.supported := by
  norm_num [certifiedThreeSubtree1481, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1482 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217519274712) (33329961249))) (.leaf 512 .earlyPair (.coupled (217734290558) (33284944509)))) (.split (.leaf 512 .earlyPair (.coupled (217800283787) (33243576736))) (.leaf 512 .earlyPair (.coupled (218012959490) (33197709287))))
theorem certifiedThreeSubtree1482_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1482 ⟨184683593728, 188978561024, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1482_supported : certifiedThreeSubtree1482.supported := by
  norm_num [certifiedThreeSubtree1482, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1483 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215420739223) (33656697379))) (.leaf 1024 .earlyPair (.coupled (215532902314) (33636461041)))
theorem certifiedThreeSubtree1483_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1483 ⟨188978561024, 191126044672, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1483_supported : certifiedThreeSubtree1483.supported := by
  norm_num [certifiedThreeSubtree1483, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1484 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215748726408) (33649059325))
theorem certifiedThreeSubtree1484_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1484 ⟨188978561024, 191126044672, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1484_supported : certifiedThreeSubtree1484.supported := by
  norm_num [certifiedThreeSubtree1484, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1485 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215823540511) (33649720543))
theorem certifiedThreeSubtree1485_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1485 ⟨191126044672, 193273528320, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1485_supported : certifiedThreeSubtree1485.supported := by
  norm_num [certifiedThreeSubtree1485, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1486 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216075443292) (33594396063))) (.leaf 512 .earlyPair (.coupled (216323842433) (33603383012)))
theorem certifiedThreeSubtree1486_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1486 ⟨191126044672, 193273528320, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1486_supported : certifiedThreeSubtree1486.supported := by
  norm_num [certifiedThreeSubtree1486, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1487 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (215999983394) (33593813418))) (.leaf 512 .earlyPair (.coupled (216249823519) (33603308812)))) (.leaf 1024 .earlyPair (.coupled (216182483428) (33574626204)))
theorem certifiedThreeSubtree1487_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1487 ⟨188978561024, 191126044672, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1487_supported : certifiedThreeSubtree1487.supported := by
  norm_num [certifiedThreeSubtree1487, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1488 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216256002348) (33574520066))) (.leaf 1024 .earlyPair (.coupled (216399822213) (33531505025)))
theorem certifiedThreeSubtree1488_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1488 ⟨191126044672, 193273528320, 176093659136, 180388626432⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1488_supported : certifiedThreeSubtree1488.supported := by
  norm_num [certifiedThreeSubtree1488, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
