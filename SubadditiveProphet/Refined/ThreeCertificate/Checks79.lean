import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1421 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214332473938) (33742619082))) (.leaf 1024 .earlyPair (.coupled (214460964951) (33727259662)))
theorem certifiedThreeSubtree1421_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1421 ⟨173946175488, 176093659136, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1421_supported : certifiedThreeSubtree1421.supported := by
  norm_num [certifiedThreeSubtree1421, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1422 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214486824207) (33703923172))) (.leaf 1024 .earlyPair (.coupled (214614535668) (33688267172)))
theorem certifiedThreeSubtree1422_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1422 ⟨173946175488, 176093659136, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1422_supported : certifiedThreeSubtree1422.supported := by
  norm_num [certifiedThreeSubtree1422, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1423 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214382189000) (33695589015))) (.leaf 1024 .earlyPair (.coupled (214512048325) (33680556535)))
theorem certifiedThreeSubtree1423_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1423 ⟨171798691840, 173946175488, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1423_supported : certifiedThreeSubtree1423.supported := by
  norm_num [certifiedThreeSubtree1423, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1424 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214536633879) (33657159543))) (.leaf 1024 .earlyPair (.coupled (214665708689) (33641828041)))
theorem certifiedThreeSubtree1424_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1424 ⟨171798691840, 173946175488, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1424_supported : certifiedThreeSubtree1424.supported := by
  norm_num [certifiedThreeSubtree1424, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1425 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214640439882) (33665062550))) (.leaf 1024 .earlyPair (.coupled (214767381169) (33649113878)))
theorem certifiedThreeSubtree1425_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1425 ⟨173946175488, 176093659136, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1425_supported : certifiedThreeSubtree1425.supported := by
  norm_num [certifiedThreeSubtree1425, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1426 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (215079223738) (33648209729))) (.leaf 512 .earlyPair (.coupled (215341447522) (33662232953)))
theorem certifiedThreeSubtree1426_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1426 ⟨173946175488, 176093659136, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1426_supported : certifiedThreeSubtree1426.supported := by
  norm_num [certifiedThreeSubtree1426, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1427 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214587999326) (33711442113))) (.leaf 1024 .earlyPair (.coupled (214713594278) (33695173200)))
theorem certifiedThreeSubtree1427_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1427 ⟨176093659136, 178241142784, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1427_supported : certifiedThreeSubtree1427.supported := by
  norm_num [certifiedThreeSubtree1427, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1428 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214740802282) (33672158140))) (.leaf 1024 .earlyPair (.coupled (214865641064) (33655602820)))
theorem certifiedThreeSubtree1428_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1428 ⟨176093659136, 178241142784, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1428_supported : certifiedThreeSubtree1428.supported := by
  norm_num [certifiedThreeSubtree1428, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1429 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214837766690) (33678459610))) (.leaf 1024 .earlyPair (.coupled (214960533225) (33661307855)))
theorem certifiedThreeSubtree1429_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1429 ⟨178241142784, 180388626432, 180388626432, 182536110080⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1429_supported : certifiedThreeSubtree1429.supported := by
  norm_num [certifiedThreeSubtree1429, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1430 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215177501889) (33675385733))
theorem certifiedThreeSubtree1430_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1430 ⟨178241142784, 180388626432, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1430_supported : certifiedThreeSubtree1430.supported := by
  norm_num [certifiedThreeSubtree1430, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1431 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214892889247) (33632717265))) (.leaf 512 .earlyPair (.coupled (215439377202) (33668198716)))
theorem certifiedThreeSubtree1431_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1431 ⟨176093659136, 178241142784, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1431_supported : certifiedThreeSubtree1431.supported := by
  norm_num [certifiedThreeSubtree1431, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1432 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (215330084048) (33615064369))) (.leaf 512 .earlyPair (.coupled (215589890611) (33628142237)))
theorem certifiedThreeSubtree1432_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1432 ⟨176093659136, 178241142784, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1432_supported : certifiedThreeSubtree1432.supported := by
  norm_num [certifiedThreeSubtree1432, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1433 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (215425528412) (33620418188))) (.leaf 512 .earlyPair (.coupled (215683711938) (33632932562)))) (.leaf 1024 .earlyPair (.coupled (215619567123) (33605325004)))
theorem certifiedThreeSubtree1433_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1433 ⟨178241142784, 180388626432, 184683593728, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1433_supported : certifiedThreeSubtree1433.supported := by
  norm_num [certifiedThreeSubtree1433, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1434 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214332363190) (33792763223))
theorem certifiedThreeSubtree1434_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1434 ⟨180388626432, 181462368256, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1434_supported : certifiedThreeSubtree1434.supported := by
  norm_num [certifiedThreeSubtree1434, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1435 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214455320243) (33775915650))
theorem certifiedThreeSubtree1435_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1435 ⟨181462368256, 182536110080, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1435_supported : certifiedThreeSubtree1435.supported := by
  norm_num [certifiedThreeSubtree1435, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1436 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214485051650) (33753005941))
theorem certifiedThreeSubtree1436_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1436 ⟨180388626432, 181462368256, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1436_supported : certifiedThreeSubtree1436.supported := by
  norm_num [certifiedThreeSubtree1436, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1437 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214750417872) (33746859635))
theorem certifiedThreeSubtree1437_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1437 ⟨181462368256, 182536110080, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1437_supported : certifiedThreeSubtree1437.supported := by
  norm_num [certifiedThreeSubtree1437, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
