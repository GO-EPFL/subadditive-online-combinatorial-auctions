import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree687 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (283859690922) (71159248511))
theorem certifiedThreeSubtree687_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree687 ⟨161061273600, 162135015424, 182536110080, 183609851904⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree687_supported : certifiedThreeSubtree687.supported := by
  norm_num [certifiedThreeSubtree687, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree688 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (212806443011) (33814752326))
theorem certifiedThreeSubtree688_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree688 ⟨161061273600, 162135015424, 183609851904, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree688_supported : certifiedThreeSubtree688.supported := by
  norm_num [certifiedThreeSubtree688, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree689 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (212871121719) (33822638922))) (.leaf 1024 .earlyPair (.coupled (212952890293) (33805129663)))
theorem certifiedThreeSubtree689_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree689 ⟨162135015424, 163208757248, 182536110080, 184683593728⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree689_supported : certifiedThreeSubtree689.supported := by
  norm_num [certifiedThreeSubtree689, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree690 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (283904373840) (71204902213))) (.leaf 1024 .earlyPair (.coupled (212674164810) (33798258565)))
theorem certifiedThreeSubtree690_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree690 ⟨158913789952, 159987531776, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree690_supported : certifiedThreeSubtree690.supported := by
  norm_num [certifiedThreeSubtree690, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree691 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (212708232423) (33816461840))
theorem certifiedThreeSubtree691_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree691 ⟨159987531776, 161061273600, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree691_supported : certifiedThreeSubtree691.supported := by
  norm_num [certifiedThreeSubtree691, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree692 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (212724184303) (33790961290))
theorem certifiedThreeSubtree692_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree692 ⟨158913789952, 159987531776, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree692_supported : certifiedThreeSubtree692.supported := by
  norm_num [certifiedThreeSubtree692, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree693 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (212872219999) (33781744342))
theorem certifiedThreeSubtree693_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree693 ⟨159987531776, 161061273600, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree693_supported : certifiedThreeSubtree693.supported := by
  norm_num [certifiedThreeSubtree693, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree694 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (212855509807) (33807059561))
theorem certifiedThreeSubtree694_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree694 ⟨161061273600, 162135015424, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree694_supported : certifiedThreeSubtree694.supported := by
  norm_num [certifiedThreeSubtree694, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree695 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213001104759) (33797111132))
theorem certifiedThreeSubtree695_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree695 ⟨162135015424, 163208757248, 184683593728, 186831077376⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree695_supported : certifiedThreeSubtree695.supported := by
  norm_num [certifiedThreeSubtree695, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree696 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213018566379) (33771979084))
theorem certifiedThreeSubtree696_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree696 ⟨161061273600, 162135015424, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree696_supported : certifiedThreeSubtree696.supported := by
  norm_num [certifiedThreeSubtree696, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree697 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213163244926) (33761673953))
theorem certifiedThreeSubtree697_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree697 ⟨162135015424, 163208757248, 186831077376, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree697_supported : certifiedThreeSubtree697.supported := by
  norm_num [certifiedThreeSubtree697, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree698 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (283958157051) (71136818489))
theorem certifiedThreeSubtree698_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree698 ⟨163208757248, 165356240896, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree698_supported : certifiedThreeSubtree698.supported := by
  norm_num [certifiedThreeSubtree698, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree699 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284133191090) (71199535492))) (.leaf 1024 .earlyPair (.separate (283914661949) (71123796969)))
theorem certifiedThreeSubtree699_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree699 ⟨163208757248, 165356240896, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree699_supported : certifiedThreeSubtree699.supported := by
  norm_num [certifiedThreeSubtree699, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree700 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284103953502) (71151571788))
theorem certifiedThreeSubtree700_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree700 ⟨165356240896, 167503724544, 171798691840, 173946175488⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree700_supported : certifiedThreeSubtree700.supported := by
  norm_num [certifiedThreeSubtree700, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree701 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284084627575) (71157103854))
theorem certifiedThreeSubtree701_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree701 ⟨165356240896, 166429982720, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree701_supported : certifiedThreeSubtree701.supported := by
  norm_num [certifiedThreeSubtree701, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree702 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284057130290) (71137206501))
theorem certifiedThreeSubtree702_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree702 ⟨166429982720, 167503724544, 173946175488, 176093659136⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree702_supported : certifiedThreeSubtree702.supported := by
  norm_num [certifiedThreeSubtree702, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree703 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (283942698680) (71154502448))) (.leaf 1024 .earlyPair (.separate (284113674722) (71184812056)))
theorem certifiedThreeSubtree703_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree703 ⟨163208757248, 165356240896, 176093659136, 178241142784⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree703_supported : certifiedThreeSubtree703.supported := by
  norm_num [certifiedThreeSubtree703, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
