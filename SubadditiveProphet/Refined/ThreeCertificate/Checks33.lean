import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree633 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211834888496) (33662681249))) (.leaf 1024 .bestConstant (.coupled (212001148712) (33658910387)))
theorem certifiedThreeSubtree633_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree633 ⟨143881404416, 146028888064, 201863462912, 204010946560⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree633_supported : certifiedThreeSubtree633.supported := by
  norm_num [certifiedThreeSubtree633, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree634 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (212293002721) (33656807603))) (.leaf 512 .bestConstant (.coupled (212588532275) (33682977598)))
theorem certifiedThreeSubtree634_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree634 ⟨143881404416, 146028888064, 204010946560, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree634_supported : certifiedThreeSubtree634.supported := by
  norm_num [certifiedThreeSubtree634, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree635 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (282916926294) (71133624150))
theorem certifiedThreeSubtree635_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree635 ⟨146028888064, 148176371712, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree635_supported : certifiedThreeSubtree635.supported := by
  norm_num [certifiedThreeSubtree635, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree636 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283021726545) (71113202496))) (.leaf 1024 .bestConstant (.separate (283230584778) (71178010600)))
theorem certifiedThreeSubtree636_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree636 ⟨148176371712, 150323855360, 188978561024, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree636_supported : certifiedThreeSubtree636.supported := by
  norm_num [certifiedThreeSubtree636, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree637 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (283047321574) (71158925049))
theorem certifiedThreeSubtree637_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree637 ⟨146028888064, 148176371712, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree637_supported : certifiedThreeSubtree637.supported := by
  norm_num [certifiedThreeSubtree637, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree638 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283061602718) (71173639089))
theorem certifiedThreeSubtree638_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree638 ⟨146028888064, 148176371712, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree638_supported : certifiedThreeSubtree638.supported := by
  norm_num [certifiedThreeSubtree638, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree639 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283007055207) (71124328073))) (.leaf 1024 .bestConstant (.separate (283200766591) (71169891245)))
theorem certifiedThreeSubtree639_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree639 ⟨148176371712, 150323855360, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree639_supported : certifiedThreeSubtree639.supported := by
  norm_num [certifiedThreeSubtree639, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree640 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283214723175) (71189914447))) (.leaf 1024 .bestConstant (.coupled (212142316676) (33734597956)))
theorem certifiedThreeSubtree640_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree640 ⟨148176371712, 150323855360, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree640_supported : certifiedThreeSubtree640.supported := by
  norm_num [certifiedThreeSubtree640, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree641 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (283368537659) (71186765968))) (.leaf 1024 .bestConstant (.separate (283169836740) (71115449269)))
theorem certifiedThreeSubtree641_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree641 ⟨150323855360, 152471339008, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree641_supported : certifiedThreeSubtree641.supported := by
  norm_num [certifiedThreeSubtree641, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree642 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283185802820) (71144512259))) (.leaf 1024 .bestConstant (.separate (283375923480) (71179696706)))
theorem certifiedThreeSubtree642_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree642 ⟨150323855360, 152471339008, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree642_supported : certifiedThreeSubtree642.supported := by
  norm_num [certifiedThreeSubtree642, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree643 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283358867536) (71159196885))) (.leaf 1024 .bestConstant (.separate (283545455718) (71198716631)))
theorem certifiedThreeSubtree643_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree643 ⟨152471339008, 154618822656, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree643_supported : certifiedThreeSubtree643.supported := by
  norm_num [certifiedThreeSubtree643, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree644 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (283368717356) (71167839921))
theorem certifiedThreeSubtree644_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree644 ⟨152471339008, 153545080832, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree644_supported : certifiedThreeSubtree644.supported := by
  norm_num [certifiedThreeSubtree644, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree645 : ProposedSubdivision := .leaf 2048 .bestConstant (.coupled (212294896885) (33762979291))
theorem certifiedThreeSubtree645_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree645 ⟨153545080832, 154618822656, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree645_supported : certifiedThreeSubtree645.supported := by
  norm_num [certifiedThreeSubtree645, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree646 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (283391982328) (71208974153))) (.leaf 1024 .bestConstant (.coupled (212292336494) (33755390869)))
theorem certifiedThreeSubtree646_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree646 ⟨150323855360, 152471339008, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree646_supported : certifiedThreeSubtree646.supported := by
  norm_num [certifiedThreeSubtree646, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree647 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212302324102) (33728978794))) (.leaf 1024 .bestConstant (.coupled (212460498375) (33722758015)))
theorem certifiedThreeSubtree647_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree647 ⟨150323855360, 152471339008, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree647_supported : certifiedThreeSubtree647.supported := by
  norm_num [certifiedThreeSubtree647, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree648 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212449706799) (33748973514))) (.leaf 1024 .bestConstant (.coupled (212605275853) (33741966274)))
theorem certifiedThreeSubtree648_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree648 ⟨152471339008, 154618822656, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree648_supported : certifiedThreeSubtree648.supported := by
  norm_num [certifiedThreeSubtree648, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree649 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212616863606) (33715945089))) (.leaf 1024 .bestConstant (.coupled (212771443497) (33708549244)))
theorem certifiedThreeSubtree649_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree649 ⟨152471339008, 154618822656, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree649_supported : certifiedThreeSubtree649.supported := by
  norm_num [certifiedThreeSubtree649, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
