import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree25 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.coupled (208648962791) (32910114440))) (.leaf 256 .bestConstant (.coupled (209054785965) (32880136043)))) (.split (.leaf 256 .bestConstant (.coupled (209622165197) (32983009008))) (.leaf 256 .bestConstant (.coupled (210014791639) (32947668900))))
theorem certifiedThreeSubtree25_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree25 ⟨85899345920, 94489280512, 266287972352, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree25_supported : certifiedThreeSubtree25.supported := by
  norm_num [certifiedThreeSubtree25, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree26 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (209200244798) (33059481168))) (.leaf 256 .bestConstant (.coupled (210163879773) (33079305281)))) (.split (.leaf 512 .bestConstant (.coupled (210109330592) (33113844092))) (.leaf 256 .bestConstant (.coupled (211059941215) (33127377679))))
theorem certifiedThreeSubtree26_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree26 ⟨94489280512, 103079215104, 257698037760, 266287972352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree26_supported : certifiedThreeSubtree26.supported := by
  norm_num [certifiedThreeSubtree26, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree27 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (210464447403) (33091882919))) (.leaf 512 .bestConstant (.coupled (211338926220) (33131860168)))
theorem certifiedThreeSubtree27_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree27 ⟨94489280512, 103079215104, 266287972352, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree27_supported : certifiedThreeSubtree27.supported := by
  norm_num [certifiedThreeSubtree27, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree28 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (279189221365) (70773857206))) (.leaf 256 .bestConstant (.separate (278806626768) (70622844053)))) (.split (.leaf 256 .bestConstant (.separate (278665227655) (70688648076))) (.leaf 256 .bestConstant (.separate (279817038827) (70933679190))))
theorem certifiedThreeSubtree28_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree28 ⟨103079215104, 111669149696, 206158430208, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree28_supported : certifiedThreeSubtree28.supported := by
  norm_num [certifiedThreeSubtree28, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree29 : ProposedSubdivision := .split (.leaf 256 .bestConstant (.separate (279933846568) (70860186732))) (.leaf 512 .bestConstant (.separate (280221823296) (70885212645)))
theorem certifiedThreeSubtree29_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree29 ⟨111669149696, 120259084288, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree29_supported : certifiedThreeSubtree29.supported := by
  norm_num [certifiedThreeSubtree29, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree30 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (280129296528) (70964697732))) (.split (.leaf 512 .bestConstant (.separate (280545169936) (70955423395))) (.split (.leaf 256 .bestConstant (.separate (280836061077) (71025154473))) (.leaf 512 .bestConstant (.separate (280565866658) (70910732367)))))
theorem certifiedThreeSubtree30_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree30 ⟨111669149696, 120259084288, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree30_supported : certifiedThreeSubtree30.supported := by
  norm_num [certifiedThreeSubtree30, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree31 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (278899329673) (70772819686))) (.split (.leaf 256 .bestConstant (.separate (280159372507) (70951814966))) (.leaf 512 .bestConstant (.separate (279865977757) (70802245625))))
theorem certifiedThreeSubtree31_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree31 ⟨103079215104, 111669149696, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree31_supported : certifiedThreeSubtree31.supported := by
  norm_num [certifiedThreeSubtree31, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree32 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (279245734396) (70687319108))) (.split (.leaf 256 .bestConstant (.separate (279514520984) (70713942120))) (.leaf 512 .bestConstant (.separate (279296268373) (70613512531))))
theorem certifiedThreeSubtree32_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree32 ⟨103079215104, 107374182400, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree32_supported : certifiedThreeSubtree32.supported := by
  norm_num [certifiedThreeSubtree32, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree33 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (280142436551) (70831803396))) (.leaf 512 .bestConstant (.separate (279903933304) (70726311776)))) (.split (.leaf 512 .bestConstant (.separate (279843459437) (70680624336))) (.leaf 512 .bestConstant (.coupled (209564558019) (33284591064))))
theorem certifiedThreeSubtree33_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree33 ⟨107374182400, 111669149696, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree33_supported : certifiedThreeSubtree33.supported := by
  norm_num [certifiedThreeSubtree33, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree34 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (280455145679) (70909536745))) (.split (.leaf 512 .bestConstant (.separate (279959418227) (70769940595))) (.leaf 512 .bestConstant (.separate (280480941468) (70831595683))))
theorem certifiedThreeSubtree34_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree34 ⟨111669149696, 115964116992, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree34_supported : certifiedThreeSubtree34.supported := by
  norm_num [certifiedThreeSubtree34, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree35 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (280525801081) (70872186478))) (.leaf 512 .bestConstant (.separate (281028408426) (70929602123)))
theorem certifiedThreeSubtree35_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree35 ⟨115964116992, 120259084288, 223338299392, 227633266688⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree35_supported : certifiedThreeSubtree35.supported := by
  norm_num [certifiedThreeSubtree35, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree36 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (280600054662) (70804294530))) (.leaf 1024 .bestConstant (.coupled (210186428941) (33416161633)))
theorem certifiedThreeSubtree36_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree36 ⟨115964116992, 120259084288, 227633266688, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree36_supported : certifiedThreeSubtree36.supported := by
  norm_num [certifiedThreeSubtree36, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree37 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.separate (280431228402) (70788960333))) (.leaf 512 .bestConstant (.coupled (210029741297) (33366671463)))) (.split (.leaf 512 .bestConstant (.coupled (209989863108) (33304488684))) (.leaf 512 .bestConstant (.coupled (210405188673) (33321037079))))
theorem certifiedThreeSubtree37_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree37 ⟨111669149696, 115964116992, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree37_supported : certifiedThreeSubtree37.supported := by
  norm_num [certifiedThreeSubtree37, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree38 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (210440836005) (33382184353))) (.leaf 512 .bestConstant (.coupled (210842348260) (33394489268)))) (.split (.leaf 512 .bestConstant (.coupled (210810831540) (33334348699))) (.leaf 512 .bestConstant (.coupled (211207076363) (33344531300))))
theorem certifiedThreeSubtree38_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree38 ⟨115964116992, 120259084288, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree38_supported : certifiedThreeSubtree38.supported := by
  norm_num [certifiedThreeSubtree38, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree39 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (280616223453) (70885139468))) (.leaf 512 .bestConstant (.separate (281083820753) (71030536043)))
theorem certifiedThreeSubtree39_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree39 ⟨120259084288, 124554051584, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree39_supported : certifiedThreeSubtree39.supported := by
  norm_num [certifiedThreeSubtree39, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree40 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (281439076912) (71064669545))) (.leaf 512 .bestConstant (.separate (281138869992) (70943308995)))) (.split (.leaf 512 .bestConstant (.separate (281118151592) (70989580344))) (.leaf 512 .bestConstant (.separate (281591997994) (71087887990))))
theorem certifiedThreeSubtree40_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree40 ⟨124554051584, 128849018880, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree40_supported : certifiedThreeSubtree40.supported := by
  norm_num [certifiedThreeSubtree40, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree41 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (280601195999) (70915351607))) (.leaf 512 .bestConstant (.separate (281092870860) (71002786469)))
theorem certifiedThreeSubtree41_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree41 ⟨120259084288, 124554051584, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree41_supported : certifiedThreeSubtree41.supported := by
  norm_num [certifiedThreeSubtree41, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree42 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (281062974660) (70967210872))) (.leaf 1024 .bestConstant (.separate (281158124900) (70934105742)))
theorem certifiedThreeSubtree42_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree42 ⟨120259084288, 124554051584, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree42_supported : certifiedThreeSubtree42.supported := by
  norm_num [certifiedThreeSubtree42, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree43 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (281182474771) (70968252052))) (.leaf 1024 .bestConstant (.separate (281649599698) (71017946551)))
theorem certifiedThreeSubtree43_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree43 ⟨124554051584, 128849018880, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree43_supported : certifiedThreeSubtree43.supported := by
  norm_num [certifiedThreeSubtree43, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree44 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (281329520159) (70921628804))) (.leaf 512 .bestConstant (.coupled (210861814996) (33496945987)))
theorem certifiedThreeSubtree44_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree44 ⟨124554051584, 126701535232, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree44_supported : certifiedThreeSubtree44.supported := by
  norm_num [certifiedThreeSubtree44, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree45 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (211061392063) (33529738427))) (.leaf 512 .bestConstant (.coupled (211242048124) (33503331713)))
theorem certifiedThreeSubtree45_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree45 ⟨126701535232, 128849018880, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree45_supported : certifiedThreeSubtree45.supported := by
  norm_num [certifiedThreeSubtree45, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree46 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (281607527034) (71056306111))) (.leaf 1024 .bestConstant (.separate (281674461277) (71046660193)))
theorem certifiedThreeSubtree46_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree46 ⟨128849018880, 133143986176, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree46_supported : certifiedThreeSubtree46.supported := by
  norm_num [certifiedThreeSubtree46, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree47 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (281664253736) (71049205725))
theorem certifiedThreeSubtree47_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree47 ⟨128849018880, 130996502528, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree47_supported : certifiedThreeSubtree47.supported := by
  norm_num [certifiedThreeSubtree47, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
