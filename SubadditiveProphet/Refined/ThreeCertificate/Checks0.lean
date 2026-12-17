import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree0 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 128 .bestConstant (.separate (242920886014) (57737627260))) (.leaf 32 .bestConstant (.separate (252220832469) (60432217573)))) (.split (.leaf 256 .bestConstant (.separate (242155637475) (57715329297))) (.leaf 64 .bestConstant (.separate (247114664913) (59662884904))))) (.split (.leaf 32 .bestConstant (.separate (254240113852) (61692219474))) (.leaf 64 .bestConstant (.separate (249158375183) (60903922229))))) (.split (.split (.split (.split (.split (.leaf 128 .bestConstant (.separate (243007213067) (57466561668))) (.leaf 64 .bestConstant (.separate (246201452772) (58451088641)))) (.split (.leaf 512 .bestConstant (.separate (241196854691) (57053748916))) (.leaf 32 .bestConstant (.separate (252300119098) (60516633955))))) (.leaf 64 .bestConstant (.separate (247791829976) (59643906823)))) (.split (.leaf 128 .bestConstant (.separate (244948089896) (58929086713))) (.leaf 32 .bestConstant (.separate (254229262074) (62131808451))))) (.leaf 32 .bestConstant (.separate (256783153097) (64237986909))))) (.split (.leaf 64 .bestConstant (.separate (252273710194) (63543936861))) (.leaf 32 .bestConstant (.separate (265251356340) (67101542759))))
theorem certifiedThreeSubtree0_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree0 ⟨0, 68719476736, 0, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree0_supported : certifiedThreeSubtree0.supported := by
  norm_num [certifiedThreeSubtree0, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.separate (248221522230) (61504069014))) (.leaf 32 .bestConstant (.separate (258492519276) (64637577461)))) (.leaf 128 .bestConstant (.separate (254020128090) (64972056770)))) (.split (.leaf 64 .bestConstant (.separate (260752253645) (66544703496))) (.leaf 64 .bestConstant (.separate (265544400708) (67908032995))))
theorem certifiedThreeSubtree1_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1 ⟨0, 68719476736, 68719476736, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1_supported : certifiedThreeSubtree1.supported := by
  norm_num [certifiedThreeSubtree1, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree2 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (264017469018) (67258066176))) (.split (.leaf 64 .bestConstant (.separate (272350620772) (68712641561))) (.leaf 128 .bestConstant (.separate (274813009831) (69367360925))))) (.split (.split (.leaf 64 .bestConstant (.separate (271516167525) (68990309276))) (.split (.leaf 32 .bestConstant (.separate (274203695313) (69782126758))) (.leaf 64 .bestConstant (.separate (273505787024) (69507548290))))) (.split (.split (.leaf 64 .bestConstant (.separate (274085797781) (69292847760))) (.leaf 128 .bestConstant (.separate (276657094419) (69784927489)))) (.split (.leaf 128 .bestConstant (.separate (276167597790) (69917312987))) (.split (.leaf 128 .bestConstant (.separate (278469595797) (70119436659))) (.split (.leaf 64 .bestConstant (.separate (279719445018) (70572424186))) (.leaf 128 .bestConstant (.separate (278921154785) (70235028263))))))))
theorem certifiedThreeSubtree2_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree2 ⟨68719476736, 137438953472, 0, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree2_supported : certifiedThreeSubtree2.supported := by
  norm_num [certifiedThreeSubtree2, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree3 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (257699771638) (66329958152))) (.split (.leaf 64 .bestConstant (.separate (257976953729) (66443194656))) (.leaf 64 .bestConstant (.separate (263334855240) (67357344121))))) (.split (.leaf 128 .bestConstant (.separate (267271194032) (68580730308))) (.split (.leaf 64 .bestConstant (.separate (266785979037) (68587399422))) (.leaf 128 .bestConstant (.separate (268973009422) (68924792949)))))
theorem certifiedThreeSubtree3_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree3 ⟨0, 68719476736, 137438953472, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree3_supported : certifiedThreeSubtree3.supported := by
  norm_num [certifiedThreeSubtree3, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree4 : ProposedSubdivision := .split (.split (.leaf 64 .bestConstant (.separate (261717428213) (67716547210))) (.leaf 64 .bestConstant (.separate (267591634519) (68841217896)))) (.split (.split (.leaf 64 .bestConstant (.separate (263177188110) (68156961655))) (.leaf 128 .bestConstant (.separate (262145219193) (68003964529)))) (.split (.leaf 64 .bestConstant (.separate (269209507289) (69130380503))) (.leaf 128 .bestConstant (.separate (266909520493) (69046312977)))))
theorem certifiedThreeSubtree4_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree4 ⟨0, 34359738368, 206158430208, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree4_supported : certifiedThreeSubtree4.supported := by
  norm_num [certifiedThreeSubtree4, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree5 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (268219774643) (69151627813))) (.split (.leaf 128 .bestConstant (.separate (270776694197) (69382870324))) (.split (.leaf 64 .bestConstant (.separate (271905620565) (69778502684))) (.leaf 64 .bestConstant (.separate (275365604480) (70433208018)))))) (.split (.split (.leaf 128 .bestConstant (.separate (269912935696) (69503903196))) (.split (.leaf 128 .bestConstant (.separate (267942530888) (69064579088))) (.leaf 128 .bestConstant (.separate (270552096403) (69596369542))))) (.split (.split (.leaf 128 .bestConstant (.separate (271025536896) (69541327804))) (.leaf 128 .bestConstant (.separate (273735803966) (70236207633)))) (.split (.leaf 256 .bestConstant (.separate (271667798550) (69641024049))) (.split (.leaf 128 .bestConstant (.separate (274557589612) (70073227145))) (.leaf 256 .bestConstant (.separate (274090843392) (69797218860)))))))
theorem certifiedThreeSubtree5_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree5 ⟨34359738368, 68719476736, 206158430208, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree5_supported : certifiedThreeSubtree5.supported := by
  norm_num [certifiedThreeSubtree5, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree6 : ProposedSubdivision := .split (.split (.leaf 64 .bestConstant (.separate (272845028241) (69657406951))) (.leaf 128 .bestConstant (.separate (275413063731) (70110936213)))) (.split (.split (.leaf 64 .bestConstant (.separate (274741853850) (69986493853))) (.leaf 128 .bestConstant (.separate (273998965050) (69901866314)))) (.split (.split (.leaf 64 .bestConstant (.separate (275936399777) (70073654013))) (.leaf 128 .bestConstant (.separate (275614709558) (69938764730)))) (.split (.leaf 128 .bestConstant (.separate (275175719721) (69971225190))) (.leaf 128 .bestConstant (.separate (277972555950) (70657843534))))))
theorem certifiedThreeSubtree6_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree6 ⟨68719476736, 103079215104, 137438953472, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree6_supported : certifiedThreeSubtree6.supported := by
  norm_num [certifiedThreeSubtree6, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree7 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (278049089435) (70348857504))) (.split (.leaf 64 .bestConstant (.separate (279184310889) (70737259233))) (.leaf 128 .bestConstant (.separate (278603585336) (70413550608))))) (.split (.split (.leaf 128 .bestConstant (.separate (278799676121) (70340514075))) (.leaf 256 .bestConstant (.separate (279456658403) (70407619782)))) (.split (.leaf 256 .bestConstant (.separate (279358694695) (70509284867))) (.leaf 512 .bestConstant (.separate (280672688045) (70767777475)))))
theorem certifiedThreeSubtree7_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree7 ⟨103079215104, 137438953472, 137438953472, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree7_supported : certifiedThreeSubtree7.supported := by
  norm_num [certifiedThreeSubtree7, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree8 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (278329233549) (70529770552))) (.leaf 256 .bestConstant (.separate (279187085655) (70653918809)))) (.split (.split (.leaf 128 .bestConstant (.separate (279139121919) (70727894621))) (.leaf 256 .bestConstant (.separate (278640440950) (70580231672)))) (.split (.leaf 256 .bestConstant (.separate (279918961273) (70798932887))) (.split (.leaf 128 .bestConstant (.separate (280498220154) (71023313991))) (.leaf 256 .bestConstant (.separate (280031087077) (70812902417))))))
theorem certifiedThreeSubtree8_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree8 ⟨103079215104, 120259084288, 171798691840, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree8_supported : certifiedThreeSubtree8.supported := by
  norm_num [certifiedThreeSubtree8, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree9 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (280078561301) (70663576884))) (.split (.leaf 128 .bestConstant (.separate (280685545425) (70874580412))) (.leaf 256 .bestConstant (.separate (280168739191) (70662359143))))) (.split (.split (.leaf 128 .bestConstant (.separate (281783387529) (71009034803))) (.leaf 256 .bestConstant (.separate (281191219684) (70825955827)))) (.split (.leaf 256 .bestConstant (.separate (281171180938) (70891726900))) (.leaf 512 .bestConstant (.separate (281339111573) (70883307148)))))
theorem certifiedThreeSubtree9_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree9 ⟨120259084288, 137438953472, 171798691840, 188978561024⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree9_supported : certifiedThreeSubtree9.supported := by
  norm_num [certifiedThreeSubtree9, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree10 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (280109234829) (70748568916))) (.leaf 256 .bestConstant (.separate (281133422216) (70949683176)))) (.split (.leaf 512 .bestConstant (.separate (280295335715) (70828338528))) (.split (.leaf 256 .bestConstant (.separate (281450684618) (71037962907))) (.leaf 512 .bestConstant (.separate (281134779529) (70959586258)))))
theorem certifiedThreeSubtree10_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree10 ⟨120259084288, 128849018880, 188978561024, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree10_supported : certifiedThreeSubtree10.supported := by
  norm_num [certifiedThreeSubtree10, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree11 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (281323119539) (70958831192))) (.split (.leaf 512 .bestConstant (.separate (281639528282) (70942934303))) (.leaf 512 .bestConstant (.separate (282089902821) (71080390351))))
theorem certifiedThreeSubtree11_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree11 ⟨128849018880, 137438953472, 188978561024, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree11_supported : certifiedThreeSubtree11.supported := by
  norm_num [certifiedThreeSubtree11, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree12 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (281625694715) (71012301398))) (.split (.leaf 256 .bestConstant (.separate (281936250241) (71138016447))) (.leaf 512 .bestConstant (.separate (281618604417) (71014446752))))
theorem certifiedThreeSubtree12_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree12 ⟨128849018880, 133143986176, 197568495616, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree12_supported : certifiedThreeSubtree12.supported := by
  norm_num [certifiedThreeSubtree12, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree13 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (281625279042) (70963784767))) (.leaf 512 .bestConstant (.separate (282071961923) (71068039852)))
theorem certifiedThreeSubtree13_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree13 ⟨133143986176, 137438953472, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree13_supported : certifiedThreeSubtree13.supported := by
  norm_num [certifiedThreeSubtree13, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree14 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.separate (282070253173) (71101826994))) (.leaf 1024 .bestConstant (.separate (282120600145) (71095286494)))
theorem certifiedThreeSubtree14_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree14 ⟨133143986176, 137438953472, 201863462912, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree14_supported : certifiedThreeSubtree14.supported := by
  norm_num [certifiedThreeSubtree14, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree15 : ProposedSubdivision := .split (.split (.leaf 64 .bestConstant (.separate (275076225009) (70302739622))) (.leaf 128 .bestConstant (.separate (274715743619) (70039497235)))) (.split (.leaf 128 .bestConstant (.separate (274235146963) (70158701852))) (.leaf 256 .bestConstant (.separate (275448115170) (70321914130))))
theorem certifiedThreeSubtree15_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree15 ⟨68719476736, 85899345920, 206158430208, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree15_supported : certifiedThreeSubtree15.supported := by
  norm_num [certifiedThreeSubtree15, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree16 : ProposedSubdivision := .split (.leaf 256 .bestConstant (.separate (275954655124) (70278108686))) (.split (.leaf 128 .bestConstant (.separate (278797638343) (70789923325))) (.leaf 256 .bestConstant (.separate (278313299500) (70714761191))))
theorem certifiedThreeSubtree16_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree16 ⟨85899345920, 103079215104, 206158430208, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree16_supported : certifiedThreeSubtree16.supported := by
  norm_num [certifiedThreeSubtree16, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree17 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (276801274955) (70439195432))) (.split (.leaf 128 .bestConstant (.separate (277282008219) (70663172609))) (.leaf 256 .bestConstant (.separate (277050791268) (70510516626))))) (.split (.split (.leaf 128 .bestConstant (.separate (278830165012) (70875697838))) (.leaf 256 .bestConstant (.separate (278503098661) (70725060017)))) (.split (.leaf 256 .bestConstant (.separate (278319674741) (70690091154))) (.leaf 512 .bestConstant (.separate (278742646829) (70677322478)))))
theorem certifiedThreeSubtree17_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree17 ⟨85899345920, 103079215104, 223338299392, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree17_supported : certifiedThreeSubtree17.supported := by
  norm_num [certifiedThreeSubtree17, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree18 : ProposedSubdivision := .split (.leaf 256 .bestConstant (.separate (274920078580) (70290231112))) (.split (.leaf 256 .bestConstant (.separate (276288269135) (70388097332))) (.split (.leaf 128 .bestConstant (.separate (276748923904) (70416611527))) (.leaf 256 .bestConstant (.separate (276560435055) (70273673246)))))
theorem certifiedThreeSubtree18_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree18 ⟨68719476736, 85899345920, 240518168576, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree18_supported : certifiedThreeSubtree18.supported := by
  norm_num [certifiedThreeSubtree18, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree19 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (275107761607) (70086318272))) (.leaf 256 .bestConstant (.separate (274912160382) (69944269993)))) (.split (.leaf 256 .bestConstant (.separate (274635148840) (69809553649))) (.leaf 256 .bestConstant (.separate (275996668201) (70003128629))))
theorem certifiedThreeSubtree19_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree19 ⟨68719476736, 77309411328, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree19_supported : certifiedThreeSubtree19.supported := by
  norm_num [certifiedThreeSubtree19, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree20 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (276282143271) (70140881923))) (.leaf 512 .bestConstant (.separate (276856055227) (70164307126)))) (.split (.split (.leaf 256 .bestConstant (.separate (276679170820) (70052852782))) (.leaf 256 .bestConstant (.coupled (206987712220) (32695790966)))) (.split (.leaf 256 .bestConstant (.coupled (207626824823) (32820771994))) (.leaf 256 .bestConstant (.coupled (208046853445) (32796580032)))))
theorem certifiedThreeSubtree20_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree20 ⟨77309411328, 85899345920, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree20_supported : certifiedThreeSubtree20.supported := by
  norm_num [certifiedThreeSubtree20, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree21 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (276817297759) (70398256556))) (.leaf 256 .bestConstant (.separate (278114358074) (70579353119)))) (.split (.leaf 512 .bestConstant (.separate (277106445331) (70290292960))) (.split (.leaf 256 .bestConstant (.separate (278485201553) (70491075900))) (.leaf 512 .bestConstant (.separate (278217124758) (70345893083)))))
theorem certifiedThreeSubtree21_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree21 ⟨85899345920, 94489280512, 240518168576, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree21_supported : certifiedThreeSubtree21.supported := by
  norm_num [certifiedThreeSubtree21, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree22 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (278687259974) (70604754540))) (.leaf 512 .bestConstant (.separate (278416056099) (70459414695)))) (.split (.leaf 512 .bestConstant (.separate (279091929873) (70588681998))) (.split (.leaf 256 .bestConstant (.separate (279352814402) (70610043606))) (.leaf 256 .bestConstant (.coupled (209382832931) (33218991970)))))
theorem certifiedThreeSubtree22_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree22 ⟨94489280512, 103079215104, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree22_supported : certifiedThreeSubtree22.supported := by
  norm_num [certifiedThreeSubtree22, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree23 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.separate (278668598132) (70477760239))) (.leaf 256 .bestConstant (.coupled (208845224201) (33118976136)))) (.leaf 512 .bestConstant (.coupled (208803016810) (33094270118)))) (.split (.split (.leaf 256 .bestConstant (.coupled (209073924713) (33093252975))) (.leaf 256 .bestConstant (.coupled (209777544269) (33182125349)))) (.leaf 512 .bestConstant (.coupled (209724522066) (33153678123))))
theorem certifiedThreeSubtree23_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree23 ⟨94489280512, 103079215104, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree23_supported : certifiedThreeSubtree23.supported := by
  norm_num [certifiedThreeSubtree23, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree24 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.separate (277481921599) (70201615445))) (.leaf 256 .bestConstant (.coupled (208237149329) (32938187823)))) (.split (.leaf 512 .bestConstant (.coupled (208246271608) (32990045128))) (.leaf 256 .bestConstant (.coupled (209223916165) (33016600949))))
theorem certifiedThreeSubtree24_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree24 ⟨85899345920, 94489280512, 257698037760, 266287972352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree24_supported : certifiedThreeSubtree24.supported := by
  norm_num [certifiedThreeSubtree24, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
