import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1874 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (208313848117) (31482867026))) (.leaf 128 .earlyPair (.coupled (209495669047) (31301719931)))) (.leaf 256 .earlyPair (.coupled (209925814260) (31170349151)))) (.split (.leaf 256 .earlyPair (.coupled (210574149655) (31084757700))) (.leaf 256 .earlyPair (.coupled (211211428386) (30701187505))))
theorem certifiedThreeSubtree1874_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1874 ⟨360777252864, 377957122048, 34359738368, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1874_supported : certifiedThreeSubtree1874.supported := by
  norm_num [certifiedThreeSubtree1874, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1875 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.separate (238671567040) (71216266127))) (.leaf 256 .earlyPair (.separate (239300143614) (71150212202)))) (.split (.leaf 256 .earlyPair (.separate (238901009447) (71208309932))) (.leaf 128 .earlyPair (.coupled (208812597006) (31082748970))))) (.split (.split (.leaf 256 .earlyPair (.coupled (208283014644) (31185767213))) (.leaf 128 .earlyPair (.coupled (209465494128) (31001460255)))) (.leaf 256 .earlyPair (.coupled (209914984436) (30862201888))))
theorem certifiedThreeSubtree1875_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1875 ⟨377957122048, 395136991232, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1875_supported : certifiedThreeSubtree1875.supported := by
  norm_num [certifiedThreeSubtree1875, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1876 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (240206190499) (71433311949))) (.leaf 256 .earlyPair (.separate (240462054538) (71368603873)))) (.split (.leaf 256 .earlyPair (.coupled (210570069211) (30465873257))) (.leaf 128 .earlyPair (.coupled (211776213811) (30113313920))))
theorem certifiedThreeSubtree1876_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1876 ⟨395136991232, 412316860416, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1876_supported : certifiedThreeSubtree1876.supported := by
  norm_num [certifiedThreeSubtree1876, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1877 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (210564007783) (30782122649))) (.leaf 256 .earlyPair (.coupled (211217587810) (30390342163)))) (.split (.leaf 256 .earlyPair (.coupled (211863686203) (30313938190))) (.leaf 128 .earlyPair (.coupled (213072469138) (29969953343))))) (.split (.split (.leaf 128 .earlyPair (.coupled (212424952882) (30042074600))) (.leaf 128 .earlyPair (.coupled (213111833745) (29643091463)))) (.split (.leaf 128 .earlyPair (.coupled (213757291339) (29575264366))) (.leaf 128 .earlyPair (.coupled (214462307995) (29178135749)))))
theorem certifiedThreeSubtree1877_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1877 ⟨377957122048, 412316860416, 34359738368, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1877_supported : certifiedThreeSubtree1877.supported := by
  norm_num [certifiedThreeSubtree1877, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1878 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (210596229657) (31372986406))) (.leaf 256 .earlyPair (.coupled (211220203606) (30998349187)))) (.split (.leaf 256 .earlyPair (.coupled (211863460421) (30911144885))) (.leaf 256 .earlyPair (.coupled (212499566509) (30536846848))))) (.split (.split (.leaf 256 .earlyPair (.coupled (211856781073) (30619421274))) (.leaf 256 .earlyPair (.coupled (212507913239) (30236687516)))) (.split (.leaf 128 .earlyPair (.coupled (213698702673) (30206306375))) (.leaf 128 .earlyPair (.coupled (214362058134) (29823171401)))))
theorem certifiedThreeSubtree1878_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1878 ⟨343597383680, 377957122048, 68719476736, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1878_supported : certifiedThreeSubtree1878.supported := by
  norm_num [certifiedThreeSubtree1878, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1879 : ProposedSubdivision := .split (.split (.split (.leaf 128 .earlyPair (.coupled (213694392498) (30502571801))) (.leaf 128 .earlyPair (.coupled (214340933084) (30127341021)))) (.split (.leaf 128 .earlyPair (.coupled (214979767457) (30047605023))) (.leaf 128 .earlyPair (.coupled (215641093181) (29673163967))))) (.split (.split (.leaf 128 .earlyPair (.coupled (215003160458) (29748559682))) (.leaf 128 .earlyPair (.coupled (215682860646) (29366646355)))) (.split (.leaf 128 .earlyPair (.coupled (216319484310) (29295477550))) (.leaf 128 .earlyPair (.coupled (217016659003) (28914936540)))))
theorem certifiedThreeSubtree1879_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1879 ⟨343597383680, 377957122048, 103079215104, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1879_supported : certifiedThreeSubtree1879.supported := by
  norm_num [certifiedThreeSubtree1879, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1880 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (213718326822) (29896977164))) (.leaf 128 .earlyPair (.coupled (214401257152) (29506563792)))) (.split (.leaf 128 .earlyPair (.coupled (215043276442) (29437016175))) (.leaf 128 .earlyPair (.coupled (215744013501) (29048216367))))) (.split (.split (.leaf 128 .earlyPair (.coupled (215104051033) (29113608857))) (.leaf 128 .bestConstant (.coupled (215828251400) (28718450253)))) (.split (.leaf 128 .earlyPair (.coupled (216465838674) (28657116373))) (.leaf 64 .earlyPair (.coupled (218822075296) (28545535252)))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (216381719937) (28981984138))) (.leaf 128 .earlyPair (.coupled (217101335328) (28594924150)))) (.split (.leaf 64 .earlyPair (.coupled (218817723490) (28615196387))) (.leaf 64 .earlyPair (.coupled (220110134735) (28425221988))))) (.split (.split (.leaf 64 .earlyPair (.coupled (218915492712) (28286875600))) (.leaf 64 .earlyPair (.coupled (220218623353) (28089321532)))) (.leaf 128 .earlyPair (.coupled (221575866198) (27853553535)))))
theorem certifiedThreeSubtree1880_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1880 ⟨377957122048, 412316860416, 68719476736, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1880_supported : certifiedThreeSubtree1880.supported := by
  norm_num [certifiedThreeSubtree1880, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1881 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (223444445220) (32279538344))) (.leaf 256 .earlyPair (.coupled (223976635849) (32061740463)))) (.split (.leaf 256 .earlyPair (.coupled (224333947392) (31953968111))) (.leaf 128 .earlyPair (.coupled (226068686991) (31792180177))))) (.split (.split (.leaf 256 .earlyPair (.coupled (224504553898) (31844398501))) (.leaf 128 .earlyPair (.coupled (226209561888) (31684950889)))) (.leaf 256 .earlyPair (.coupled (226211936873) (31589833220))))
theorem certifiedThreeSubtree1881_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1881 ⟨274877906944, 292057776128, 137438953472, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1881_supported : certifiedThreeSubtree1881.supported := by
  norm_num [certifiedThreeSubtree1881, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1882 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (226154287470) (31694796807))) (.leaf 256 .earlyPair (.coupled (227260628210) (31350708488)))) (.split (.leaf 256 .earlyPair (.coupled (227229842095) (31250832859))) (.leaf 128 .earlyPair (.coupled (229555413129) (30957742977))))
theorem certifiedThreeSubtree1882_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1882 ⟨292057776128, 309237645312, 137438953472, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1882_supported : certifiedThreeSubtree1882.supported := by
  norm_num [certifiedThreeSubtree1882, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1883 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (226326906233) (31484133324))) (.leaf 256 .earlyPair (.coupled (227253300432) (31150230475)))) (.split (.leaf 256 .earlyPair (.coupled (227334521201) (31048903954))) (.leaf 128 .earlyPair (.coupled (229461108881) (30765658957))))) (.split (.split (.leaf 128 .earlyPair (.coupled (229479927924) (30862053779))) (.leaf 128 .earlyPair (.coupled (230602159877) (30514267319)))) (.split (.leaf 128 .earlyPair (.coupled (230497073297) (30422605291))) (.leaf 128 .earlyPair (.coupled (231617193883) (30074300205)))))
theorem certifiedThreeSubtree1883_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1883 ⟨274877906944, 309237645312, 171798691840, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1883_supported : certifiedThreeSubtree1883.supported := by
  norm_num [certifiedThreeSubtree1883, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1884 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (229679369232) (31052720618))) (.leaf 128 .earlyPair (.coupled (230966859742) (30695475594)))) (.split (.leaf 128 .earlyPair (.coupled (230760366611) (30605226985))) (.leaf 128 .earlyPair (.coupled (232042670331) (30247765793))))) (.split (.split (.leaf 128 .earlyPair (.coupled (232327817436) (30333433260))) (.leaf 128 .earlyPair (.coupled (233756633959) (29967117140)))) (.leaf 256 .earlyPair (.coupled (235130182817) (29965581343))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (231806042751) (30161384387))) (.leaf 128 .earlyPair (.coupled (233083648531) (29803951762)))) (.split (.leaf 128 .earlyPair (.coupled (232814475954) (29721302808))) (.leaf 64 .earlyPair (.coupled (237385584683) (29659178192))))) (.split (.split (.leaf 128 .earlyPair (.coupled (234428807209) (29442467538))) (.leaf 64 .earlyPair (.coupled (239115768002) (29368269989)))) (.leaf 128 .earlyPair (.coupled (238364288960) (29115415307)))))
theorem certifiedThreeSubtree1884_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1884 ⟨309237645312, 343597383680, 137438953472, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1884_supported : certifiedThreeSubtree1884.supported := by
  norm_num [certifiedThreeSubtree1884, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1885 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (229498805366) (30668562012))) (.leaf 128 .earlyPair (.coupled (230445030717) (30330247416)))) (.split (.leaf 128 .earlyPair (.coupled (230453828692) (30237197909))) (.leaf 128 .earlyPair (.coupled (231400794262) (29898058107))))) (.split (.split (.leaf 128 .earlyPair (.coupled (231479705725) (29986522420))) (.leaf 64 .earlyPair (.coupled (235920950226) (29937223781)))) (.split (.leaf 64 .earlyPair (.coupled (234832629479) (29647472127))) (.leaf 64 .earlyPair (.coupled (236859804734) (29497230110)))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (231380210053) (29808912179))) (.leaf 64 .earlyPair (.coupled (235664705343) (29765257913)))) (.leaf 128 .earlyPair (.coupled (234883359684) (29507323401)))) (.split (.leaf 128 .earlyPair (.coupled (236073992456) (29242016179))) (.leaf 128 .earlyPair (.coupled (236943505705) (28810080340)))))
theorem certifiedThreeSubtree1885_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1885 ⟨274877906944, 309237645312, 206158430208, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1885_supported : certifiedThreeSubtree1885.supported := by
  norm_num [certifiedThreeSubtree1885, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1886 : ProposedSubdivision := .split (.split (.split (.split (.leaf 64 .earlyPair (.coupled (236222526275) (29375656632))) (.leaf 64 .earlyPair (.coupled (238342142557) (29216125351)))) (.leaf 128 .earlyPair (.coupled (237553402399) (28964051484)))) (.split (.leaf 128 .earlyPair (.coupled (239296090309) (28674174012))) (.leaf 128 .earlyPair (.coupled (240184523026) (28237541326))))) (.split (.split (.leaf 128 .earlyPair (.coupled (238432770336) (28529514430))) (.leaf 128 .earlyPair (.coupled (239271220305) (28099365349)))) (.split (.leaf 128 .earlyPair (.coupled (241027656407) (27805532907))) (.leaf 64 .earlyPair (.coupled (244278135807) (27452234885)))))
theorem certifiedThreeSubtree1886_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1886 ⟨309237645312, 343597383680, 206158430208, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1886_supported : certifiedThreeSubtree1886.supported := by
  norm_num [certifiedThreeSubtree1886, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1887 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (216275274102) (29597004560))) (.leaf 128 .earlyPair (.coupled (216952581638) (29223531449)))) (.split (.leaf 128 .earlyPair (.coupled (217581542757) (29150828126))) (.leaf 128 .earlyPair (.coupled (218275990086) (28778485210))))) (.split (.split (.leaf 128 .earlyPair (.coupled (217648280171) (28847096443))) (.leaf 64 .earlyPair (.coupled (220027611871) (28750690050)))) (.split (.leaf 64 .earlyPair (.coupled (220086669050) (28486236850))) (.leaf 64 .earlyPair (.coupled (221386932100) (28301652704)))))) (.split (.split (.split (.leaf 64 .earlyPair (.coupled (220007517842) (28794343574))) (.leaf 64 .earlyPair (.coupled (221301156610) (28617697257)))) (.split (.leaf 64 .earlyPair (.coupled (221338648755) (28354263829))) (.leaf 64 .earlyPair (.coupled (222647835534) (28175005191))))) (.split (.split (.leaf 64 .earlyPair (.coupled (221443811284) (28044527584))) (.leaf 64 .earlyPair (.coupled (222760921837) (27857667857)))) (.leaf 128 .earlyPair (.coupled (224086434990) (27621743767)))))
theorem certifiedThreeSubtree1887_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1887 ⟨343597383680, 377957122048, 137438953472, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1887_supported : certifiedThreeSubtree1887.supported := by
  norm_num [certifiedThreeSubtree1887, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1888 : ProposedSubdivision := .split (.split (.split (.split (.leaf 64 .earlyPair (.coupled (220186512837) (28167285240))) (.leaf 64 .earlyPair (.coupled (221496167918) (27975114324)))) (.leaf 128 .earlyPair (.coupled (222838532149) (27739204191)))) (.split (.leaf 128 .earlyPair (.coupled (223010761110) (27407462145))) (.leaf 128 .earlyPair (.coupled (224463560985) (26966747444))))) (.split (.split (.leaf 128 .earlyPair (.coupled (224260825640) (27298929489))) (.leaf 128 .earlyPair (.coupled (225699952122) (26863845283)))) (.split (.leaf 128 .earlyPair (.coupled (225934672187) (26531371926))) (.leaf 64 .earlyPair (.coupled (228502499873) (26167449264)))))
theorem certifiedThreeSubtree1888_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1888 ⟨377957122048, 412316860416, 137438953472, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1888_supported : certifiedThreeSubtree1888.supported := by
  norm_num [certifiedThreeSubtree1888, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1889 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (223936941108) (27934772122))) (.leaf 128 .earlyPair (.coupled (225314359434) (27501343256)))) (.split (.leaf 128 .earlyPair (.coupled (225494325961) (27187299601))) (.leaf 128 .earlyPair (.coupled (226917835474) (26757857233))))) (.split (.split (.leaf 128 .earlyPair (.coupled (226705739106) (27072741241))) (.leaf 64 .earlyPair (.coupled (229224718726) (26718240742)))) (.split (.leaf 64 .earlyPair (.coupled (229459532948) (26400710654))) (.leaf 64 .earlyPair (.coupled (230918302555) (25978663580)))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (227156266648) (26433918752))) (.leaf 64 .earlyPair (.coupled (229721590383) (26074580288)))) (.split (.leaf 64 .earlyPair (.coupled (230014307622) (25740184120))) (.leaf 64 .earlyPair (.coupled (231545642894) (25318149000))))) (.split (.leaf 128 .earlyPair (.coupled (232386534269) (25655775001))) (.leaf 128 .earlyPair (.coupled (234332373675) (24904125687)))))
theorem certifiedThreeSubtree1889_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1889 ⟨343597383680, 412316860416, 206158430208, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1889_supported : certifiedThreeSubtree1889.supported := by
  norm_num [certifiedThreeSubtree1889, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1890 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.separate (241310300915) (71606517086))) (.leaf 128 .bestConstant (.separate (241594120786) (71488081594)))) (.split (.leaf 128 .earlyPair (.coupled (212465308063) (29710017026))) (.leaf 128 .bestConstant (.coupled (213175220437) (29304481546))))) (.split (.split (.leaf 128 .bestConstant (.separate (241896913890) (71347811706))) (.leaf 64 .bestConstant (.separate (244081893049) (71798675199)))) (.split (.leaf 64 .bestConstant (.coupled (214953517887) (28982164111))) (.leaf 64 .bestConstant (.separate (245420080988) (71900457837)))))) (.split (.split (.split (.leaf 128 .bestConstant (.coupled (213819226995) (29241769634))) (.leaf 128 .bestConstant (.coupled (214548626103) (28838434395)))) (.split (.leaf 128 .bestConstant (.coupled (215189036795) (28778899012))) (.leaf 64 .earlyPair (.coupled (217526741160) (28662394016))))) (.split (.split (.leaf 64 .bestConstant (.coupled (216348922764) (28515772809))) (.leaf 64 .bestConstant (.coupled (217641363033) (28307218864)))) (.leaf 128 .bestConstant (.coupled (219023502221) (28072139908)))))
theorem certifiedThreeSubtree1890_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1890 ⟨412316860416, 446676598784, 0, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1890_supported : certifiedThreeSubtree1890.supported := by
  norm_num [certifiedThreeSubtree1890, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1891 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.separate (244942071178) (71427684339))) (.leaf 128 .bestConstant (.separate (246324115254) (71044081307)))) (.leaf 128 .bestConstant (.separate (248026193047) (71373347623)))) (.split (.split (.leaf 64 .bestConstant (.coupled (220238677684) (27788348660))) (.leaf 64 .bestConstant (.coupled (221725365571) (27328323722)))) (.leaf 128 .bestConstant (.coupled (223184834876) (26971445802))))
theorem certifiedThreeSubtree1891_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1891 ⟨446676598784, 481036337152, 0, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1891_supported : certifiedThreeSubtree1891.supported := by
  norm_num [certifiedThreeSubtree1891, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1892 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 64 .earlyPair (.coupled (217635057509) (28403108430))) (.leaf 64 .bestConstant (.coupled (218932482097) (28200094686)))) (.split (.leaf 64 .earlyPair (.coupled (219040033751) (27948263104))) (.leaf 64 .bestConstant (.coupled (220356276000) (27743430298))))) (.split (.leaf 128 .bestConstant (.coupled (220479160462) (27614471865))) (.leaf 128 .bestConstant (.coupled (221954535311) (27162544774))))) (.split (.split (.leaf 128 .earlyPair (.coupled (221748853876) (27512711198))) (.leaf 128 .earlyPair (.coupled (223213660624) (27066380683)))) (.split (.leaf 128 .bestConstant (.coupled (223450104881) (26716311309))) (.leaf 128 .bestConstant (.coupled (224966320644) (26275720218)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (223233226730) (26874211221))) (.leaf 64 .bestConstant (.coupled (224762742413) (26425953450)))) (.leaf 128 .bestConstant (.coupled (226334800066) (26067310449)))) (.split (.split (.leaf 64 .bestConstant (.coupled (226314371468) (25983489338))) (.leaf 64 .bestConstant (.coupled (227888549533) (25546754253)))) (.leaf 64 .bestConstant (.coupled (230614125268) (25247831770)))))
theorem certifiedThreeSubtree1892_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1892 ⟨412316860416, 481036337152, 68719476736, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1892_supported : certifiedThreeSubtree1892.supported := by
  norm_num [certifiedThreeSubtree1892, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1893 : ProposedSubdivision := .split (.split (.split (.split (.leaf 64 .bestConstant (.separate (250063766636) (71383512625))) (.leaf 32 .bestConstant (.separate (254592024333) (71800812650)))) (.split (.leaf 64 .bestConstant (.coupled (226113971821) (26204528144))) (.leaf 32 .bestConstant (.coupled (231096514100) (25851798585))))) (.split (.leaf 128 .bestConstant (.separate (256480530393) (70232102775))) (.leaf 128 .bestConstant (.coupled (236741953707) (24600582356))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (229386211325) (25310219994))) (.leaf 32 .bestConstant (.coupled (235045682176) (24948425299)))) (.split (.leaf 64 .bestConstant (.coupled (233323276237) (24440192382))) (.leaf 64 .bestConstant (.coupled (238944719732) (23634330678))))) (.split (.split (.leaf 32 .bestConstant (.coupled (239671479720) (23777535829))) (.leaf 32 .bestConstant (.coupled (246248385494) (23276162695)))) (.split (.leaf 32 .bestConstant (.coupled (246551792533) (22929766474))) (.leaf 32 .bestConstant (.coupled (253239176977) (22430951511))))))
theorem certifiedThreeSubtree1893_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1893 ⟨481036337152, 549755813888, 0, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1893_supported : certifiedThreeSubtree1893.supported := by
  norm_num [certifiedThreeSubtree1893, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1894 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (224697773492) (26625568070))) (.leaf 128 .bestConstant (.coupled (226201607503) (26190226307)))) (.split (.leaf 64 .earlyPair (.coupled (227558614976) (25905925143))) (.leaf 64 .bestConstant (.coupled (229120231176) (25474084285))))) (.split (.split (.leaf 64 .earlyPair (.coupled (228793366577) (25824757092))) (.leaf 64 .earlyPair (.coupled (230340791641) (25397817867)))) (.leaf 128 .earlyPair (.coupled (231986534512) (25052752993))))) (.split (.split (.leaf 128 .bestConstant (.coupled (230788262395) (25121904202))) (.leaf 64 .bestConstant (.coupled (234530670438) (24386954278)))) (.split (.leaf 128 .bestConstant (.coupled (234678295446) (24274661132))) (.leaf 128 .bestConstant (.coupled (240345396477) (23497320645)))))
theorem certifiedThreeSubtree1894_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1894 ⟨412316860416, 481036337152, 137438953472, 206158430208⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1894_supported : certifiedThreeSubtree1894.supported := by
  norm_num [certifiedThreeSubtree1894, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1895 : ProposedSubdivision := .split (.split (.split (.leaf 128 .earlyPair (.coupled (233169664124) (24980098030))) (.leaf 128 .earlyPair (.coupled (235848941864) (24214704639)))) (.split (.leaf 128 .earlyPair (.coupled (236987829304) (24161133374))) (.leaf 128 .earlyPair (.coupled (242675870856) (23407788997))))) (.split (.split (.leaf 128 .bestConstant (.coupled (241515290732) (23458377732))) (.leaf 128 .bestConstant (.coupled (247255946040) (22694240692)))) (.split (.leaf 128 .bestConstant (.coupled (248425593861) (22655279619))) (.leaf 128 .bestConstant (.coupled (254247377833) (21904414055)))))
theorem certifiedThreeSubtree1895_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1895 ⟨412316860416, 481036337152, 206158430208, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1895_supported : certifiedThreeSubtree1895.supported := by
  norm_num [certifiedThreeSubtree1895, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1896 : ProposedSubdivision := .split (.split (.split (.split (.leaf 64 .bestConstant (.coupled (240160264132) (23593721308))) (.leaf 64 .bestConstant (.coupled (245857217986) (22802692109)))) (.split (.leaf 64 .bestConstant (.coupled (247062445362) (22777569278))) (.leaf 64 .bestConstant (.coupled (252842966467) (22000877127))))) (.split (.split (.leaf 64 .bestConstant (.coupled (251624389637) (22020807761))) (.leaf 32 .bestConstant (.coupled (260316434490) (21615761669)))) (.split (.leaf 64 .bestConstant (.coupled (258709197854) (21227384335))) (.leaf 64 .bestConstant (.coupled (264670765130) (20457631542)))))) (.split (.split (.split (.leaf 128 .bestConstant (.coupled (253070208223) (21932131452))) (.leaf 64 .bestConstant (.coupled (259921493646) (21214049756)))) (.split (.leaf 128 .bestConstant (.coupled (260151328890) (21155882068))) (.leaf 128 .bestConstant (.coupled (266147337935) (20410270763))))) (.split (.split (.leaf 64 .bestConstant (.coupled (265887213333) (20455030792))) (.leaf 64 .bestConstant (.coupled (271956653064) (19699890236)))) (.split (.leaf 128 .bestConstant (.coupled (272245130528) (19668078129))) (.leaf 128 .bestConstant (.coupled (278454310106) (18929724445))))))
theorem certifiedThreeSubtree1896_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1896 ⟨481036337152, 549755813888, 137438953472, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1896_supported : certifiedThreeSubtree1896.supported := by
  norm_num [certifiedThreeSubtree1896, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1897 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (235741629483) (29078541376))) (.leaf 128 .earlyPair (.coupled (236565675243) (28653585988)))) (.split (.leaf 128 .earlyPair (.coupled (237775648310) (28382267755))) (.leaf 64 .earlyPair (.coupled (240961874513) (28037475712))))) (.split (.split (.leaf 64 .earlyPair (.coupled (239710381225) (28314014144))) (.leaf 64 .earlyPair (.coupled (240461444468) (27893948021)))) (.leaf 128 .earlyPair (.coupled (240616779263) (27618817469))))) (.split (.split (.leaf 128 .earlyPair (.coupled (241408674450) (27755195383))) (.leaf 128 .earlyPair (.coupled (243881585532) (27030666369)))) (.split (.leaf 128 .earlyPair (.coupled (242788041462) (26908848761))) (.leaf 64 .earlyPair (.coupled (247585176383) (26255852086)))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (240085696141) (27480062113))) (.leaf 64 .earlyPair (.coupled (244305812721) (26853021007)))) (.split (.leaf 64 .earlyPair (.coupled (240163720555) (26739713932))) (.leaf 64 .earlyPair (.coupled (241767386185) (26044545934))))) (.split (.split (.leaf 64 .earlyPair (.coupled (242689694708) (26157650866))) (.leaf 64 .earlyPair (.coupled (244783891586) (25443294054)))) (.split (.leaf 64 .earlyPair (.coupled (243551968316) (25343047757))) (.leaf 64 .earlyPair (.coupled (245499784274) (24636986009))))))
theorem certifiedThreeSubtree1897_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1897 ⟨274877906944, 343597383680, 274877906944, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1897_supported : certifiedThreeSubtree1897.supported := by
  norm_num [certifiedThreeSubtree1897, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1898 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (231728258118) (26299590190))) (.leaf 128 .earlyPair (.coupled (233535985104) (25563841458)))) (.split (.leaf 128 .earlyPair (.coupled (234634030019) (25481040588))) (.leaf 64 .earlyPair (.coupled (237672230901) (24810197553))))) (.split (.split (.leaf 128 .earlyPair (.coupled (235454367435) (24835967671))) (.leaf 128 .earlyPair (.coupled (238112243711) (24095033984)))) (.split (.leaf 64 .earlyPair (.coupled (240310877951) (24077498577))) (.leaf 64 .earlyPair (.coupled (245994577404) (23343978943)))))) (.split (.split (.split (.leaf 64 .earlyPair (.coupled (238746168839) (24724985706))) (.leaf 64 .earlyPair (.coupled (241377372224) (24004159091)))) (.split (.leaf 64 .earlyPair (.coupled (242393237665) (23927853574))) (.leaf 64 .earlyPair (.coupled (248107361492) (23216914300))))) (.split (.split (.leaf 64 .earlyPair (.coupled (247075445145) (23282030079))) (.leaf 64 .earlyPair (.coupled (252830111898) (22559630967)))) (.split (.leaf 64 .earlyPair (.coupled (253875682545) (22505239028))) (.leaf 64 .earlyPair (.coupled (259709341637) (21793734833))))))
theorem certifiedThreeSubtree1898_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1898 ⟨343597383680, 412316860416, 274877906944, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1898_supported : certifiedThreeSubtree1898.supported := by
  norm_num [certifiedThreeSubtree1898, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
