import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1831 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (226487536823) (31679435478))) (.leaf 256 .earlyPair (.coupled (227190230311) (31429777932)))) (.split (.leaf 128 .bestConstant (.coupled (228504322721) (31362673406))) (.leaf 128 .earlyPair (.coupled (229188355052) (31104488453))))) (.split (.split (.leaf 128 .earlyPair (.coupled (228957648788) (31228654776))) (.leaf 128 .earlyPair (.coupled (229559159322) (30953167371)))) (.split (.leaf 128 .earlyPair (.coupled (229822150820) (30834928726))) (.leaf 128 .earlyPair (.coupled (230408964148) (30555147874)))))
theorem certifiedThreeSubtree1831_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1831 ⟨171798691840, 206158430208, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1831_supported : certifiedThreeSubtree1831.supported := by
  norm_num [certifiedThreeSubtree1831, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1832 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (226150331936) (31901936333))) (.leaf 128 .bestConstant (.coupled (227049169650) (31694013667)))) (.split (.leaf 128 .bestConstant (.coupled (227078956645) (31546890808))) (.leaf 128 .bestConstant (.coupled (227952790830) (31330090150))))) (.split (.split (.leaf 128 .bestConstant (.coupled (227883277863) (31469830155))) (.leaf 128 .bestConstant (.coupled (228657539005) (31231080266)))) (.split (.leaf 128 .bestConstant (.coupled (228764756008) (31098249175))) (.leaf 128 .bestConstant (.coupled (229519411856) (30852924528)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (230189213001) (31322348355))) (.leaf 64 .bestConstant (.coupled (232047107518) (31295874580)))) (.leaf 128 .bestConstant (.coupled (231262516789) (31037372020)))) (.split (.split (.leaf 64 .bestConstant (.coupled (231832084452) (30848401910))) (.leaf 64 .bestConstant (.coupled (233601171000) (30792996623)))) (.leaf 128 .bestConstant (.coupled (232798871556) (30533230883)))))
theorem certifiedThreeSubtree1832_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1832 ⟨137438953472, 171798691840, 343597383680, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1832_supported : certifiedThreeSubtree1832.supported := by
  norm_num [certifiedThreeSubtree1832, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1833 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (229376276018) (30979266008))) (.leaf 128 .earlyPair (.coupled (230043328160) (30715723130)))) (.split (.leaf 64 .bestConstant (.coupled (232441905857) (30713162107))) (.leaf 64 .bestConstant (.coupled (234152946705) (30641454467))))) (.split (.split (.leaf 128 .earlyPair (.coupled (230662114886) (30441643061))) (.leaf 64 .earlyPair (.coupled (234548890690) (30467902530)))) (.leaf 128 .earlyPair (.coupled (233763140934) (30206583851))))) (.split (.split (.leaf 128 .bestConstant (.coupled (233358456584) (30380520225))) (.leaf 128 .bestConstant (.coupled (234138696983) (29987033014)))) (.split (.leaf 128 .bestConstant (.coupled (234546270148) (29805756049))) (.leaf 128 .bestConstant (.coupled (235306261532) (29406851360)))))
theorem certifiedThreeSubtree1833_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1833 ⟨171798691840, 206158430208, 343597383680, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1833_supported : certifiedThreeSubtree1833.supported := by
  norm_num [certifiedThreeSubtree1833, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1834 : ProposedSubdivision := .split (.split (.split (.split (.leaf 256 .earlyPair (.coupled (227252755318) (31413510199))) (.leaf 256 .earlyPair (.coupled (227791889943) (31128579817)))) (.split (.leaf 128 .earlyPair (.coupled (229256054023) (31070484084))) (.leaf 128 .earlyPair (.coupled (229781426258) (30779516703))))) (.split (.split (.leaf 128 .earlyPair (.coupled (229410101722) (30890447841))) (.leaf 128 .earlyPair (.coupled (229864639012) (30585568627)))) (.split (.leaf 128 .earlyPair (.coupled (230264724767) (30479891231))) (.leaf 128 .earlyPair (.coupled (230708327165) (30172483047)))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (230114864684) (30667760346))) (.leaf 128 .earlyPair (.coupled (230627539220) (30373435964)))) (.split (.leaf 128 .earlyPair (.coupled (230951703402) (30266178933))) (.leaf 64 .earlyPair (.coupled (234799894839) (30274414116))))) (.split (.split (.leaf 128 .earlyPair (.coupled (231099670115) (30071094882))) (.leaf 64 .earlyPair (.coupled (234914956150) (30062746600)))) (.leaf 128 .earlyPair (.coupled (234149483603) (29802678732)))))
theorem certifiedThreeSubtree1834_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1834 ⟨206158430208, 240518168576, 274877906944, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1834_supported : certifiedThreeSubtree1834.supported := by
  norm_num [certifiedThreeSubtree1834, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1835 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (230316395870) (30273131624))) (.leaf 128 .earlyPair (.coupled (230874120003) (29953905084)))) (.split (.leaf 64 .earlyPair (.coupled (233422117764) (29958378593))) (.leaf 64 .earlyPair (.coupled (235089596955) (29834398485))))) (.split (.split (.leaf 64 .earlyPair (.coupled (233851115610) (29725331746))) (.leaf 64 .earlyPair (.coupled (235647758815) (29590654568)))) (.leaf 128 .earlyPair (.coupled (234854836654) (29334098135))))) (.split (.split (.leaf 128 .earlyPair (.coupled (234314049480) (29575831231))) (.leaf 128 .earlyPair (.coupled (235115818263) (29158358779)))) (.split (.leaf 128 .earlyPair (.coupled (235668805510) (28912570426))) (.leaf 64 .earlyPair (.coupled (238764945261) (28578945971)))))
theorem certifiedThreeSubtree1835_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1835 ⟨240518168576, 274877906944, 274877906944, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1835_supported : certifiedThreeSubtree1835.supported := by
  norm_num [certifiedThreeSubtree1835, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1836 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 64 .earlyPair (.coupled (233994552794) (29970573572))) (.leaf 64 .earlyPair (.coupled (235599711581) (29864271411)))) (.leaf 128 .earlyPair (.coupled (234810456635) (29606203336)))) (.split (.leaf 128 .earlyPair (.coupled (234940182014) (29389955001))) (.leaf 128 .earlyPair (.coupled (235712223195) (28980081826))))) (.split (.split (.leaf 128 .earlyPair (.coupled (235576320031) (29201412834))) (.leaf 64 .earlyPair (.coupled (238533706375) (28889983593)))) (.leaf 128 .earlyPair (.coupled (237733040021) (28663943601))))) (.split (.split (.split (.leaf 128 .earlyPair (.coupled (235894979229) (28744124323))) (.leaf 64 .earlyPair (.coupled (238908192296) (28417442407)))) (.leaf 128 .earlyPair (.coupled (238491696949) (28165103495)))) (.split (.leaf 128 .earlyPair (.coupled (238639298561) (28008660018))) (.leaf 128 .earlyPair (.coupled (239858801501) (27338995875)))))
theorem certifiedThreeSubtree1836_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1836 ⟨206158430208, 274877906944, 343597383680, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1836_supported : certifiedThreeSubtree1836.supported := by
  norm_num [certifiedThreeSubtree1836, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1837 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (232071186676) (30662357229))) (.leaf 64 .bestConstant (.coupled (235045788374) (30402623689)))) (.split (.leaf 128 .bestConstant (.coupled (233576943850) (30148170644))) (.leaf 64 .bestConstant (.coupled (236525621154) (29870496254))))) (.split (.leaf 128 .bestConstant (.coupled (234781166990) (30029797809))) (.leaf 128 .bestConstant (.coupled (236226632868) (29486684315))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (237097589982) (29697042741))) (.leaf 64 .bestConstant (.coupled (237823042344) (29302887627)))) (.leaf 128 .bestConstant (.coupled (237266778752) (29107867849)))) (.split (.leaf 128 .bestConstant (.coupled (237500573108) (28911569785))) (.leaf 64 .bestConstant (.coupled (240824137527) (28395826665)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (238299357128) (29367258768))) (.leaf 64 .bestConstant (.coupled (239711580861) (28804873510)))) (.split (.leaf 64 .bestConstant (.coupled (236679220686) (28618876467))) (.leaf 64 .bestConstant (.coupled (237910507824) (28047905083))))) (.split (.split (.leaf 64 .bestConstant (.coupled (237982415463) (28231258364))) (.leaf 64 .bestConstant (.coupled (238931362673) (27619267939)))) (.split (.leaf 64 .bestConstant (.coupled (238984976918) (27453239310))) (.leaf 64 .bestConstant (.coupled (239919049875) (26839480999))))))
theorem certifiedThreeSubtree1837_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1837 ⟨137438953472, 206158430208, 412316860416, 549755813888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1837_supported : certifiedThreeSubtree1837.supported := by
  norm_num [certifiedThreeSubtree1837, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1838 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (238270929724) (28488567948))) (.leaf 128 .earlyPair (.coupled (239145956047) (27849878358)))) (.split (.leaf 128 .bestConstant (.coupled (236474187932) (27703948742))) (.leaf 64 .bestConstant (.coupled (239360961769) (27137561644))))) (.split (.split (.leaf 128 .earlyPair (.coupled (236676767644) (27210167125))) (.leaf 64 .earlyPair (.coupled (239890406541) (26610729006)))) (.split (.leaf 64 .bestConstant (.coupled (240002863233) (26479483816))) (.leaf 64 .earlyPair (.coupled (240871578082) (25811250260)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (239748222600) (26989680638))) (.leaf 64 .bestConstant (.coupled (240444971996) (26346032232)))) (.split (.leaf 64 .bestConstant (.coupled (240726191001) (26210403839))) (.leaf 32 .bestConstant (.coupled (247932582932) (26026540696))))) (.split (.split (.leaf 64 .bestConstant (.coupled (241031521641) (25691251858))) (.leaf 32 .bestConstant (.coupled (248316685361) (25472627741)))) (.leaf 128 .bestConstant (.coupled (244249442335) (24979069337)))))
theorem certifiedThreeSubtree1838_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1838 ⟨206158430208, 274877906944, 412316860416, 549755813888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1838_supported : certifiedThreeSubtree1838.supported := by
  norm_num [certifiedThreeSubtree1838, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1839 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285336415534) (69993273378))) (.leaf 512 .earlyPair (.separate (285933798569) (70179691010)))
theorem certifiedThreeSubtree1839_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1839 ⟨274877906944, 292057776128, 0, 17179869184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1839_supported : certifiedThreeSubtree1839.supported := by
  norm_num [certifiedThreeSubtree1839, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1840 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (286438464146) (70257616079))) (.leaf 512 .earlyPair (.separate (286316146710) (70229501860)))) (.split (.leaf 256 .earlyPair (.separate (287077148748) (70428685365))) (.leaf 512 .earlyPair (.separate (286977754818) (70394148745))))
theorem certifiedThreeSubtree1840_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1840 ⟨274877906944, 292057776128, 17179869184, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1840_supported : certifiedThreeSubtree1840.supported := by
  norm_num [certifiedThreeSubtree1840, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1841 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286734888055) (70417793387))) (.leaf 512 .earlyPair (.separate (287720111501) (70634224129)))
theorem certifiedThreeSubtree1841_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1841 ⟨292057776128, 309237645312, 0, 17179869184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1841_supported : certifiedThreeSubtree1841.supported := by
  norm_num [certifiedThreeSubtree1841, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1842 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (287911851654) (70603678818))) (.leaf 512 .earlyPair (.separate (287830991400) (70540619023)))) (.split (.split (.leaf 128 .earlyPair (.separate (288961080984) (70811161152))) (.leaf 128 .earlyPair (.separate (289985819415) (70882083208)))) (.leaf 512 .earlyPair (.separate (288857482906) (70666415541))))
theorem certifiedThreeSubtree1842_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1842 ⟨292057776128, 309237645312, 17179869184, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1842_supported : certifiedThreeSubtree1842.supported := by
  norm_num [certifiedThreeSubtree1842, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1843 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.separate (286367510368) (70332205923))) (.leaf 256 .earlyPair (.separate (286657828432) (70358153938)))) (.split (.leaf 256 .earlyPair (.separate (287039169507) (70520302453))) (.leaf 256 .earlyPair (.separate (287345670569) (70560449563))))) (.split (.split (.leaf 256 .earlyPair (.separate (286998126275) (70425182330))) (.leaf 256 .earlyPair (.separate (287386368792) (70487786601)))) (.split (.leaf 256 .earlyPair (.separate (287700680133) (70610470965))) (.leaf 256 .earlyPair (.separate (288103458658) (70656345488)))))
theorem certifiedThreeSubtree1843_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1843 ⟨274877906944, 292057776128, 34359738368, 51539607552⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1843_supported : certifiedThreeSubtree1843.supported := by
  norm_num [certifiedThreeSubtree1843, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1844 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286907894800) (70498958842))) (.leaf 512 .earlyPair (.separate (287225130336) (70539291872)))
theorem certifiedThreeSubtree1844_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1844 ⟨274877906944, 283467841536, 51539607552, 60129542144⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1844_supported : certifiedThreeSubtree1844.supported := by
  norm_num [certifiedThreeSubtree1844, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1845 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (287176688199) (70596578843))) (.leaf 1024 .earlyPair (.separate (287506005589) (70621549609)))
theorem certifiedThreeSubtree1845_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1845 ⟨274877906944, 283467841536, 60129542144, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1845_supported : certifiedThreeSubtree1845.supported := by
  norm_num [certifiedThreeSubtree1845, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1846 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (287590077501) (70575447693))) (.leaf 512 .earlyPair (.separate (288000527601) (70607182141)))
theorem certifiedThreeSubtree1846_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1846 ⟨283467841536, 292057776128, 51539607552, 60129542144⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1846_supported : certifiedThreeSubtree1846.supported := by
  norm_num [certifiedThreeSubtree1846, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1847 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.separate (287744136138) (70583802958))) (.leaf 256 .earlyPair (.coupled (217992674220) (33661701964)))) (.leaf 512 .earlyPair (.coupled (217913810918) (33635658240)))
theorem certifiedThreeSubtree1847_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1847 ⟨283467841536, 292057776128, 60129542144, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1847_supported : certifiedThreeSubtree1847.supported := by
  norm_num [certifiedThreeSubtree1847, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1848 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.separate (287821221696) (70545933234))) (.leaf 256 .earlyPair (.separate (288298774756) (70599000068)))) (.split (.leaf 256 .earlyPair (.separate (288550235044) (70697480791))) (.leaf 256 .earlyPair (.separate (289038485633) (70733547954))))) (.split (.split (.leaf 256 .earlyPair (.separate (288817919121) (70646972607))) (.leaf 256 .earlyPair (.separate (289376608584) (70689613724)))) (.split (.leaf 256 .earlyPair (.separate (289568177394) (70764752260))) (.leaf 256 .earlyPair (.coupled (219260193135) (33474581856)))))
theorem certifiedThreeSubtree1848_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1848 ⟨292057776128, 309237645312, 34359738368, 51539607552⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1848_supported : certifiedThreeSubtree1848.supported := by
  norm_num [certifiedThreeSubtree1848, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1849 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.separate (288454506033) (70634287386))) (.leaf 512 .earlyPair (.separate (288949540485) (70656432343)))) (.split (.leaf 512 .earlyPair (.coupled (218331149303) (33478976479))) (.leaf 256 .earlyPair (.coupled (219386316159) (33352242164))))
theorem certifiedThreeSubtree1849_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1849 ⟨292057776128, 300647710720, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1849_supported : certifiedThreeSubtree1849.supported := by
  norm_num [certifiedThreeSubtree1849, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1850 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (219322435963) (33413516936))) (.leaf 256 .earlyPair (.coupled (219828614818) (33249553929)))) (.split (.leaf 256 .earlyPair (.coupled (219873765276) (33189784134))) (.leaf 256 .earlyPair (.coupled (220392157515) (33024917435))))
theorem certifiedThreeSubtree1850_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1850 ⟨300647710720, 309237645312, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1850_supported : certifiedThreeSubtree1850.supported := by
  norm_num [certifiedThreeSubtree1850, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1851 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (288871590185) (70827206235))) (.leaf 512 .earlyPair (.separate (290173278886) (70995117216)))
theorem certifiedThreeSubtree1851_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1851 ⟨309237645312, 326417514496, 0, 17179869184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1851_supported : certifiedThreeSubtree1851.supported := by
  norm_num [certifiedThreeSubtree1851, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1852 : ProposedSubdivision := .split (.split (.split (.leaf 128 .earlyPair (.separate (290094945693) (70947875703))) (.leaf 256 .earlyPair (.separate (289034995319) (70599323667)))) (.leaf 512 .earlyPair (.separate (290040552148) (70769693525)))) (.split (.leaf 512 .earlyPair (.separate (290569228075) (70798333165))) (.leaf 512 .earlyPair (.separate (291365127386) (70848750574))))
theorem certifiedThreeSubtree1852_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1852 ⟨309237645312, 326417514496, 17179869184, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1852_supported : certifiedThreeSubtree1852.supported := by
  norm_num [certifiedThreeSubtree1852, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1853 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (291226743633) (71029043785))) (.leaf 256 .earlyPair (.separate (292049579238) (71058364228)))) (.split (.leaf 256 .earlyPair (.separate (292778073330) (71152454796))) (.leaf 256 .earlyPair (.separate (293609490225) (71147411403))))
theorem certifiedThreeSubtree1853_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1853 ⟨326417514496, 343597383680, 0, 17179869184⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1853_supported : certifiedThreeSubtree1853.supported := by
  norm_num [certifiedThreeSubtree1853, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
