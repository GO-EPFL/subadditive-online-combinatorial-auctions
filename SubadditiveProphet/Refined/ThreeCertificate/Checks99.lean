import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1786 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (222756327655) (32277813223))) (.leaf 256 .earlyPair (.coupled (223027622097) (32141462283)))) (.split (.leaf 256 .earlyPair (.coupled (223238416543) (32077810761))) (.leaf 128 .earlyPair (.coupled (225217239483) (32115498162))))) (.split (.split (.leaf 128 .earlyPair (.coupled (224420969349) (32066028590))) (.leaf 128 .earlyPair (.coupled (225254217731) (32034109301)))) (.leaf 256 .earlyPair (.coupled (224910055699) (31902144811))))
theorem certifiedThreeSubtree1786_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1786 ⟨223338299392, 240518168576, 206158430208, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1786_supported : certifiedThreeSubtree1786.supported := by
  norm_num [certifiedThreeSubtree1786, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1787 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (224874152195) (31984023065))) (.leaf 256 .earlyPair (.coupled (225340815590) (31780524733)))) (.split (.leaf 256 .earlyPair (.coupled (225373773458) (31696224776))) (.leaf 128 .earlyPair (.coupled (226961697997) (31550293241))))
theorem certifiedThreeSubtree1787_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1787 ⟨223338299392, 240518168576, 223338299392, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1787_supported : certifiedThreeSubtree1787.supported := by
  norm_num [certifiedThreeSubtree1787, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1788 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (224644640655) (32082112329))) (.leaf 128 .earlyPair (.coupled (225511966860) (32061215655)))) (.leaf 256 .earlyPair (.coupled (225167950116) (31931241980)))) (.split (.leaf 256 .earlyPair (.coupled (225272592146) (31858960222))) (.leaf 256 .earlyPair (.coupled (225736703353) (31658020089))))) (.split (.split (.leaf 256 .earlyPair (.coupled (225635256705) (31732966303))) (.leaf 128 .earlyPair (.coupled (227220550400) (31596987222)))) (.split (.leaf 128 .earlyPair (.coupled (227320520305) (31518249690))) (.leaf 128 .earlyPair (.coupled (227772228063) (31316372288)))))
theorem certifiedThreeSubtree1788_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1788 ⟨206158430208, 223338299392, 240518168576, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1788_supported : certifiedThreeSubtree1788.supported := by
  norm_num [certifiedThreeSubtree1788, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1789 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (225802018377) (31577096564))) (.leaf 128 .earlyPair (.coupled (227384651834) (31433754232)))) (.leaf 256 .earlyPair (.coupled (226993132019) (31359214553)))) (.split (.leaf 256 .earlyPair (.coupled (227410490549) (31244315590))) (.leaf 128 .earlyPair (.coupled (229002204388) (31000579805))))
theorem certifiedThreeSubtree1789_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1789 ⟨223338299392, 240518168576, 240518168576, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1789_supported : certifiedThreeSubtree1789.supported := by
  norm_num [certifiedThreeSubtree1789, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1790 : ProposedSubdivision := .split (.split (.split (.split (.leaf 256 .earlyPair (.coupled (224911480732) (31814507150))) (.leaf 256 .earlyPair (.coupled (225372515081) (31606327408)))) (.split (.leaf 128 .earlyPair (.coupled (226537276146) (31569673530))) (.leaf 128 .earlyPair (.coupled (227007794888) (31358775108))))) (.split (.leaf 256 .earlyPair (.coupled (226541571458) (31473300989))) (.leaf 256 .earlyPair (.coupled (227053594271) (31162590225))))) (.split (.split (.leaf 256 .earlyPair (.coupled (226743496521) (31270517462))) (.leaf 128 .earlyPair (.coupled (228648486057) (31000836550)))) (.split (.leaf 128 .earlyPair (.coupled (228843973134) (30898111337))) (.leaf 128 .earlyPair (.coupled (229598789649) (30570763921)))))
theorem certifiedThreeSubtree1790_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1790 ⟨240518168576, 274877906944, 206158430208, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1790_supported : certifiedThreeSubtree1790.supported := by
  norm_num [certifiedThreeSubtree1790, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1791 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (227437866383) (31053903736))) (.leaf 128 .earlyPair (.coupled (229110959979) (30794664714)))) (.split (.leaf 128 .earlyPair (.coupled (229450395492) (30690487868))) (.leaf 128 .earlyPair (.coupled (230001402472) (30373054709))))) (.split (.split (.leaf 128 .earlyPair (.coupled (229765618412) (30472262978))) (.leaf 128 .earlyPair (.coupled (230524914098) (30143458594)))) (.split (.leaf 128 .earlyPair (.coupled (230661810005) (30049028770))) (.leaf 64 .earlyPair (.coupled (234784690792) (30019318106)))))
theorem certifiedThreeSubtree1791_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1791 ⟨240518168576, 274877906944, 240518168576, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1791_supported : certifiedThreeSubtree1791.supported := by
  norm_num [certifiedThreeSubtree1791, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1792 : ProposedSubdivision := .split (.split (.split (.leaf 64 .bestConstant (.separate (263488131673) (68592716479))) (.leaf 64 .bestConstant (.separate (266389093568) (68971285236)))) (.split (.leaf 128 .bestConstant (.separate (262393959841) (68085045782))) (.leaf 128 .bestConstant (.separate (265351749201) (68393399602))))) (.split (.split (.leaf 128 .bestConstant (.separate (265040473814) (68627601333))) (.leaf 128 .bestConstant (.separate (267511239352) (68977521709)))) (.split (.leaf 256 .bestConstant (.separate (265552269173) (68396314141))) (.leaf 256 .bestConstant (.separate (268044621594) (68744255279)))))
theorem certifiedThreeSubtree1792_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1792 ⟨0, 34359738368, 274877906944, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1792_supported : certifiedThreeSubtree1792.supported := by
  norm_num [certifiedThreeSubtree1792, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1793 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (262805978835) (67827817073))) (.split (.leaf 128 .bestConstant (.separate (266075900493) (68187077953))) (.leaf 256 .bestConstant (.separate (264864337294) (67897399516))))) (.split (.split (.leaf 256 .bestConstant (.separate (263499189718) (67610382974))) (.split (.leaf 128 .bestConstant (.separate (264087381003) (67622803885))) (.leaf 256 .bestConstant (.separate (264055033965) (67461881174))))) (.split (.split (.leaf 128 .bestConstant (.separate (266105260324) (67908552261))) (.leaf 128 .bestConstant (.separate (266953579539) (68064520600)))) (.split (.leaf 256 .bestConstant (.separate (264875378222) (67613439098))) (.leaf 128 .bestConstant (.coupled (199668822142) (31324854182))))))
theorem certifiedThreeSubtree1793_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1793 ⟨0, 17179869184, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1793_supported : certifiedThreeSubtree1793.supported := by
  norm_num [certifiedThreeSubtree1793, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1794 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (266293550381) (68196239915))) (.leaf 256 .bestConstant (.separate (267289340841) (68225609486)))) (.split (.leaf 256 .bestConstant (.separate (268792161500) (68539753283))) (.split (.leaf 256 .bestConstant (.separate (267776642998) (68225188373))) (.leaf 128 .bestConstant (.coupled (202040931769) (31733087355)))))
theorem certifiedThreeSubtree1794_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1794 ⟨17179869184, 34359738368, 309237645312, 326417514496⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1794_supported : certifiedThreeSubtree1794.supported := by
  norm_num [certifiedThreeSubtree1794, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1795 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.separate (266299465269) (67914631447))) (.leaf 128 .bestConstant (.coupled (200835341730) (31522406685)))) (.leaf 256 .bestConstant (.coupled (200734429440) (31493080124)))) (.split (.leaf 256 .bestConstant (.coupled (201951766346) (31703137450))) (.leaf 128 .bestConstant (.coupled (203873882224) (31813152663))))
theorem certifiedThreeSubtree1795_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1795 ⟨17179869184, 34359738368, 326417514496, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1795_supported : certifiedThreeSubtree1795.supported := by
  norm_num [certifiedThreeSubtree1795, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1796 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (270068420152) (69340738259))) (.leaf 256 .bestConstant (.separate (271144951086) (69379356955)))) (.split (.split (.leaf 256 .bestConstant (.separate (269304042524) (68820281904))) (.leaf 256 .bestConstant (.separate (270337603620) (68860871046)))) (.split (.split (.leaf 128 .bestConstant (.separate (271366541455) (69152903051))) (.leaf 128 .bestConstant (.separate (273043861897) (69335060268)))) (.split (.leaf 256 .bestConstant (.separate (270858668157) (68867233616))) (.leaf 128 .bestConstant (.coupled (204546017982) (32187175781))))))
theorem certifiedThreeSubtree1796_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1796 ⟨34359738368, 51539607552, 274877906944, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1796_supported : certifiedThreeSubtree1796.supported := by
  norm_num [certifiedThreeSubtree1796, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1797 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (272467141775) (69467982938))) (.split (.leaf 128 .bestConstant (.separate (272950094599) (69479899430))) (.leaf 256 .bestConstant (.separate (272730215444) (69339621122))))) (.split (.split (.leaf 128 .bestConstant (.separate (274560753660) (69810338400))) (.leaf 256 .bestConstant (.separate (274353447044) (69670495820)))) (.split (.leaf 256 .bestConstant (.separate (274067412047) (69527252213))) (.leaf 256 .bestConstant (.coupled (205541563108) (32436177945)))))
theorem certifiedThreeSubtree1797_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1797 ⟨51539607552, 68719476736, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1797_supported : certifiedThreeSubtree1797.supported := by
  norm_num [certifiedThreeSubtree1797, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1798 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.separate (272449990435) (69195638043))) (.leaf 256 .bestConstant (.separate (273777099186) (69379910531)))) (.split (.leaf 128 .bestConstant (.coupled (205155728386) (32179746895))) (.leaf 128 .bestConstant (.coupled (206672760176) (32393985990))))) (.split (.split (.leaf 256 .bestConstant (.coupled (205310811288) (32294373480))) (.leaf 256 .bestConstant (.coupled (206387994810) (32400726236)))) (.split (.leaf 128 .bestConstant (.coupled (207290293354) (32382884575))) (.leaf 128 .bestConstant (.coupled (208824459150) (32594461987)))))
theorem certifiedThreeSubtree1798_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1798 ⟨51539607552, 68719476736, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1798_supported : certifiedThreeSubtree1798.supported := by
  norm_num [certifiedThreeSubtree1798, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1799 : ProposedSubdivision := .split (.split (.split (.split (.leaf 256 .bestConstant (.separate (269298879120) (68543290628))) (.leaf 128 .bestConstant (.coupled (203279241980) (31955082171)))) (.leaf 256 .bestConstant (.coupled (203200957754) (31924409890)))) (.split (.split (.leaf 128 .bestConstant (.coupled (203876720738) (31947365848))) (.leaf 128 .bestConstant (.coupled (205372381833) (32157782203)))) (.leaf 256 .bestConstant (.coupled (205294422475) (32122920241))))) (.split (.split (.leaf 256 .bestConstant (.coupled (204007402582) (31896450081))) (.leaf 128 .bestConstant (.coupled (205933707138) (31992048202)))) (.split (.leaf 128 .bestConstant (.coupled (207233857885) (32210800755))) (.leaf 128 .bestConstant (.coupled (208025255818) (32166725793)))))
theorem certifiedThreeSubtree1799_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1799 ⟨34359738368, 51539607552, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1799_supported : certifiedThreeSubtree1799.supported := by
  norm_num [certifiedThreeSubtree1799, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1800 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (206603434341) (32358081582))) (.leaf 256 .bestConstant (.coupled (207417141901) (32315967679)))) (.split (.leaf 256 .bestConstant (.coupled (208752506550) (32554059635))) (.leaf 256 .bestConstant (.coupled (209560569394) (32502511821))))) (.split (.split (.leaf 128 .bestConstant (.coupled (209354373505) (32389622452))) (.leaf 128 .bestConstant (.coupled (210140547859) (32336249538)))) (.split (.leaf 128 .bestConstant (.coupled (211484861617) (32559996326))) (.leaf 128 .bestConstant (.coupled (212246763180) (32492795986)))))
theorem certifiedThreeSubtree1800_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1800 ⟨51539607552, 68719476736, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1800_supported : certifiedThreeSubtree1800.supported := by
  norm_num [certifiedThreeSubtree1800, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1801 : ProposedSubdivision := .split (.split (.split (.split (.leaf 256 .bestConstant (.separate (263515033853) (30810563478))) (.leaf 128 .bestConstant (.coupled (198547741970) (31142262430)))) (.leaf 256 .bestConstant (.separate (266314950483) (31113620838)))) (.split (.leaf 256 .bestConstant (.coupled (199554892767) (31295956909))) (.leaf 128 .bestConstant (.coupled (202280161141) (31421537357))))) (.split (.split (.leaf 128 .bestConstant (.separate (268737333619) (31246967102))) (.leaf 128 .bestConstant (.separate (269646294666) (31230204539)))) (.split (.leaf 128 .bestConstant (.coupled (203036912913) (31400588056))) (.leaf 64 .bestConstant (.coupled (206007016501) (31642907385)))))
theorem certifiedThreeSubtree1801_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1801 ⟨0, 17179869184, 343597383680, 377957122048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1801_supported : certifiedThreeSubtree1801.supported := by
  norm_num [certifiedThreeSubtree1801, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1802 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.coupled (202638517934) (31610898462))) (.leaf 128 .bestConstant (.coupled (203409501149) (31585384199)))) (.leaf 256 .bestConstant (.coupled (204496800304) (31886680022)))) (.split (.leaf 128 .bestConstant (.coupled (205112196839) (31781055179))) (.leaf 128 .bestConstant (.coupled (207133595904) (31928539929))))
theorem certifiedThreeSubtree1802_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1802 ⟨17179869184, 34359738368, 343597383680, 377957122048⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1802_supported : certifiedThreeSubtree1802.supported := by
  norm_num [certifiedThreeSubtree1802, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1803 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.separate (271694443430) (31432510986))) (.leaf 64 .bestConstant (.coupled (207660734505) (32025466031)))) (.leaf 128 .bestConstant (.separate (277279436509) (31916377986)))) (.split (.split (.leaf 64 .bestConstant (.coupled (210486478933) (31944158759))) (.leaf 64 .bestConstant (.coupled (211688297996) (32270348850)))) (.leaf 128 .bestConstant (.coupled (211336259585) (32144711509))))
theorem certifiedThreeSubtree1803_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1803 ⟨0, 34359738368, 377957122048, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1803_supported : certifiedThreeSubtree1803.supported := by
  norm_num [certifiedThreeSubtree1803, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1804 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (206716244772) (31952726775))) (.leaf 64 .bestConstant (.coupled (209746617485) (32367271933)))) (.leaf 128 .bestConstant (.coupled (209768319701) (32336378299)))) (.split (.leaf 128 .bestConstant (.coupled (209185197791) (32072549601))) (.leaf 128 .bestConstant (.coupled (211258349875) (32211796049))))) (.split (.split (.leaf 128 .bestConstant (.coupled (211872677527) (32488427920))) (.leaf 128 .bestConstant (.coupled (213907965499) (32612368806)))) (.split (.leaf 128 .bestConstant (.coupled (213337701992) (32343064599))) (.leaf 128 .bestConstant (.coupled (215282311375) (32430458417)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (212884297260) (32179599855))) (.leaf 64 .bestConstant (.coupled (215815003320) (32501406473)))) (.leaf 128 .bestConstant (.coupled (215433859466) (32357046479)))) (.split (.split (.leaf 64 .bestConstant (.coupled (216966805630) (32385195960))) (.leaf 64 .bestConstant (.coupled (219712685371) (32640132782)))) (.leaf 128 .bestConstant (.coupled (219209376276) (32455870187)))))
theorem certifiedThreeSubtree1804_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1804 ⟨34359738368, 68719476736, 343597383680, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1804_supported : certifiedThreeSubtree1804.supported := by
  norm_num [certifiedThreeSubtree1804, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1805 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.separate (274928980691) (69696392305))) (.leaf 512 .bestConstant (.coupled (206286130435) (32631330066)))) (.split (.leaf 256 .bestConstant (.coupled (206625966323) (32545446547))) (.leaf 256 .bestConstant (.coupled (207713939689) (32652516218))))
theorem certifiedThreeSubtree1805_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1805 ⟨68719476736, 77309411328, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1805_supported : certifiedThreeSubtree1805.supported := by
  norm_num [certifiedThreeSubtree1805, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1806 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (207367633739) (32738721784))) (.leaf 512 .bestConstant (.coupled (208399285668) (32829175143)))) (.split (.leaf 256 .bestConstant (.coupled (208766972303) (32746855992))) (.leaf 256 .bestConstant (.coupled (209769672908) (32824463759))))
theorem certifiedThreeSubtree1806_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1806 ⟨77309411328, 85899345920, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1806_supported : certifiedThreeSubtree1806.supported := by
  norm_num [certifiedThreeSubtree1806, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1807 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (207470271190) (32505309575))) (.leaf 256 .bestConstant (.coupled (208543576922) (32604386119)))) (.split (.leaf 128 .bestConstant (.coupled (209445123939) (32579297171))) (.leaf 128 .bestConstant (.coupled (210954096130) (32776951721))))) (.split (.split (.leaf 256 .bestConstant (.coupled (209568305643) (32687221979))) (.leaf 256 .bestConstant (.coupled (210544723971) (32754171430)))) (.split (.leaf 128 .bestConstant (.coupled (211485969267) (32733378292))) (.leaf 128 .bestConstant (.coupled (212904989227) (32900035081)))))
theorem certifiedThreeSubtree1807_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1807 ⟨68719476736, 85899345920, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1807_supported : certifiedThreeSubtree1807.supported := by
  norm_num [certifiedThreeSubtree1807, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1808 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (209381742589) (32903170926))) (.leaf 512 .bestConstant (.coupled (210318108316) (32961850483)))) (.split (.leaf 256 .bestConstant (.coupled (210725244458) (32886507309))) (.leaf 256 .bestConstant (.coupled (211636613290) (32934053665))))
theorem certifiedThreeSubtree1808_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1808 ⟨85899345920, 94489280512, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1808_supported : certifiedThreeSubtree1808.supported := by
  norm_num [certifiedThreeSubtree1808, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
