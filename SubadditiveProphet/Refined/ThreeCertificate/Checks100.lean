import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1809 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211211220553) (33006257338))) (.leaf 512 .bestConstant (.coupled (212063678587) (33037347559)))) (.split (.leaf 256 .bestConstant (.coupled (212506458159) (32968079762))) (.leaf 256 .bestConstant (.coupled (213337235837) (32989481647))))
theorem certifiedThreeSubtree1809_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1809 ⟨94489280512, 103079215104, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1809_supported : certifiedThreeSubtree1809.supported := by
  norm_num [certifiedThreeSubtree1809, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1810 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (211475858388) (32806330214))) (.leaf 256 .bestConstant (.coupled (212364477539) (32844700893)))) (.split (.leaf 128 .bestConstant (.coupled (213341599881) (32827481842))) (.leaf 128 .bestConstant (.coupled (214682165296) (32967083687))))) (.split (.split (.leaf 256 .bestConstant (.coupled (213213119024) (32870202418))) (.leaf 256 .bestConstant (.coupled (214024112787) (32883678750)))) (.split (.leaf 128 .bestConstant (.coupled (215033915429) (32869454902))) (.leaf 128 .bestConstant (.coupled (216305699254) (32985311507)))))
theorem certifiedThreeSubtree1810_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1810 ⟨85899345920, 103079215104, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1810_supported : certifiedThreeSubtree1810.supported := by
  norm_num [certifiedThreeSubtree1810, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1811 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (210848272662) (32723870900))) (.leaf 256 .bestConstant (.coupled (211607289925) (32651856117)))) (.split (.leaf 256 .bestConstant (.coupled (212758078871) (32833031963))) (.leaf 256 .bestConstant (.coupled (213470726709) (32742321155))))) (.split (.leaf 256 .bestConstant (.coupled (213266476154) (32767745082))) (.leaf 256 .bestConstant (.coupled (215047059069) (32823950336))))
theorem certifiedThreeSubtree1811_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1811 ⟨68719476736, 85899345920, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1811_supported : certifiedThreeSubtree1811.supported := by
  norm_num [certifiedThreeSubtree1811, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1812 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (214500057710) (32888417173))) (.leaf 256 .bestConstant (.coupled (215172453729) (32781569956)))) (.split (.leaf 256 .bestConstant (.coupled (216093344850) (32896875548))) (.leaf 256 .bestConstant (.coupled (216730650758) (32776061515))))) (.split (.leaf 256 .bestConstant (.coupled (216677137173) (32833331311))) (.leaf 256 .bestConstant (.coupled (218173176171) (32801683281))))
theorem certifiedThreeSubtree1812_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1812 ⟨85899345920, 103079215104, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1812_supported : certifiedThreeSubtree1812.supported := by
  norm_num [certifiedThreeSubtree1812, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1813 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (213445796840) (33107695748))) (.leaf 256 .bestConstant (.coupled (214223213056) (33113499819)))) (.split (.leaf 256 .bestConstant (.coupled (214131203446) (32999082720))) (.leaf 256 .bestConstant (.coupled (214890438181) (32997640871))))) (.split (.split (.leaf 256 .bestConstant (.coupled (214966634727) (33108459995))) (.leaf 256 .bestConstant (.coupled (215677919927) (33093259109)))) (.split (.leaf 256 .bestConstant (.coupled (215616854869) (32985854876))) (.leaf 256 .bestConstant (.coupled (216312221327) (32964370014)))))
theorem certifiedThreeSubtree1813_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1813 ⟨103079215104, 120259084288, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1813_supported : certifiedThreeSubtree1813.supported := by
  norm_num [certifiedThreeSubtree1813, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1814 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (214799601890) (32885906239))) (.leaf 128 .bestConstant (.coupled (217159163584) (33087717933)))) (.split (.leaf 128 .bestConstant (.coupled (216581350166) (32865904736))) (.leaf 128 .bestConstant (.coupled (217792549115) (32960814385))))) (.split (.split (.leaf 128 .bestConstant (.coupled (217381213045) (32954144619))) (.leaf 128 .bestConstant (.coupled (218553401595) (33037282437)))) (.leaf 256 .bestConstant (.coupled (218303442482) (32935989688))))
theorem certifiedThreeSubtree1814_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1814 ⟨103079215104, 120259084288, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1814_supported : certifiedThreeSubtree1814.supported := by
  norm_num [certifiedThreeSubtree1814, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1815 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (216358784980) (33068528037))) (.leaf 256 .bestConstant (.coupled (217010817608) (33034850535)))) (.split (.leaf 256 .bestConstant (.coupled (216978172113) (32933783053))) (.leaf 256 .bestConstant (.coupled (217616220763) (32894646706))))) (.split (.split (.leaf 256 .bestConstant (.coupled (217635488648) (32992767527))) (.leaf 256 .bestConstant (.coupled (218234162519) (32942780952)))) (.split (.leaf 256 .bestConstant (.coupled (218227770672) (32847473609))) (.leaf 256 .bestConstant (.coupled (218814124784) (32792739848)))))
theorem certifiedThreeSubtree1815_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1815 ⟨120259084288, 137438953472, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1815_supported : certifiedThreeSubtree1815.supported := by
  norm_num [certifiedThreeSubtree1815, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1816 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.coupled (218711249627) (32886354448))) (.leaf 128 .bestConstant (.coupled (219834129303) (32952224008)))) (.leaf 256 .bestConstant (.coupled (219563618339) (32844844654)))) (.split (.split (.leaf 128 .bestConstant (.coupled (219933466894) (32786114567))) (.leaf 128 .bestConstant (.coupled (221012453699) (32836569096)))) (.leaf 256 .bestConstant (.coupled (220724196585) (32724158133))))
theorem certifiedThreeSubtree1816_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1816 ⟨120259084288, 137438953472, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1816_supported : certifiedThreeSubtree1816.supported := by
  norm_num [certifiedThreeSubtree1816, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1817 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (217554141015) (32864207446))) (.leaf 256 .bestConstant (.coupled (218160742192) (32731277578)))) (.split (.leaf 256 .bestConstant (.coupled (218896250661) (32795356996))) (.leaf 128 .bestConstant (.coupled (220596819549) (32739731598))))) (.split (.leaf 256 .bestConstant (.coupled (219549202920) (32733944728))) (.leaf 256 .bestConstant (.coupled (220817237809) (32634349231))))
theorem certifiedThreeSubtree1817_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1817 ⟨103079215104, 120259084288, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1817_supported : certifiedThreeSubtree1817.supported := by
  norm_num [certifiedThreeSubtree1817, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1818 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (220131505974) (32694563823))) (.leaf 128 .bestConstant (.coupled (221806952975) (32625980932)))) (.split (.leaf 256 .bestConstant (.coupled (221270104020) (32565483458))) (.leaf 128 .bestConstant (.coupled (222923529488) (32485375683))))) (.split (.leaf 256 .bestConstant (.coupled (221987638170) (32506546254))) (.leaf 256 .bestConstant (.coupled (223069373495) (32353697904))))
theorem certifiedThreeSubtree1818_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1818 ⟨120259084288, 137438953472, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1818_supported : certifiedThreeSubtree1818.supported := by
  norm_num [certifiedThreeSubtree1818, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1819 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (215766020409) (32681081077))) (.leaf 128 .bestConstant (.coupled (217466459305) (32701426975)))) (.split (.leaf 128 .bestConstant (.coupled (217060828766) (32467385930))) (.leaf 128 .bestConstant (.coupled (218692088024) (32460240802))))) (.split (.split (.leaf 128 .bestConstant (.coupled (219026827460) (32679463117))) (.leaf 128 .bestConstant (.coupled (220462036143) (32620338278)))) (.split (.leaf 128 .bestConstant (.coupled (220192055800) (32414444604))) (.leaf 128 .bestConstant (.coupled (221574353926) (32334624036)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (220522557840) (32427667429))) (.leaf 64 .bestConstant (.coupled (222999520844) (32597938711)))) (.leaf 128 .bestConstant (.coupled (222400929509) (32384601630)))) (.split (.split (.leaf 64 .bestConstant (.coupled (223527708564) (32311140099))) (.leaf 64 .bestConstant (.coupled (225794584077) (32415109670)))) (.leaf 128 .bestConstant (.coupled (225125734048) (32181922577)))))
theorem certifiedThreeSubtree1819_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1819 ⟨68719476736, 103079215104, 343597383680, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1819_supported : certifiedThreeSubtree1819.supported := by
  norm_num [certifiedThreeSubtree1819, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1820 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (221784835855) (32528456595))) (.leaf 128 .bestConstant (.coupled (223006190973) (32407606816)))) (.split (.leaf 128 .bestConstant (.coupled (222850671659) (32224750695))) (.leaf 128 .bestConstant (.coupled (224031093736) (32088252432))))) (.split (.split (.leaf 128 .bestConstant (.coupled (224135579147) (32261065475))) (.leaf 128 .bestConstant (.coupled (225181232223) (32091680041)))) (.split (.leaf 128 .bestConstant (.coupled (225124363798) (31928102677))) (.leaf 128 .bestConstant (.coupled (226138097596) (31746892753)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (226090438825) (32071461344))) (.leaf 64 .bestConstant (.coupled (228190693021) (32122619789)))) (.leaf 128 .bestConstant (.coupled (227470157647) (31876349102)))) (.split (.split (.leaf 64 .bestConstant (.coupled (228290797877) (31735177174))) (.leaf 64 .bestConstant (.coupled (230257248246) (31743649215)))) (.leaf 128 .bestConstant (.coupled (229499169964) (31489347804)))))
theorem certifiedThreeSubtree1820_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1820 ⟨103079215104, 137438953472, 343597383680, 412316860416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1820_supported : certifiedThreeSubtree1820.supported := by
  norm_num [certifiedThreeSubtree1820, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1821 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 64 .bestConstant (.separate (281930595357) (32051399830))) (.leaf 64 .bestConstant (.separate (283514571730) (31918679513)))) (.split (.leaf 64 .bestConstant (.coupled (216576007272) (32224395486))) (.leaf 64 .bestConstant (.coupled (217859889187) (32055528953))))) (.split (.leaf 64 .bestConstant (.separate (286997832192) (32099993934))) (.leaf 64 .bestConstant (.coupled (220627024539) (32173568319))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (218966319327) (32379233475))) (.leaf 64 .bestConstant (.coupled (220178469546) (32167688111)))) (.split (.leaf 64 .bestConstant (.coupled (222585180265) (32400555404))) (.leaf 64 .bestConstant (.coupled (223669164285) (32138155876))))) (.split (.leaf 64 .bestConstant (.coupled (222784931056) (32201787595))) (.leaf 64 .bestConstant (.coupled (226068052053) (32087122640)))))) (.split (.split (.split (.leaf 32 .bestConstant (.separate (295564335360) (32124270366))) (.leaf 32 .bestConstant (.coupled (227124293816) (32488988984)))) (.leaf 128 .bestConstant (.separate (296271306515) (31862063655)))) (.split (.split (.leaf 64 .bestConstant (.coupled (224710830905) (31663512568))) (.leaf 64 .bestConstant (.coupled (227817747697) (31477798750)))) (.leaf 128 .bestConstant (.coupled (229916000936) (31523732385)))))
theorem certifiedThreeSubtree1821_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1821 ⟨0, 68719476736, 412316860416, 549755813888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1821_supported : certifiedThreeSubtree1821.supported := by
  norm_num [certifiedThreeSubtree1821, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1822 : ProposedSubdivision := .split (.split (.split (.split (.split (.leaf 128 .bestConstant (.coupled (223447938797) (32099177494))) (.leaf 64 .bestConstant (.coupled (226645515472) (31968314959)))) (.split (.leaf 128 .bestConstant (.coupled (226089046482) (31863888799))) (.leaf 64 .bestConstant (.coupled (229206129546) (31689257200))))) (.split (.leaf 128 .bestConstant (.coupled (226691108314) (31697959410))) (.leaf 128 .bestConstant (.coupled (229138956951) (31381111587))))) (.split (.split (.split (.leaf 128 .bestConstant (.coupled (228368645022) (31533668261))) (.leaf 64 .bestConstant (.coupled (231424558883) (31324187305)))) (.split (.leaf 128 .bestConstant (.coupled (230347188940) (31128124355))) (.leaf 64 .bestConstant (.coupled (233356713832) (30890758312))))) (.split (.leaf 128 .bestConstant (.coupled (231271957338) (30987763800))) (.leaf 128 .bestConstant (.coupled (233139791757) (30533321713)))))) (.split (.split (.split (.leaf 64 .bestConstant (.coupled (230504409015) (31188753378))) (.leaf 64 .bestConstant (.coupled (232845285401) (30818280252)))) (.split (.leaf 32 .bestConstant (.coupled (236290708996) (30772693661))) (.leaf 32 .bestConstant (.coupled (240309380247) (30726691658))))) (.split (.split (.leaf 64 .bestConstant (.coupled (234897070659) (30383060639))) (.leaf 64 .bestConstant (.coupled (236703625654) (29896007378)))) (.split (.leaf 32 .bestConstant (.coupled (240533085941) (29866562334))) (.leaf 64 .bestConstant (.coupled (237922556514) (29143381050))))))
theorem certifiedThreeSubtree1822_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1822 ⟨68719476736, 137438953472, 412316860416, 549755813888⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1822_supported : certifiedThreeSubtree1822.supported := by
  norm_num [certifiedThreeSubtree1822, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1823 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (218808106514) (32885357176))) (.leaf 256 .bestConstant (.coupled (219358499337) (32820930035)))) (.split (.leaf 256 .bestConstant (.coupled (219376494409) (32730888170))) (.leaf 128 .bestConstant (.coupled (221553099453) (32856984721))))) (.split (.split (.leaf 256 .bestConstant (.coupled (219886438401) (32749903702))) (.leaf 256 .bestConstant (.coupled (220392946785) (32672655050)))) (.split (.leaf 128 .bestConstant (.coupled (221558899187) (32668331354))) (.leaf 128 .bestConstant (.coupled (222572968383) (32697095685)))))
theorem certifiedThreeSubtree1823_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1823 ⟨137438953472, 154618822656, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1823_supported : certifiedThreeSubtree1823.supported := by
  norm_num [certifiedThreeSubtree1823, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1824 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.coupled (221058177555) (32657154751))) (.leaf 128 .bestConstant (.coupled (222097963407) (32693795844)))) (.leaf 256 .bestConstant (.coupled (221794397328) (32577261275)))) (.split (.leaf 256 .bestConstant (.coupled (222263529943) (32578053889))) (.leaf 256 .bestConstant (.coupled (222782231764) (32407050436))))
theorem certifiedThreeSubtree1824_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1824 ⟨137438953472, 154618822656, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1824_supported : certifiedThreeSubtree1824.supported := by
  norm_num [certifiedThreeSubtree1824, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1825 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (220878979304) (32589535945))) (.leaf 256 .bestConstant (.coupled (221345427933) (32500875302)))) (.split (.leaf 128 .bestConstant (.coupled (222531948739) (32497724830))) (.leaf 128 .bestConstant (.coupled (223513446259) (32514822792))))) (.split (.split (.leaf 128 .bestConstant (.coupled (222918353804) (32482754938))) (.leaf 128 .earlyPair (.coupled (223878353827) (32493148800)))) (.leaf 256 .bestConstant (.coupled (223552698861) (32369349974))))
theorem certifiedThreeSubtree1825_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1825 ⟨154618822656, 171798691840, 274877906944, 292057776128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1825_supported : certifiedThreeSubtree1825.supported := by
  norm_num [certifiedThreeSubtree1825, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1826 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.coupled (223191984755) (32392870194))) (.leaf 256 .bestConstant (.coupled (223694691359) (32216055337)))) (.split (.leaf 256 .bestConstant (.coupled (224049389743) (32188347551))) (.leaf 256 .bestConstant (.coupled (224537902608) (32006494747))))
theorem certifiedThreeSubtree1826_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1826 ⟨154618822656, 171798691840, 292057776128, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1826_supported : certifiedThreeSubtree1826.supported := by
  norm_num [certifiedThreeSubtree1826, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1827 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (222320876848) (32411284041))) (.leaf 128 .bestConstant (.coupled (223954977443) (32320907371)))) (.split (.leaf 256 .bestConstant (.coupled (223291509865) (32234724275))) (.leaf 128 .bestConstant (.coupled (224908641155) (32135184640))))) (.split (.leaf 256 .bestConstant (.coupled (224070247754) (32178557066))) (.leaf 256 .bestConstant (.coupled (224997080187) (31983530959))))
theorem certifiedThreeSubtree1827_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1827 ⟨137438953472, 154618822656, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1827_supported : certifiedThreeSubtree1827.supported := by
  norm_num [certifiedThreeSubtree1827, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1828 : ProposedSubdivision := .split (.split (.split (.leaf 128 .bestConstant (.coupled (225306711960) (32110490986))) (.leaf 128 .bestConstant (.coupled (225790947051) (31930492097)))) (.leaf 256 .bestConstant (.coupled (225728420919) (31915262728)))) (.split (.leaf 256 .bestConstant (.coupled (225855853534) (31770733216))) (.leaf 256 .bestConstant (.coupled (226651836057) (31542026866))))
theorem certifiedThreeSubtree1828_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1828 ⟨154618822656, 171798691840, 309237645312, 343597383680⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1828_supported : certifiedThreeSubtree1828.supported := by
  norm_num [certifiedThreeSubtree1828, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1829 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.coupled (223760130344) (32277419652))) (.leaf 128 .earlyPair (.coupled (224692866091) (32277868914)))) (.leaf 256 .earlyPair (.coupled (224357873101) (32152130793)))) (.split (.leaf 256 .earlyPair (.coupled (224622194471) (32107888384))) (.leaf 256 .earlyPair (.coupled (225101059039) (31918788127))))) (.split (.split (.leaf 256 .earlyPair (.coupled (224841344776) (31966530320))) (.leaf 128 .earlyPair (.coupled (226436128580) (31848216094)))) (.split (.leaf 256 .earlyPair (.coupled (225572787072) (31729223136))) (.leaf 128 .earlyPair (.coupled (227156382300) (31604567000)))))
theorem certifiedThreeSubtree1829_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1829 ⟨171798691840, 188978561024, 274877906944, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1829_supported : certifiedThreeSubtree1829.supported := by
  norm_num [certifiedThreeSubtree1829, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1830 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (225318870350) (31863692779))) (.leaf 256 .earlyPair (.coupled (225786788316) (31670991842)))) (.split (.leaf 256 .earlyPair (.coupled (225960884362) (31606002666))) (.leaf 128 .earlyPair (.coupled (227540558910) (31472831366))))) (.split (.leaf 256 .earlyPair (.coupled (226948751736) (31559378568))) (.leaf 256 .earlyPair (.coupled (227566294671) (31291093266))))
theorem certifiedThreeSubtree1830_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1830 ⟨188978561024, 206158430208, 274877906944, 309237645312⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1830_supported : certifiedThreeSubtree1830.supported := by
  norm_num [certifiedThreeSubtree1830, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
