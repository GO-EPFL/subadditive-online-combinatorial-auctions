import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1854 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.separate (291091379499) (70758080646))) (.leaf 128 .earlyPair (.coupled (222617776285) (33325771552)))) (.split (.leaf 128 .earlyPair (.coupled (222155258191) (33145829937))) (.leaf 128 .earlyPair (.coupled (223264603558) (33092335990))))) (.split (.leaf 256 .earlyPair (.coupled (223059462290) (33063089980))) (.leaf 256 .earlyPair (.coupled (223727961424) (32828747637))))
theorem certifiedThreeSubtree1854_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1854 ⟨326417514496, 343597383680, 17179869184, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1854_supported : certifiedThreeSubtree1854.supported := by
  norm_num [certifiedThreeSubtree1854, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1855 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.separate (289971786234) (70726451598))) (.leaf 256 .earlyPair (.separate (290603742581) (70757738336)))) (.split (.leaf 256 .earlyPair (.coupled (219785405232) (33309115359))) (.leaf 256 .earlyPair (.coupled (220341061248) (33141302274))))) (.split (.split (.leaf 256 .earlyPair (.separate (291268539158) (70782786160))) (.leaf 128 .earlyPair (.coupled (222628640706) (33212397959)))) (.split (.leaf 128 .earlyPair (.coupled (222160026580) (33033180145))) (.leaf 128 .earlyPair (.coupled (223244406011) (32981394572)))))
theorem certifiedThreeSubtree1855_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1855 ⟨309237645312, 326417514496, 34359738368, 51539607552⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1855_supported : certifiedThreeSubtree1855.supported := by
  norm_num [certifiedThreeSubtree1855, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1856 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (220366193352) (33083213472))) (.leaf 128 .earlyPair (.coupled (222641048103) (33098204251)))) (.split (.leaf 128 .earlyPair (.coupled (222165177107) (32919714090))) (.leaf 128 .earlyPair (.coupled (223224147040) (32869639157))))) (.split (.leaf 256 .earlyPair (.coupled (222953380700) (32843180607))) (.leaf 256 .earlyPair (.coupled (223561326090) (32613533753))))
theorem certifiedThreeSubtree1856_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1856 ⟨309237645312, 326417514496, 51539607552, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1856_supported : certifiedThreeSubtree1856.supported := by
  norm_num [certifiedThreeSubtree1856, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1857 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (223007067660) (32953541335))) (.leaf 256 .earlyPair (.coupled (223643201923) (32721543780)))) (.leaf 512 .earlyPair (.coupled (224700858255) (32648869491)))) (.split (.leaf 512 .earlyPair (.coupled (224560238963) (32543200555))) (.split (.leaf 128 .earlyPair (.coupled (226941569342) (32186947535))) (.leaf 128 .earlyPair (.coupled (227578844234) (31955006240)))))
theorem certifiedThreeSubtree1857_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1857 ⟨326417514496, 343597383680, 34359738368, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1857_supported : certifiedThreeSubtree1857.supported := by
  norm_num [certifiedThreeSubtree1857, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1858 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.separate (287719214788) (70735438260))) (.leaf 512 .earlyPair (.coupled (217210144244) (33710450121)))) (.leaf 1024 .earlyPair (.coupled (217368595346) (33706051148)))
theorem certifiedThreeSubtree1858_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1858 ⟨274877906944, 283467841536, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1858_supported : certifiedThreeSubtree1858.supported := by
  norm_num [certifiedThreeSubtree1858, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1859 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (217505669754) (33639568393))) (.leaf 512 .earlyPair (.coupled (218137419295) (33506184187)))
theorem certifiedThreeSubtree1859_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1859 ⟨274877906944, 283467841536, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1859_supported : certifiedThreeSubtree1859.supported := by
  norm_num [certifiedThreeSubtree1859, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1860 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218023871910) (33571029677))) (.leaf 512 .earlyPair (.coupled (218420450874) (33415926797)))) (.split (.leaf 512 .earlyPair (.coupled (218512524117) (33352663121))) (.leaf 256 .earlyPair (.coupled (219529659529) (33229063845))))
theorem certifiedThreeSubtree1860_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1860 ⟨283467841536, 292057776128, 68719476736, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1860_supported : certifiedThreeSubtree1860.supported := by
  norm_num [certifiedThreeSubtree1860, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1861 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218318472151) (33441120959))) (.leaf 512 .earlyPair (.coupled (218681187850) (33289184952)))) (.split (.leaf 512 .earlyPair (.coupled (218867372651) (33225491585))) (.leaf 256 .earlyPair (.coupled (219830439611) (33105046345))))
theorem certifiedThreeSubtree1861_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1861 ⟨274877906944, 283467841536, 85899345920, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1861_supported : certifiedThreeSubtree1861.supported := by
  norm_num [certifiedThreeSubtree1861, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1862 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (219673031438) (33167160166))) (.leaf 256 .earlyPair (.coupled (220105976274) (33009228652)))) (.split (.leaf 256 .earlyPair (.coupled (220238694205) (32948628452))) (.leaf 256 .earlyPair (.coupled (220678544525) (32789673264))))
theorem certifiedThreeSubtree1862_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1862 ⟨283467841536, 292057776128, 85899345920, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1862_supported : certifiedThreeSubtree1862.supported := by
  norm_num [certifiedThreeSubtree1862, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1863 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (219452135382) (33290757782))) (.leaf 256 .earlyPair (.coupled (219920452671) (33129806473)))) (.split (.leaf 256 .earlyPair (.coupled (219987507056) (33069621286))) (.leaf 256 .earlyPair (.coupled (220476379817) (32907706534))))) (.split (.split (.leaf 256 .earlyPair (.coupled (220420176941) (32966414935))) (.leaf 128 .earlyPair (.coupled (222660855243) (32983200072)))) (.split (.leaf 256 .earlyPair (.coupled (220994144086) (32743449150))) (.leaf 128 .earlyPair (.coupled (223260213111) (32757079602)))))
theorem certifiedThreeSubtree1863_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1863 ⟨292057776128, 309237645312, 68719476736, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1863_supported : certifiedThreeSubtree1863.supported := by
  norm_num [certifiedThreeSubtree1863, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1864 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (220570713384) (32848792577))) (.leaf 128 .earlyPair (.coupled (222791963157) (32867392053)))) (.split (.leaf 256 .earlyPair (.coupled (221149526030) (32628313499))) (.leaf 128 .earlyPair (.coupled (223372225264) (32643722821))))) (.split (.leaf 256 .earlyPair (.coupled (222983670634) (32620070713))) (.leaf 256 .earlyPair (.coupled (223574030167) (32395143555))))
theorem certifiedThreeSubtree1864_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1864 ⟨292057776128, 309237645312, 85899345920, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1864_supported : certifiedThreeSubtree1864.supported := by
  norm_num [certifiedThreeSubtree1864, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1865 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (220002280040) (33042721732))) (.leaf 256 .earlyPair (.coupled (220385405908) (32887820373)))) (.split (.leaf 256 .earlyPair (.coupled (220546509130) (32826803840))) (.leaf 256 .earlyPair (.coupled (220937026031) (32670818055))))) (.split (.leaf 512 .earlyPair (.coupled (221521792482) (32804370324))) (.split (.leaf 256 .earlyPair (.coupled (221359035486) (32512364129))) (.leaf 128 .earlyPair (.coupled (223536623255) (32529572763)))))
theorem certifiedThreeSubtree1865_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1865 ⟨274877906944, 292057776128, 103079215104, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1865_supported : certifiedThreeSubtree1865.supported := by
  norm_num [certifiedThreeSubtree1865, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1866 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (221776289692) (32685120559))) (.split (.leaf 256 .earlyPair (.coupled (221625228261) (32395600280))) (.leaf 128 .earlyPair (.coupled (223754755736) (32414630288))))) (.split (.leaf 256 .earlyPair (.coupled (223235772952) (32393827232))) (.leaf 256 .earlyPair (.coupled (223787460678) (32173645810))))
theorem certifiedThreeSubtree1866_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1866 ⟨274877906944, 292057776128, 120259084288, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1866_supported : certifiedThreeSubtree1866.supported := by
  norm_num [certifiedThreeSubtree1866, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1867 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (223083413111) (32507338311))) (.leaf 256 .earlyPair (.coupled (223654334460) (32284780600)))) (.leaf 512 .earlyPair (.coupled (224404586931) (32221506032)))) (.split (.leaf 512 .earlyPair (.coupled (224450120131) (32112743869))) (.leaf 256 .earlyPair (.coupled (226150424792) (31799022220))))
theorem certifiedThreeSubtree1867_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1867 ⟨292057776128, 309237645312, 103079215104, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1867_supported : certifiedThreeSubtree1867.supported := by
  norm_num [certifiedThreeSubtree1867, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1868 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (222933910853) (32732020457))) (.leaf 256 .earlyPair (.coupled (223543698112) (32504730336)))) (.leaf 512 .earlyPair (.coupled (224462390296) (32436742579)))) (.split (.leaf 512 .earlyPair (.coupled (224409562005) (32329507865))) (.leaf 256 .earlyPair (.coupled (226291601903) (32005237320))))
theorem certifiedThreeSubtree1868_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1868 ⟨309237645312, 326417514496, 68719476736, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1868_supported : certifiedThreeSubtree1868.supported := by
  norm_num [certifiedThreeSubtree1868, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1869 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (226431098356) (32107209809))) (.leaf 256 .earlyPair (.coupled (227865387354) (31742801254)))) (.split (.leaf 256 .earlyPair (.coupled (227647429113) (31645909941))) (.leaf 256 .earlyPair (.coupled (229082894493) (31281013572))))
theorem certifiedThreeSubtree1869_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1869 ⟨326417514496, 343597383680, 68719476736, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1869_supported : certifiedThreeSubtree1869.supported := by
  norm_num [certifiedThreeSubtree1869, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1870 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (226197158590) (31902504830))) (.leaf 256 .earlyPair (.coupled (227472271810) (31548256014)))) (.split (.leaf 256 .earlyPair (.coupled (227342427920) (31449852132))) (.leaf 128 .earlyPair (.coupled (229854012382) (31146978436))))) (.split (.split (.leaf 256 .earlyPair (.coupled (228830084614) (31188272479))) (.leaf 128 .earlyPair (.coupled (231513656289) (30873794036)))) (.split (.leaf 128 .earlyPair (.coupled (231217500312) (30785002256))) (.leaf 128 .earlyPair (.coupled (232655370969) (30418373617)))))
theorem certifiedThreeSubtree1870_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1870 ⟨309237645312, 343597383680, 103079215104, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1870_supported : certifiedThreeSubtree1870.supported := by
  norm_num [certifiedThreeSubtree1870, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1871 : ProposedSubdivision := .split (.split (.split (.split (.leaf 128 .earlyPair (.separate (237233045395) (71266566874))) (.leaf 128 .earlyPair (.separate (237772632935) (71273912013)))) (.leaf 256 .earlyPair (.coupled (205244447839) (32935129856)))) (.split (.leaf 256 .earlyPair (.separate (238015385262) (71194711505))) (.leaf 256 .earlyPair (.coupled (205833911439) (32565303946))))) (.split (.split (.leaf 256 .earlyPair (.coupled (205863895662) (32699282169))) (.leaf 256 .earlyPair (.coupled (206484434686) (32464289423)))) (.split (.leaf 256 .earlyPair (.coupled (206456335125) (32328988510))) (.leaf 256 .earlyPair (.coupled (207080246950) (32093609603)))))
theorem certifiedThreeSubtree1871_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1871 ⟨343597383680, 360777252864, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1871_supported : certifiedThreeSubtree1871.supported := by
  norm_num [certifiedThreeSubtree1871, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1872 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.separate (238231525721) (71208222647))) (.leaf 256 .earlyPair (.coupled (206429155798) (32189432626)))) (.split (.leaf 256 .earlyPair (.separate (238449294558) (71215723108))) (.leaf 256 .earlyPair (.separate (239076207448) (71161475555))))) (.split (.split (.leaf 256 .earlyPair (.coupled (207055488138) (31952897531))) (.leaf 256 .earlyPair (.coupled (207683680463) (31717371074)))) (.leaf 512 .earlyPair (.coupled (208376855550) (31617726144))))
theorem certifiedThreeSubtree1872_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1872 ⟨360777252864, 377957122048, 0, 34359738368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1872_supported : certifiedThreeSubtree1872.supported := by
  norm_num [certifiedThreeSubtree1872, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1873 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (207106199092) (32230171888))) (.leaf 256 .earlyPair (.coupled (207729318182) (31996948720)))) (.split (.leaf 256 .earlyPair (.coupled (207705771108) (31859184027))) (.leaf 128 .earlyPair (.coupled (208885940243) (31679646512))))) (.split (.split (.leaf 256 .earlyPair (.coupled (208353916480) (31764638003))) (.leaf 128 .earlyPair (.coupled (209536239431) (31587114499)))) (.leaf 256 .earlyPair (.coupled (209949936414) (31464173755))))
theorem certifiedThreeSubtree1873_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1873 ⟨343597383680, 360777252864, 34359738368, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1873_supported : certifiedThreeSubtree1873.supported := by
  norm_num [certifiedThreeSubtree1873, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
