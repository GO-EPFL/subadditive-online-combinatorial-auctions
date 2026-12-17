import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree319 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286024445490) (70968851021))
theorem certifiedThreeSubtree319_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree319 ⟨217969590272, 219043332096, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree319_supported : certifiedThreeSubtree319.supported := by
  norm_num [certifiedThreeSubtree319, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree320 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285926690320) (70948559715))
theorem certifiedThreeSubtree320_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree320 ⟨217969590272, 218506461184, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree320_supported : certifiedThreeSubtree320.supported := by
  norm_num [certifiedThreeSubtree320, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree321 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214938194943) (33952501129))
theorem certifiedThreeSubtree321_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree321 ⟨218506461184, 219043332096, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree321_supported : certifiedThreeSubtree321.supported := by
  norm_num [certifiedThreeSubtree321, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree322 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285911720556) (70958780054))
theorem certifiedThreeSubtree322_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree322 ⟨216895848448, 217432719360, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree322_supported : certifiedThreeSubtree322.supported := by
  norm_num [certifiedThreeSubtree322, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree323 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214915916811) (33954615502))
theorem certifiedThreeSubtree323_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree323 ⟨217432719360, 217969590272, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree323_supported : certifiedThreeSubtree323.supported := by
  norm_num [certifiedThreeSubtree323, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree324 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214868078118) (33928655393))) (.leaf 1024 .earlyPair (.coupled (214987759505) (33931958239)))
theorem certifiedThreeSubtree324_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree324 ⟨216895848448, 217969590272, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree324_supported : certifiedThreeSubtree324.supported := by
  norm_num [certifiedThreeSubtree324, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree325 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214890517916) (33926578207))) (.leaf 1024 .earlyPair (.coupled (215009884613) (33929763589)))
theorem certifiedThreeSubtree325_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree325 ⟨217969590272, 219043332096, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree325_supported : certifiedThreeSubtree325.supported := by
  norm_num [certifiedThreeSubtree325, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree326 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214975405674) (33914824829))
theorem certifiedThreeSubtree326_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree326 ⟨217969590272, 219043332096, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree326_supported : certifiedThreeSubtree326.supported := by
  norm_num [certifiedThreeSubtree326, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree327 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285909598562) (70928119046))
theorem certifiedThreeSubtree327_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree327 ⟨219043332096, 220117073920, 120259084288, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree327_supported : certifiedThreeSubtree327.supported := by
  norm_num [certifiedThreeSubtree327, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree328 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (286074946361) (70953356388))
theorem certifiedThreeSubtree328_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree328 ⟨220117073920, 221190815744, 120259084288, 121332826112⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree328_supported : certifiedThreeSubtree328.supported := by
  norm_num [certifiedThreeSubtree328, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree329 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285964875665) (70922838662))
theorem certifiedThreeSubtree329_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree329 ⟨220117073920, 221190815744, 121332826112, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree329_supported : certifiedThreeSubtree329.supported := by
  norm_num [certifiedThreeSubtree329, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree330 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285951815783) (70934644469))
theorem certifiedThreeSubtree330_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree330 ⟨219043332096, 220117073920, 122406567936, 123480309760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree330_supported : certifiedThreeSubtree330.supported := by
  norm_num [certifiedThreeSubtree330, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree331 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286038290845) (70959415900))
theorem certifiedThreeSubtree331_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree331 ⟨219043332096, 220117073920, 123480309760, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree331_supported : certifiedThreeSubtree331.supported := by
  norm_num [certifiedThreeSubtree331, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree332 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286051165266) (70947326551))
theorem certifiedThreeSubtree332_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree332 ⟨220117073920, 221190815744, 122406567936, 123480309760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree332_supported : certifiedThreeSubtree332.supported := by
  norm_num [certifiedThreeSubtree332, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree333 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214861772694) (33944774289))) (.leaf 1024 .earlyPair (.coupled (214980665163) (33947801577)))
theorem certifiedThreeSubtree333_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree333 ⟨220117073920, 221190815744, 123480309760, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree333_supported : certifiedThreeSubtree333.supported := by
  norm_num [certifiedThreeSubtree333, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree334 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285976967088) (70912711128))
theorem certifiedThreeSubtree334_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree334 ⟨221190815744, 222264557568, 120259084288, 121332826112⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree334_supported : certifiedThreeSubtree334.supported := by
  norm_num [certifiedThreeSubtree334, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree335 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286063073249) (70938030331))
theorem certifiedThreeSubtree335_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree335 ⟨221190815744, 222264557568, 121332826112, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree335_supported : certifiedThreeSubtree335.supported := by
  norm_num [certifiedThreeSubtree335, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
