import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree948 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285178056680) (71154499950))
theorem certifiedThreeSubtree948_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree948 ⟨186831077376, 187367948288, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree948_supported : certifiedThreeSubtree948.supported := by
  norm_num [certifiedThreeSubtree948, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree949 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285051412973) (71113232490))
theorem certifiedThreeSubtree949_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree949 ⟨187367948288, 187904819200, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree949_supported : certifiedThreeSubtree949.supported := by
  norm_num [certifiedThreeSubtree949, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree950 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285222764625) (71151191641))
theorem certifiedThreeSubtree950_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree950 ⟨187904819200, 188441690112, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree950_supported : certifiedThreeSubtree950.supported := by
  norm_num [certifiedThreeSubtree950, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree951 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285095401554) (71111711892))
theorem certifiedThreeSubtree951_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree951 ⟨188441690112, 188978561024, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree951_supported : certifiedThreeSubtree951.supported := by
  norm_num [certifiedThreeSubtree951, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree952 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285119927077) (71127958573))
theorem certifiedThreeSubtree952_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree952 ⟨187904819200, 188441690112, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree952_supported : certifiedThreeSubtree952.supported := by
  norm_num [certifiedThreeSubtree952, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree953 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285187971534) (71139774797))
theorem certifiedThreeSubtree953_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree953 ⟨188441690112, 188978561024, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree953_supported : certifiedThreeSubtree953.supported := by
  norm_num [certifiedThreeSubtree953, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree954 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285075499104) (71129596064))
theorem certifiedThreeSubtree954_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree954 ⟨186831077376, 187367948288, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree954_supported : certifiedThreeSubtree954.supported := by
  norm_num [certifiedThreeSubtree954, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree955 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285144236171) (71141140611))
theorem certifiedThreeSubtree955_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree955 ⟨187367948288, 187904819200, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree955_supported : certifiedThreeSubtree955.supported := by
  norm_num [certifiedThreeSubtree955, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree956 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213796446347) (33906757818))
theorem certifiedThreeSubtree956_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree956 ⟨186831077376, 187367948288, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree956_supported : certifiedThreeSubtree956.supported := by
  norm_num [certifiedThreeSubtree956, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree957 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213856760491) (33898194405))
theorem certifiedThreeSubtree957_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree957 ⟨187367948288, 187904819200, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree957_supported : certifiedThreeSubtree957.supported := by
  norm_num [certifiedThreeSubtree957, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree958 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213840108122) (33909638154))
theorem certifiedThreeSubtree958_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree958 ⟨187904819200, 188441690112, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree958_supported : certifiedThreeSubtree958.supported := by
  norm_num [certifiedThreeSubtree958, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree959 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213899910920) (33900925459))
theorem certifiedThreeSubtree959_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree959 ⟨188441690112, 188978561024, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree959_supported : certifiedThreeSubtree959.supported := by
  norm_num [certifiedThreeSubtree959, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree960 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214060262668) (33900570561))) (.leaf 1024 .earlyPair (.coupled (214189396272) (33907301634)))
theorem certifiedThreeSubtree960_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree960 ⟨187904819200, 188978561024, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree960_supported : certifiedThreeSubtree960.supported := by
  norm_num [certifiedThreeSubtree960, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree961 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284983223908) (71135203964))
theorem certifiedThreeSubtree961_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree961 ⟨184683593728, 185220464640, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree961_supported : certifiedThreeSubtree961.supported := by
  norm_num [certifiedThreeSubtree961, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree962 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285053360348) (71147014819))
theorem certifiedThreeSubtree962_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree962 ⟨185220464640, 185757335552, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree962_supported : certifiedThreeSubtree962.supported := by
  norm_num [certifiedThreeSubtree962, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree963 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285076568720) (71163421758))
theorem certifiedThreeSubtree963_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree963 ⟨184683593728, 185220464640, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree963_supported : certifiedThreeSubtree963.supported := by
  norm_num [certifiedThreeSubtree963, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree964 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213980723752) (33918839428))
theorem certifiedThreeSubtree964_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree964 ⟨185220464640, 185757335552, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree964_supported : certifiedThreeSubtree964.supported := by
  norm_num [certifiedThreeSubtree964, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
