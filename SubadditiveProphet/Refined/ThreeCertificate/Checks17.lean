import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree336 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286074019158) (70928068383))
theorem certifiedThreeSubtree336_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree336 ⟨222264557568, 223338299392, 120259084288, 121332826112⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree336_supported : certifiedThreeSubtree336.supported := by
  norm_num [certifiedThreeSubtree336, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree337 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286173364938) (70961785779))) (.leaf 1024 .earlyPair (.coupled (215020378190) (33942481669)))
theorem certifiedThreeSubtree337_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree337 ⟨222264557568, 223338299392, 121332826112, 122406567936⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree337_supported : certifiedThreeSubtree337.supported := by
  norm_num [certifiedThreeSubtree337, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree338 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286162244762) (70973494218))) (.leaf 1024 .earlyPair (.coupled (215000864559) (33945218610)))
theorem certifiedThreeSubtree338_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree338 ⟨221190815744, 222264557568, 122406567936, 123480309760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree338_supported : certifiedThreeSubtree338.supported := by
  norm_num [certifiedThreeSubtree338, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree339 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214966148167) (33930180016))
theorem certifiedThreeSubtree339_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree339 ⟨221190815744, 222264557568, 123480309760, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree339_supported : certifiedThreeSubtree339.supported := by
  norm_num [certifiedThreeSubtree339, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree340 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214985552428) (33927405765))
theorem certifiedThreeSubtree340_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree340 ⟨222264557568, 223338299392, 122406567936, 123480309760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree340_supported : certifiedThreeSubtree340.supported := by
  norm_num [certifiedThreeSubtree340, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree341 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215056549527) (33904339915))
theorem certifiedThreeSubtree341_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree341 ⟨222264557568, 223338299392, 123480309760, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree341_supported : certifiedThreeSubtree341.supported := by
  norm_num [certifiedThreeSubtree341, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree342 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214840573569) (33947085763))) (.leaf 1024 .earlyPair (.coupled (214959776506) (33950229461)))
theorem certifiedThreeSubtree342_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree342 ⟨219043332096, 220117073920, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree342_supported : certifiedThreeSubtree342.supported := by
  norm_num [certifiedThreeSubtree342, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree343 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214925282924) (33935267067))
theorem certifiedThreeSubtree343_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree343 ⟨219043332096, 220117073920, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree343_supported : certifiedThreeSubtree343.supported := by
  norm_num [certifiedThreeSubtree343, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree344 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214946059537) (33932800797))
theorem certifiedThreeSubtree344_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree344 ⟨220117073920, 221190815744, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree344_supported : certifiedThreeSubtree344.supported := by
  norm_num [certifiedThreeSubtree344, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree345 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215017350779) (33909890079))
theorem certifiedThreeSubtree345_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree345 ⟨220117073920, 221190815744, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree345_supported : certifiedThreeSubtree345.supported := by
  norm_num [certifiedThreeSubtree345, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree346 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214996723332) (33912434937))
theorem certifiedThreeSubtree346_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree346 ⟨219043332096, 220117073920, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree346_supported : certifiedThreeSubtree346.supported := by
  norm_num [certifiedThreeSubtree346, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree347 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215068025856) (33889580153))
theorem certifiedThreeSubtree347_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree347 ⟨219043332096, 220117073920, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree347_supported : certifiedThreeSubtree347.supported := by
  norm_num [certifiedThreeSubtree347, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree348 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215088505261) (33886957172))
theorem certifiedThreeSubtree348_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree348 ⟨220117073920, 221190815744, 126701535232, 127775277056⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree348_supported : certifiedThreeSubtree348.supported := by
  norm_num [certifiedThreeSubtree348, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree349 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215159523500) (33864002324))
theorem certifiedThreeSubtree349_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree349 ⟨220117073920, 221190815744, 127775277056, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree349_supported : certifiedThreeSubtree349.supported := by
  norm_num [certifiedThreeSubtree349, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree350 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215037291676) (33907191401))
theorem certifiedThreeSubtree350_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree350 ⟨221190815744, 222264557568, 124554051584, 125627793408⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree350_supported : certifiedThreeSubtree350.supported := by
  norm_num [certifiedThreeSubtree350, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree351 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215108299404) (33884181061))
theorem certifiedThreeSubtree351_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree351 ⟨221190815744, 222264557568, 125627793408, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree351_supported : certifiedThreeSubtree351.supported := by
  norm_num [certifiedThreeSubtree351, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
