import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree386 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215210219646) (33843803703))
theorem certifiedThreeSubtree386_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree386 ⟨219043332096, 220117073920, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree386_supported : certifiedThreeSubtree386.supported := by
  norm_num [certifiedThreeSubtree386, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree387 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215230406079) (33841025773))
theorem certifiedThreeSubtree387_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree387 ⟨220117073920, 221190815744, 128849018880, 129922760704⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree387_supported : certifiedThreeSubtree387.supported := by
  norm_num [certifiedThreeSubtree387, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree388 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215444927932) (33828081389))
theorem certifiedThreeSubtree388_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree388 ⟨220117073920, 221190815744, 129922760704, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree388_supported : certifiedThreeSubtree388.supported := by
  norm_num [certifiedThreeSubtree388, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree389 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215424871321) (33830962852))) (.leaf 1024 .earlyPair (.coupled (215495602511) (33807999208)))
theorem certifiedThreeSubtree389_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree389 ⟨219043332096, 220117073920, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree389_supported : certifiedThreeSubtree389.supported := by
  norm_num [certifiedThreeSubtree389, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree390 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215473025140) (33811597584))
theorem certifiedThreeSubtree390_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree390 ⟨220117073920, 221190815744, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree390_supported : certifiedThreeSubtree390.supported := by
  norm_num [certifiedThreeSubtree390, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree391 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215421796132) (33831618412))
theorem certifiedThreeSubtree391_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree391 ⟨221190815744, 222264557568, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree391_supported : certifiedThreeSubtree391.supported := by
  norm_num [certifiedThreeSubtree391, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree392 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215510585826) (33805156105))
theorem certifiedThreeSubtree392_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree392 ⟨222264557568, 223338299392, 128849018880, 130996502528⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree392_supported : certifiedThreeSubtree392.supported := by
  norm_num [certifiedThreeSubtree392, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree393 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215562357618) (33785263990))
theorem certifiedThreeSubtree393_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree393 ⟨221190815744, 222264557568, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree393_supported : certifiedThreeSubtree393.supported := by
  norm_num [certifiedThreeSubtree393, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree394 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215794315142) (33768533720))
theorem certifiedThreeSubtree394_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree394 ⟨222264557568, 223338299392, 130996502528, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree394_supported : certifiedThreeSubtree394.supported := by
  norm_num [certifiedThreeSubtree394, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree395 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215523725620) (33791557064))
theorem certifiedThreeSubtree395_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree395 ⟨219043332096, 220117073920, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree395_supported : certifiedThreeSubtree395.supported := by
  norm_num [certifiedThreeSubtree395, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree396 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215613602557) (33765352425))
theorem certifiedThreeSubtree396_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree396 ⟨220117073920, 221190815744, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree396_supported : certifiedThreeSubtree396.supported := by
  norm_num [certifiedThreeSubtree396, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree397 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215664318556) (33745421242))
theorem certifiedThreeSubtree397_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree397 ⟨219043332096, 220117073920, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree397_supported : certifiedThreeSubtree397.supported := by
  norm_num [certifiedThreeSubtree397, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree398 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215897278479) (33728958317))
theorem certifiedThreeSubtree398_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree398 ⟨220117073920, 221190815744, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree398_supported : certifiedThreeSubtree398.supported := by
  norm_num [certifiedThreeSubtree398, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree399 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215846060415) (33748755691))) (.leaf 1024 .earlyPair (.coupled (215933764729) (33721872849)))
theorem certifiedThreeSubtree399_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree399 ⟨221190815744, 223338299392, 133143986176, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree399_supported : certifiedThreeSubtree399.supported := by
  norm_num [certifiedThreeSubtree399, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree400 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215985522635) (33702202434))) (.leaf 1024 .earlyPair (.coupled (216072698641) (33675136565)))
theorem certifiedThreeSubtree400_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree400 ⟨221190815744, 223338299392, 135291469824, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree400_supported : certifiedThreeSubtree400.supported := by
  norm_num [certifiedThreeSubtree400, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree401 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285742655477) (70817971654))
theorem certifiedThreeSubtree401_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree401 ⟨223338299392, 225485783040, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree401_supported : certifiedThreeSubtree401.supported := by
  norm_num [certifiedThreeSubtree401, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree402 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286068194773) (70861369024))) (.leaf 1024 .earlyPair (.separate (285847830788) (70805826882)))
theorem certifiedThreeSubtree402_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree402 ⟨225485783040, 227633266688, 103079215104, 107374182400⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree402_supported : certifiedThreeSubtree402.supported := by
  norm_num [certifiedThreeSubtree402, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree403 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285828157104) (70828507003))) (.leaf 1024 .earlyPair (.separate (286002031108) (70876701378)))
theorem certifiedThreeSubtree403_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree403 ⟨223338299392, 225485783040, 107374182400, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree403_supported : certifiedThreeSubtree403.supported := by
  norm_num [certifiedThreeSubtree403, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
