import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree193 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285710484566) (70907229302))
theorem certifiedThreeSubtree193_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree193 ⟨214748364800, 216895848448, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree193_supported : certifiedThreeSubtree193.supported := by
  norm_num [certifiedThreeSubtree193, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree194 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285907761889) (70973016700))) (.leaf 1024 .earlyPair (.separate (285621201678) (70881894372)))
theorem certifiedThreeSubtree194_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree194 ⟨214748364800, 216895848448, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree194_supported : certifiedThreeSubtree194.supported := by
  norm_num [certifiedThreeSubtree194, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree195 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285943830970) (70950980463))) (.leaf 1024 .earlyPair (.separate (285654750440) (70866186237)))
theorem certifiedThreeSubtree195_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree195 ⟨216895848448, 219043332096, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree195_supported : certifiedThreeSubtree195.supported := by
  norm_num [certifiedThreeSubtree195, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree196 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285726479288) (70898599825))) (.leaf 1024 .earlyPair (.separate (285830167085) (70917037493)))
theorem certifiedThreeSubtree196_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree196 ⟨216895848448, 219043332096, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree196_supported : certifiedThreeSubtree196.supported := by
  norm_num [certifiedThreeSubtree196, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree197 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285777188749) (70868663012))
theorem certifiedThreeSubtree197_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree197 ⟨219043332096, 221190815744, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree197_supported : certifiedThreeSubtree197.supported := by
  norm_num [certifiedThreeSubtree197, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree198 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285975916702) (70940435696))) (.leaf 1024 .earlyPair (.separate (285684341622) (70846118376)))
theorem certifiedThreeSubtree198_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree198 ⟨219043332096, 221190815744, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree198_supported : certifiedThreeSubtree198.supported := by
  norm_num [certifiedThreeSubtree198, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree199 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286004056667) (70916909159))) (.leaf 512 .earlyPair (.separate (286239203111) (70929457567)))
theorem certifiedThreeSubtree199_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree199 ⟨221190815744, 223338299392, 111669149696, 113816633344⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree199_supported : certifiedThreeSubtree199.supported := by
  norm_num [certifiedThreeSubtree199, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree200 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285956420503) (70895344396))
theorem certifiedThreeSubtree200_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree200 ⟨221190815744, 223338299392, 113816633344, 115964116992⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree200_supported : certifiedThreeSubtree200.supported := by
  norm_num [certifiedThreeSubtree200, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree201 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285757649678) (70879373269))) (.leaf 1024 .earlyPair (.separate (285858979735) (70895021582)))
theorem certifiedThreeSubtree201_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree201 ⟨219043332096, 221190815744, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree201_supported : certifiedThreeSubtree201.supported := by
  norm_num [certifiedThreeSubtree201, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree202 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285932281606) (70930144497))
theorem certifiedThreeSubtree202_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree202 ⟨219043332096, 220117073920, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree202_supported : certifiedThreeSubtree202.supported := by
  norm_num [certifiedThreeSubtree202, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree203 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285836226543) (70892925032))
theorem certifiedThreeSubtree203_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree203 ⟨220117073920, 221190815744, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree203_supported : certifiedThreeSubtree203.supported := by
  norm_num [certifiedThreeSubtree203, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree204 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285958756961) (70912406748))) (.leaf 1024 .earlyPair (.separate (286056997198) (70924622133)))
theorem certifiedThreeSubtree204_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree204 ⟨221190815744, 223338299392, 115964116992, 118111600640⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree204_supported : certifiedThreeSubtree204.supported := by
  norm_num [certifiedThreeSubtree204, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree205 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285935258401) (70906270371))
theorem certifiedThreeSubtree205_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree205 ⟨221190815744, 222264557568, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree205_supported : certifiedThreeSubtree205.supported := by
  norm_num [certifiedThreeSubtree205, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree206 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (286032764568) (70922129600))
theorem certifiedThreeSubtree206_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree206 ⟨222264557568, 223338299392, 118111600640, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree206_supported : certifiedThreeSubtree206.supported := by
  norm_num [certifiedThreeSubtree206, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree207 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285434336425) (70953525181))
theorem certifiedThreeSubtree207_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree207 ⟨206158430208, 208305913856, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree207_supported : certifiedThreeSubtree207.supported := by
  norm_num [certifiedThreeSubtree207, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree208 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285471016595) (70937940732))
theorem certifiedThreeSubtree208_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree208 ⟨208305913856, 210453397504, 120259084288, 124554051584⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree208_supported : certifiedThreeSubtree208.supported := by
  norm_num [certifiedThreeSubtree208, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree209 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285528641207) (70968096741))
theorem certifiedThreeSubtree209_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree209 ⟨206158430208, 208305913856, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree209_supported : certifiedThreeSubtree209.supported := by
  norm_num [certifiedThreeSubtree209, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree210 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285722865112) (71034605836))) (.leaf 1024 .earlyPair (.separate (285446656180) (70944062433)))
theorem certifiedThreeSubtree210_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree210 ⟨206158430208, 208305913856, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree210_supported : certifiedThreeSubtree210.supported := by
  norm_num [certifiedThreeSubtree210, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree211 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285775263684) (71020269523))) (.leaf 1024 .earlyPair (.separate (285496425097) (70930937160)))
theorem certifiedThreeSubtree211_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree211 ⟨208305913856, 210453397504, 124554051584, 126701535232⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree211_supported : certifiedThreeSubtree211.supported := by
  norm_num [certifiedThreeSubtree211, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree212 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285561729391) (70966782803))) (.leaf 1024 .earlyPair (.separate (285675124996) (70983136283)))
theorem certifiedThreeSubtree212_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree212 ⟨208305913856, 210453397504, 126701535232, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree212_supported : certifiedThreeSubtree212.supported := by
  norm_num [certifiedThreeSubtree212, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
