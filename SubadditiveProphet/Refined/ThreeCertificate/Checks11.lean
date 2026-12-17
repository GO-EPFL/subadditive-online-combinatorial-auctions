import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree232 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285701499646) (70989497160))
theorem certifiedThreeSubtree232_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree232 ⟨209379655680, 210453397504, 130996502528, 132070244352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree232_supported : certifiedThreeSubtree232.supported := by
  norm_num [certifiedThreeSubtree232, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree233 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285789941447) (71015254739))
theorem certifiedThreeSubtree233_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree233 ⟨209379655680, 210453397504, 132070244352, 133143986176⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree233_supported : certifiedThreeSubtree233.supported := by
  norm_num [certifiedThreeSubtree233, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree234 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285735723361) (71037058071))
theorem certifiedThreeSubtree234_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree234 ⟨206158430208, 207232172032, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree234_supported : certifiedThreeSubtree234.supported := by
  norm_num [certifiedThreeSubtree234, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree235 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285628802776) (71011818465))
theorem certifiedThreeSubtree235_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree235 ⟨206158430208, 207232172032, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree235_supported : certifiedThreeSubtree235.supported := by
  norm_num [certifiedThreeSubtree235, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree236 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285654061633) (71002759401))
theorem certifiedThreeSubtree236_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree236 ⟨207232172032, 208305913856, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree236_supported : certifiedThreeSubtree236.supported := by
  norm_num [certifiedThreeSubtree236, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree237 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285742921227) (71028518904))
theorem certifiedThreeSubtree237_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree237 ⟨207232172032, 208305913856, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree237_supported : certifiedThreeSubtree237.supported := by
  norm_num [certifiedThreeSubtree237, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree238 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285717874601) (71037749286))
theorem certifiedThreeSubtree238_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree238 ⟨206158430208, 207232172032, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree238_supported : certifiedThreeSubtree238.supported := by
  norm_num [certifiedThreeSubtree238, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree239 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285618377849) (71016889785))
theorem certifiedThreeSubtree239_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree239 ⟨206158430208, 206695301120, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree239_supported : certifiedThreeSubtree239.supported := by
  norm_num [certifiedThreeSubtree239, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree240 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285675519921) (71025026245))
theorem certifiedThreeSubtree240_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree240 ⟨206695301120, 207232172032, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree240_supported : certifiedThreeSubtree240.supported := by
  norm_num [certifiedThreeSubtree240, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree241 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214487038224) (68842199229))
theorem certifiedThreeSubtree241_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree241 ⟨207232172032, 207769042944, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree241_supported : certifiedThreeSubtree241.supported := by
  norm_num [certifiedThreeSubtree241, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree242 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285700114072) (71019211142))
theorem certifiedThreeSubtree242_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree242 ⟨207769042944, 208305913856, 135291469824, 136365211648⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree242_supported : certifiedThreeSubtree242.supported := by
  norm_num [certifiedThreeSubtree242, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree243 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285732246578) (71035248430))
theorem certifiedThreeSubtree243_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree243 ⟨207232172032, 207769042944, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree243_supported : certifiedThreeSubtree243.supported := by
  norm_num [certifiedThreeSubtree243, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree244 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285788560092) (71045601181))
theorem certifiedThreeSubtree244_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree244 ⟨207769042944, 208305913856, 136365211648, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree244_supported : certifiedThreeSubtree244.supported := by
  norm_num [certifiedThreeSubtree244, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree245 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285766941780) (71021981227))
theorem certifiedThreeSubtree245_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree245 ⟨208305913856, 209379655680, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree245_supported : certifiedThreeSubtree245.supported := by
  norm_num [certifiedThreeSubtree245, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree246 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214516268432) (68833237239))
theorem certifiedThreeSubtree246_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree246 ⟨208305913856, 208842784768, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree246_supported : certifiedThreeSubtree246.supported := by
  norm_num [certifiedThreeSubtree246, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree247 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285723684000) (71011042587))
theorem certifiedThreeSubtree247_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree247 ⟨208842784768, 209379655680, 134217728000, 135291469824⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree247_supported : certifiedThreeSubtree247.supported := by
  norm_num [certifiedThreeSubtree247, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree248 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214544762513) (68824099729))
theorem certifiedThreeSubtree248_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree248 ⟨209379655680, 209916526592, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree248_supported : certifiedThreeSubtree248.supported := by
  norm_num [certifiedThreeSubtree248, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree249 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285746234820) (71002297268))
theorem certifiedThreeSubtree249_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree249 ⟨209916526592, 210453397504, 133143986176, 134217728000⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree249_supported : certifiedThreeSubtree249.supported := by
  norm_num [certifiedThreeSubtree249, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
