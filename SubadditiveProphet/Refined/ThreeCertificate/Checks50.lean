import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree930 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284886344668) (71136490286))
theorem certifiedThreeSubtree930_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree930 ⟨182536110080, 183072980992, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree930_supported : certifiedThreeSubtree930.supported := by
  norm_num [certifiedThreeSubtree930, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree931 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284957899721) (71152111233))
theorem certifiedThreeSubtree931_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree931 ⟨183072980992, 183609851904, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree931_supported : certifiedThreeSubtree931.supported := by
  norm_num [certifiedThreeSubtree931, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree932 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284980216177) (71164946985))
theorem certifiedThreeSubtree932_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree932 ⟨182536110080, 183072980992, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree932_supported : certifiedThreeSubtree932.supported := by
  norm_num [certifiedThreeSubtree932, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree933 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213888381570) (33912051265))
theorem certifiedThreeSubtree933_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree933 ⟨183072980992, 183609851904, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree933_supported : certifiedThreeSubtree933.supported := by
  norm_num [certifiedThreeSubtree933, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree934 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285028969963) (71163965013))
theorem certifiedThreeSubtree934_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree934 ⟨183609851904, 184146722816, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree934_supported : certifiedThreeSubtree934.supported := by
  norm_num [certifiedThreeSubtree934, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree935 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (213934972194) (33915545466))
theorem certifiedThreeSubtree935_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree935 ⟨184146722816, 184683593728, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree935_supported : certifiedThreeSubtree935.supported := by
  norm_num [certifiedThreeSubtree935, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree936 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213881408208) (33888412260))) (.leaf 1024 .earlyPair (.coupled (214012176132) (33895726634)))
theorem certifiedThreeSubtree936_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree936 ⟨183609851904, 184683593728, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree936_supported : certifiedThreeSubtree936.supported := by
  norm_num [certifiedThreeSubtree936, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree937 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284941394542) (71118501051))
theorem certifiedThreeSubtree937_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree937 ⟨184683593728, 185757335552, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree937_supported : certifiedThreeSubtree937.supported := by
  norm_num [certifiedThreeSubtree937, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree938 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284946101310) (71096864995))
theorem certifiedThreeSubtree938_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree938 ⟨185757335552, 186831077376, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree938_supported : certifiedThreeSubtree938.supported := by
  norm_num [certifiedThreeSubtree938, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree939 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285039666392) (71125109106))
theorem certifiedThreeSubtree939_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree939 ⟨185757335552, 186831077376, 155692564480, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree939_supported : certifiedThreeSubtree939.supported := by
  norm_num [certifiedThreeSubtree939, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree940 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284992905443) (71127478091))
theorem certifiedThreeSubtree940_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree940 ⟨184683593728, 185757335552, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree940_supported : certifiedThreeSubtree940.supported := by
  norm_num [certifiedThreeSubtree940, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree941 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285085214205) (71158080547))
theorem certifiedThreeSubtree941_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree941 ⟨184683593728, 185220464640, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree941_supported : certifiedThreeSubtree941.supported := by
  norm_num [certifiedThreeSubtree941, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree942 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284960022444) (71118652754))
theorem certifiedThreeSubtree942_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree942 ⟨185220464640, 185757335552, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree942_supported : certifiedThreeSubtree942.supported := by
  norm_num [certifiedThreeSubtree942, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree943 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285132208793) (71160354589))
theorem certifiedThreeSubtree943_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree943 ⟨185757335552, 186294206464, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree943_supported : certifiedThreeSubtree943.supported := by
  norm_num [certifiedThreeSubtree943, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree944 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285006288834) (71117868920))
theorem certifiedThreeSubtree944_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree944 ⟨186294206464, 186831077376, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree944_supported : certifiedThreeSubtree944.supported := by
  norm_num [certifiedThreeSubtree944, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree945 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285029933596) (71130896963))
theorem certifiedThreeSubtree945_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree945 ⟨185757335552, 186294206464, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree945_supported : certifiedThreeSubtree945.supported := by
  norm_num [certifiedThreeSubtree945, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree946 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285099368006) (71145901919))
theorem certifiedThreeSubtree946_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree946 ⟨186294206464, 186831077376, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree946_supported : certifiedThreeSubtree946.supported := by
  norm_num [certifiedThreeSubtree946, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree947 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285085282674) (71124731057))
theorem certifiedThreeSubtree947_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree947 ⟨186831077376, 187904819200, 154618822656, 155692564480⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree947_supported : certifiedThreeSubtree947.supported := by
  norm_num [certifiedThreeSubtree947, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
