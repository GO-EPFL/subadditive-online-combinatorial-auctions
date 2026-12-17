import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree913 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284850899742) (71102148604))
theorem certifiedThreeSubtree913_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree913 ⟨183609851904, 184683593728, 156766306304, 157840048128⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree913_supported : certifiedThreeSubtree913.supported := by
  norm_num [certifiedThreeSubtree913, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree914 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284944993120) (71130597204))
theorem certifiedThreeSubtree914_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree914 ⟨183609851904, 184683593728, 157840048128, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree914_supported : certifiedThreeSubtree914.supported := by
  norm_num [certifiedThreeSubtree914, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree915 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284741428171) (71125617334))
theorem certifiedThreeSubtree915_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree915 ⟨180388626432, 181462368256, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree915_supported : certifiedThreeSubtree915.supported := by
  norm_num [certifiedThreeSubtree915, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree916 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284946611646) (71159405257))
theorem certifiedThreeSubtree916_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree916 ⟨181462368256, 182536110080, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree916_supported : certifiedThreeSubtree916.supported := by
  norm_num [certifiedThreeSubtree916, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree917 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284845686612) (71132127470))
theorem certifiedThreeSubtree917_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree917 ⟨181462368256, 182536110080, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree917_supported : certifiedThreeSubtree917.supported := by
  norm_num [certifiedThreeSubtree917, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree918 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284794278400) (71133908523))
theorem certifiedThreeSubtree918_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree918 ⟨180388626432, 181462368256, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree918_supported : certifiedThreeSubtree918.supported := by
  norm_num [certifiedThreeSubtree918, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree919 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284888929391) (71162712743))
theorem certifiedThreeSubtree919_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree919 ⟨180388626432, 181462368256, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree919_supported : certifiedThreeSubtree919.supported := by
  norm_num [certifiedThreeSubtree919, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree920 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284937281738) (71162518236))) (.leaf 1024 .earlyPair (.coupled (213685157358) (69003405357)))
theorem certifiedThreeSubtree920_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree920 ⟨181462368256, 182536110080, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree920_supported : certifiedThreeSubtree920.supported := by
  norm_num [certifiedThreeSubtree920, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree921 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284836161271) (71139841911))
theorem certifiedThreeSubtree921_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree921 ⟨181462368256, 181999239168, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree921_supported : certifiedThreeSubtree921.supported := by
  norm_num [certifiedThreeSubtree921, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree922 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284908432987) (71151727484))
theorem certifiedThreeSubtree922_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree922 ⟨181999239168, 182536110080, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree922_supported : certifiedThreeSubtree922.supported := by
  norm_num [certifiedThreeSubtree922, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree923 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284895922531) (71130075682))
theorem certifiedThreeSubtree923_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree923 ⟨182536110080, 183609851904, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree923_supported : certifiedThreeSubtree923.supported := by
  norm_num [certifiedThreeSubtree923, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree924 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284987757636) (71165149890))
theorem certifiedThreeSubtree924_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree924 ⟨182536110080, 183072980992, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree924_supported : certifiedThreeSubtree924.supported := by
  norm_num [certifiedThreeSubtree924, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree925 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284864035921) (71123714042))
theorem certifiedThreeSubtree925_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree925 ⟨183072980992, 183609851904, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree925_supported : certifiedThreeSubtree925.supported := by
  norm_num [certifiedThreeSubtree925, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree926 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285037066124) (71160037055))
theorem certifiedThreeSubtree926_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree926 ⟨183609851904, 184146722816, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree926_supported : certifiedThreeSubtree926.supported := by
  norm_num [certifiedThreeSubtree926, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree927 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284912607113) (71119865808))
theorem certifiedThreeSubtree927_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree927 ⟨184146722816, 184683593728, 158913789952, 159987531776⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree927_supported : certifiedThreeSubtree927.supported := by
  norm_num [certifiedThreeSubtree927, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree928 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284935363222) (71135426851))
theorem certifiedThreeSubtree928_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree928 ⟨183609851904, 184146722816, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree928_supported : certifiedThreeSubtree928.supported := by
  norm_num [certifiedThreeSubtree928, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree929 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285006206525) (71148136258))
theorem certifiedThreeSubtree929_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree929 ⟨184146722816, 184683593728, 159987531776, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree929_supported : certifiedThreeSubtree929.supported := by
  norm_num [certifiedThreeSubtree929, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
