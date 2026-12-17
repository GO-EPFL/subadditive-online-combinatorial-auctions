import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree997 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213918265949) (33852159339))
theorem certifiedThreeSubtree997_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree997 ⟨180388626432, 181462368256, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree997_supported : certifiedThreeSubtree997.supported := by
  norm_num [certifiedThreeSubtree997, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree998 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213995589467) (33832549597))
theorem certifiedThreeSubtree998_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree998 ⟨180388626432, 181462368256, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree998_supported : certifiedThreeSubtree998.supported := by
  norm_num [certifiedThreeSubtree998, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree999 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214043082811) (33836066609))
theorem certifiedThreeSubtree999_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree999 ⟨181462368256, 182536110080, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree999_supported : certifiedThreeSubtree999.supported := by
  norm_num [certifiedThreeSubtree999, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1000 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214263344365) (33827433956))
theorem certifiedThreeSubtree1000_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1000 ⟨181462368256, 182536110080, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1000_supported : certifiedThreeSubtree1000.supported := by
  norm_num [certifiedThreeSubtree1000, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1001 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214216046669) (33824056002))) (.leaf 1024 .earlyPair (.coupled (214292978727) (33804341541)))
theorem certifiedThreeSubtree1001_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1001 ⟨180388626432, 181462368256, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1001_supported : certifiedThreeSubtree1001.supported := by
  norm_num [certifiedThreeSubtree1001, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1002 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214340073248) (33807614419))) (.leaf 1024 .earlyPair (.coupled (214416623895) (33787755659)))
theorem certifiedThreeSubtree1002_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1002 ⟨181462368256, 182536110080, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1002_supported : certifiedThreeSubtree1002.supported := by
  norm_num [certifiedThreeSubtree1002, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1003 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214166468679) (33819522720))
theorem certifiedThreeSubtree1003_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1003 ⟨182536110080, 183609851904, 167503724544, 168577466368⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1003_supported : certifiedThreeSubtree1003.supported := by
  norm_num [certifiedThreeSubtree1003, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1004 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214386330047) (33810689496))
theorem certifiedThreeSubtree1004_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1004 ⟨182536110080, 183609851904, 168577466368, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1004_supported : certifiedThreeSubtree1004.supported := by
  norm_num [certifiedThreeSubtree1004, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1005 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (214431754433) (33813568434))) (.leaf 1024 .earlyPair (.coupled (214507907682) (33793503508)))
theorem certifiedThreeSubtree1005_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1005 ⟨183609851904, 184683593728, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1005_supported : certifiedThreeSubtree1005.supported := by
  norm_num [certifiedThreeSubtree1005, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1006 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214424975229) (33798797234))
theorem certifiedThreeSubtree1006_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1006 ⟨182536110080, 183609851904, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1006_supported : certifiedThreeSubtree1006.supported := by
  norm_num [certifiedThreeSubtree1006, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1007 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214545877857) (33781354541))
theorem certifiedThreeSubtree1007_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1007 ⟨183609851904, 184683593728, 169651208192, 171798691840⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1007_supported : certifiedThreeSubtree1007.supported := by
  norm_num [certifiedThreeSubtree1007, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1008 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214104021759) (33865454532))
theorem certifiedThreeSubtree1008_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1008 ⟨184683593728, 185757335552, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1008_supported : certifiedThreeSubtree1008.supported := by
  norm_num [certifiedThreeSubtree1008, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1009 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214180532510) (33845424787))
theorem certifiedThreeSubtree1009_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1009 ⟨184683593728, 185757335552, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1009_supported : certifiedThreeSubtree1009.supported := by
  norm_num [certifiedThreeSubtree1009, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1010 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214224690319) (33848151943))
theorem certifiedThreeSubtree1010_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1010 ⟨185757335552, 186831077376, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1010_supported : certifiedThreeSubtree1010.supported := by
  norm_num [certifiedThreeSubtree1010, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1011 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214300828617) (33827982014))
theorem certifiedThreeSubtree1011_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1011 ⟨185757335552, 186831077376, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1011_supported : certifiedThreeSubtree1011.supported := by
  norm_num [certifiedThreeSubtree1011, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1012 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214256867630) (33825356887))
theorem certifiedThreeSubtree1012_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1012 ⟨184683593728, 185757335552, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1012_supported : certifiedThreeSubtree1012.supported := by
  norm_num [certifiedThreeSubtree1012, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1013 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (214476351839) (33816252812))
theorem certifiedThreeSubtree1013_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1013 ⟨184683593728, 185757335552, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1013_supported : certifiedThreeSubtree1013.supported := by
  norm_num [certifiedThreeSubtree1013, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
