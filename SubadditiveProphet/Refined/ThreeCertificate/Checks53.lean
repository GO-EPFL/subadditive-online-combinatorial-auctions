import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree981 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284857799358) (71152681867))
theorem certifiedThreeSubtree981_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree981 ⟨180925497344, 181462368256, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree981_supported : certifiedThreeSubtree981.supported := by
  norm_num [certifiedThreeSubtree981, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree982 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213660424901) (33896592442))) (.leaf 1024 .earlyPair (.coupled (213792661156) (33904455456)))
theorem certifiedThreeSubtree982_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree982 ⟨180388626432, 181462368256, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree982_supported : certifiedThreeSubtree982.supported := by
  norm_num [certifiedThreeSubtree982, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree983 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213709138186) (33900644073))) (.leaf 1024 .earlyPair (.coupled (213840946430) (33908355146)))
theorem certifiedThreeSubtree983_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree983 ⟨181462368256, 182536110080, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree983_supported : certifiedThreeSubtree983.supported := by
  norm_num [certifiedThreeSubtree983, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree984 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213786957082) (33881136712))) (.leaf 1024 .earlyPair (.coupled (213918565449) (33888749760)))
theorem certifiedThreeSubtree984_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree984 ⟨181462368256, 182536110080, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree984_supported : certifiedThreeSubtree984.supported := by
  norm_num [certifiedThreeSubtree984, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree985 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213738456235) (33877194086))) (.leaf 1024 .earlyPair (.coupled (213870490817) (33884958276)))
theorem certifiedThreeSubtree985_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree985 ⟨180388626432, 181462368256, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree985_supported : certifiedThreeSubtree985.supported := by
  norm_num [certifiedThreeSubtree985, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree986 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213840760022) (33871728142))
theorem certifiedThreeSubtree986_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree986 ⟨180388626432, 181462368256, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree986_supported : certifiedThreeSubtree986.supported := by
  norm_num [certifiedThreeSubtree986, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree987 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213888667335) (33875458607))
theorem certifiedThreeSubtree987_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree987 ⟨181462368256, 182536110080, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree987_supported : certifiedThreeSubtree987.supported := by
  norm_num [certifiedThreeSubtree987, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree988 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213965965504) (33855782791))
theorem certifiedThreeSubtree988_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree988 ⟨181462368256, 182536110080, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree988_supported : certifiedThreeSubtree988.supported := by
  norm_num [certifiedThreeSubtree988, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree989 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213834605881) (33884875534))) (.leaf 1024 .earlyPair (.coupled (213965792058) (33892338646)))
theorem certifiedThreeSubtree989_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree989 ⟨182536110080, 183609851904, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree989_supported : certifiedThreeSubtree989.supported := by
  norm_num [certifiedThreeSubtree989, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree990 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213935728510) (33878987266))
theorem certifiedThreeSubtree990_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree990 ⟨182536110080, 183609851904, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree990_supported : certifiedThreeSubtree990.supported := by
  norm_num [certifiedThreeSubtree990, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree991 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (213981949094) (33882315783))
theorem certifiedThreeSubtree991_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree991 ⟨183609851904, 184683593728, 163208757248, 164282499072⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree991_supported : certifiedThreeSubtree991.supported := by
  norm_num [certifiedThreeSubtree991, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree992 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214058837995) (33862428703))
theorem certifiedThreeSubtree992_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree992 ⟨183609851904, 184683593728, 164282499072, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree992_supported : certifiedThreeSubtree992.supported := by
  norm_num [certifiedThreeSubtree992, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree993 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214012821048) (33859205335))
theorem certifiedThreeSubtree993_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree993 ⟨182536110080, 183609851904, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree993_supported : certifiedThreeSubtree993.supported := by
  norm_num [certifiedThreeSubtree993, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree994 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214089734129) (33839383717))
theorem certifiedThreeSubtree994_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree994 ⟨182536110080, 183609851904, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree994_supported : certifiedThreeSubtree994.supported := by
  norm_num [certifiedThreeSubtree994, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree995 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214135548944) (33842502543))
theorem certifiedThreeSubtree995_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree995 ⟨183609851904, 184683593728, 165356240896, 166429982720⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree995_supported : certifiedThreeSubtree995.supported := by
  norm_num [certifiedThreeSubtree995, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree996 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (214212082778) (33822537652))
theorem certifiedThreeSubtree996_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree996 ⟨183609851904, 184683593728, 166429982720, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree996_supported : certifiedThreeSubtree996.supported := by
  norm_num [certifiedThreeSubtree996, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
