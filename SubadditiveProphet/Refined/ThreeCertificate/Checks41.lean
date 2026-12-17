import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree771 : ProposedSubdivision := .leaf 2048 .bestConstant (.coupled (212739452131) (33765423496))
theorem certifiedThreeSubtree771_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree771 ⟨157840048128, 158913789952, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree771_supported : certifiedThreeSubtree771.supported := by
  norm_num [certifiedThreeSubtree771, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree772 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212897250684) (33751820079))) (.leaf 1024 .bestConstant (.coupled (213046785571) (33742910853)))
theorem certifiedThreeSubtree772_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree772 ⟨156766306304, 158913789952, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree772_supported : certifiedThreeSubtree772.supported := by
  norm_num [certifiedThreeSubtree772, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree773 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212759067144) (33734378411))) (.leaf 1024 .bestConstant (.coupled (212911103821) (33726218912)))
theorem certifiedThreeSubtree773_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree773 ⟨154618822656, 156766306304, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree773_supported : certifiedThreeSubtree773.supported := by
  norm_num [certifiedThreeSubtree773, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree774 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (212924261282) (33700579542))) (.leaf 1024 .bestConstant (.coupled (213075339799) (33692044887)))
theorem certifiedThreeSubtree774_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree774 ⟨154618822656, 156766306304, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree774_supported : certifiedThreeSubtree774.supported := by
  norm_num [certifiedThreeSubtree774, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree775 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213061408528) (33717496655))) (.leaf 1024 .bestConstant (.coupled (213210003506) (33708220338)))
theorem certifiedThreeSubtree775_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree775 ⟨156766306304, 158913789952, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree775_supported : certifiedThreeSubtree775.supported := by
  norm_num [certifiedThreeSubtree775, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree776 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213224701450) (33682954012))) (.leaf 1024 .bestConstant (.coupled (213372368096) (33673315485)))
theorem certifiedThreeSubtree776_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree776 ⟨156766306304, 158913789952, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree776_supported : certifiedThreeSubtree776.supported := by
  norm_num [certifiedThreeSubtree776, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree777 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213031474824) (33768287860))) (.leaf 1024 .earlyPair (.coupled (213178548266) (33758642455)))
theorem certifiedThreeSubtree777_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree777 ⟨158913789952, 161061273600, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree777_supported : certifiedThreeSubtree777.supported := by
  norm_num [certifiedThreeSubtree777, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree778 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213194617809) (33733449698))) (.leaf 1024 .earlyPair (.coupled (213340769189) (33723445063)))
theorem certifiedThreeSubtree778_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree778 ⟨158913789952, 161061273600, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree778_supported : certifiedThreeSubtree778.supported := by
  norm_num [certifiedThreeSubtree778, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree779 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213323947679) (33748455690))) (.leaf 1024 .earlyPair (.coupled (213467694237) (33737735819)))
theorem certifiedThreeSubtree779_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree779 ⟨161061273600, 163208757248, 188978561024, 191126044672⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree779_supported : certifiedThreeSubtree779.supported := by
  norm_num [certifiedThreeSubtree779, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree780 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213485260911) (33712905304))) (.leaf 1024 .earlyPair (.coupled (213628113854) (33701838630)))
theorem certifiedThreeSubtree780_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree780 ⟨161061273600, 163208757248, 191126044672, 193273528320⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree780_supported : certifiedThreeSubtree780.supported := by
  norm_num [certifiedThreeSubtree780, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree781 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213356910595) (33698398450))) (.leaf 1024 .earlyPair (.coupled (213502151191) (33688039393)))
theorem certifiedThreeSubtree781_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree781 ⟨158913789952, 161061273600, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree781_supported : certifiedThreeSubtree781.supported := by
  norm_num [certifiedThreeSubtree781, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree782 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213518361370) (33663137727))) (.leaf 1024 .earlyPair (.coupled (213662702429) (33652428963)))
theorem certifiedThreeSubtree782_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree782 ⟨158913789952, 161061273600, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree782_supported : certifiedThreeSubtree782.supported := by
  norm_num [certifiedThreeSubtree782, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree783 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (213645746361) (33677151369))) (.leaf 1024 .earlyPair (.coupled (213787716663) (33665742453)))
theorem certifiedThreeSubtree783_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree783 ⟨161061273600, 163208757248, 193273528320, 195421011968⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree783_supported : certifiedThreeSubtree783.supported := by
  norm_num [certifiedThreeSubtree783, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree784 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (214091380852) (33664403298))) (.leaf 512 .earlyPair (.coupled (214366043910) (33682939627)))
theorem certifiedThreeSubtree784_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree784 ⟨161061273600, 163208757248, 195421011968, 197568495616⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree784_supported : certifiedThreeSubtree784.supported := by
  norm_num [certifiedThreeSubtree784, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree785 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (213088575427) (33666555207))) (.leaf 1024 .bestConstant (.coupled (213238707634) (33657650402)))
theorem certifiedThreeSubtree785_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree785 ⟨154618822656, 156766306304, 197568495616, 199715979264⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree785_supported : certifiedThreeSubtree785.supported := by
  norm_num [certifiedThreeSubtree785, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree786 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (213538064567) (33656067412))) (.leaf 512 .bestConstant (.coupled (213819603212) (33677076273)))
theorem certifiedThreeSubtree786_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree786 ⟨154618822656, 156766306304, 199715979264, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree786_supported : certifiedThreeSubtree786.supported := by
  norm_num [certifiedThreeSubtree786, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree787 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (213673197047) (33671801986))) (.leaf 512 .bestConstant (.coupled (213952698276) (33692116910)))) (.split (.leaf 512 .bestConstant (.coupled (213834659526) (33636728147))) (.leaf 512 .bestConstant (.coupled (214113243974) (33656602382))))
theorem certifiedThreeSubtree787_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree787 ⟨156766306304, 158913789952, 197568495616, 201863462912⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree787_supported : certifiedThreeSubtree787.supported := by
  norm_num [certifiedThreeSubtree787, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
