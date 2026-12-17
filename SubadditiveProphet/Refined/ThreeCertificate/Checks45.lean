import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree845 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284603560399) (71167262992))) (.leaf 1024 .earlyPair (.separate (284369774651) (71086867611)))
theorem certifiedThreeSubtree845_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree845 ⟨173946175488, 176093659136, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree845_supported : certifiedThreeSubtree845.supported := by
  norm_num [certifiedThreeSubtree845, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree846 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284428920401) (71092295924))
theorem certifiedThreeSubtree846_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree846 ⟨176093659136, 178241142784, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree846_supported : certifiedThreeSubtree846.supported := by
  norm_num [certifiedThreeSubtree846, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree847 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284654467593) (71107616637))
theorem certifiedThreeSubtree847_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree847 ⟨178241142784, 180388626432, 154618822656, 156766306304⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree847_supported : certifiedThreeSubtree847.supported := by
  norm_num [certifiedThreeSubtree847, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree848 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284651505653) (71112543112))
theorem certifiedThreeSubtree848_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree848 ⟨178241142784, 180388626432, 156766306304, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree848_supported : certifiedThreeSubtree848.supported := by
  norm_num [certifiedThreeSubtree848, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree849 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284539429792) (71112450201))
theorem certifiedThreeSubtree849_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree849 ⟨176093659136, 178241142784, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree849_supported : certifiedThreeSubtree849.supported := by
  norm_num [certifiedThreeSubtree849, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree850 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284525210098) (71121477781))) (.leaf 1024 .earlyPair (.separate (284678571563) (71150053672)))
theorem certifiedThreeSubtree850_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree850 ⟨176093659136, 178241142784, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree850_supported : certifiedThreeSubtree850.supported := by
  norm_num [certifiedThreeSubtree850, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree851 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284638242266) (71117744074))) (.leaf 1024 .earlyPair (.separate (284788618368) (71150946428)))
theorem certifiedThreeSubtree851_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree851 ⟨178241142784, 180388626432, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree851_supported : certifiedThreeSubtree851.supported := by
  norm_num [certifiedThreeSubtree851, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree852 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284634379113) (71124595839))
theorem certifiedThreeSubtree852_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree852 ⟨178241142784, 179314884608, 161061273600, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree852_supported : certifiedThreeSubtree852.supported := by
  norm_num [certifiedThreeSubtree852, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree853 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284842019420) (71156673113))
theorem certifiedThreeSubtree853_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree853 ⟨179314884608, 180388626432, 161061273600, 162135015424⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree853_supported : certifiedThreeSubtree853.supported := by
  norm_num [certifiedThreeSubtree853, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree854 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284741690668) (71132472114))
theorem certifiedThreeSubtree854_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree854 ⟨179314884608, 180388626432, 162135015424, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree854_supported : certifiedThreeSubtree854.supported := by
  norm_num [certifiedThreeSubtree854, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree855 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284479421947) (71157286420))) (.leaf 1024 .earlyPair (.separate (284248808315) (71088654863)))
theorem certifiedThreeSubtree855_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree855 ⟨171798691840, 173946175488, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree855_supported : certifiedThreeSubtree855.supported := by
  norm_num [certifiedThreeSubtree855, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree856 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284284465370) (71112147691))) (.leaf 1024 .earlyPair (.separate (284443928229) (71147948443)))
theorem certifiedThreeSubtree856_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree856 ⟨171798691840, 173946175488, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree856_supported : certifiedThreeSubtree856.supported := by
  norm_num [certifiedThreeSubtree856, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree857 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284407305353) (71118183900))) (.leaf 1024 .earlyPair (.separate (284563695349) (71145621459)))
theorem certifiedThreeSubtree857_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree857 ⟨173946175488, 176093659136, 163208757248, 165356240896⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree857_supported : certifiedThreeSubtree857.supported := by
  norm_num [certifiedThreeSubtree857, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree858 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284405855510) (71124011524))
theorem certifiedThreeSubtree858_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree858 ⟨173946175488, 175019917312, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree858_supported : certifiedThreeSubtree858.supported := by
  norm_num [certifiedThreeSubtree858, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree859 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284561146478) (71153205032))
theorem certifiedThreeSubtree859_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree859 ⟨175019917312, 176093659136, 165356240896, 167503724544⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree859_supported : certifiedThreeSubtree859.supported := by
  norm_num [certifiedThreeSubtree859, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree860 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284479639743) (71171681788))
theorem certifiedThreeSubtree860_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree860 ⟨171798691840, 172872433664, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree860_supported : certifiedThreeSubtree860.supported := by
  norm_num [certifiedThreeSubtree860, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree861 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284442601375) (71150182749))
theorem certifiedThreeSubtree861_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree861 ⟨172872433664, 173946175488, 167503724544, 169651208192⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree861_supported : certifiedThreeSubtree861.supported := by
  norm_num [certifiedThreeSubtree861, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree862 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284535243918) (71185132230))
theorem certifiedThreeSubtree862_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree862 ⟨171798691840, 172872433664, 169651208192, 170724950016⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree862_supported : certifiedThreeSubtree862.supported := by
  norm_num [certifiedThreeSubtree862, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
