import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree826 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284874836742) (71093919585))) (.leaf 1024 .earlyPair (.separate (284675240280) (71047498527)))
theorem certifiedThreeSubtree826_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree826 ⟨182536110080, 184683593728, 146028888064, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree826_supported : certifiedThreeSubtree826.supported := by
  norm_num [certifiedThreeSubtree826, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree827 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284570394315) (71052683281))) (.leaf 1024 .earlyPair (.separate (284762936239) (71110138779)))
theorem certifiedThreeSubtree827_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree827 ⟨180388626432, 182536110080, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree827_supported : certifiedThreeSubtree827.supported := by
  norm_num [certifiedThreeSubtree827, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree828 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284866648385) (71104429508))
theorem certifiedThreeSubtree828_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree828 ⟨182536110080, 184683593728, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree828_supported : certifiedThreeSubtree828.supported := by
  norm_num [certifiedThreeSubtree828, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree829 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284659495189) (71063137374))) (.leaf 1024 .earlyPair (.separate (284805086263) (71090094123)))
theorem certifiedThreeSubtree829_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree829 ⟨182536110080, 184683593728, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree829_supported : certifiedThreeSubtree829.supported := by
  norm_num [certifiedThreeSubtree829, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree830 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284775363439) (71047070332))
theorem certifiedThreeSubtree830_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree830 ⟨184683593728, 186831077376, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree830_supported : certifiedThreeSubtree830.supported := by
  norm_num [certifiedThreeSubtree830, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree831 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284960960419) (71105712604))) (.leaf 1024 .earlyPair (.separate (284712770466) (71031326720)))
theorem certifiedThreeSubtree831_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree831 ⟨184683593728, 186831077376, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree831_supported : certifiedThreeSubtree831.supported := by
  norm_num [certifiedThreeSubtree831, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree832 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285057350433) (71107930724))) (.leaf 1024 .earlyPair (.separate (284806205516) (71023617039)))
theorem certifiedThreeSubtree832_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree832 ⟨186831077376, 188978561024, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree832_supported : certifiedThreeSubtree832.supported := by
  norm_num [certifiedThreeSubtree832, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree833 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284854573244) (71057218280))) (.leaf 1024 .earlyPair (.separate (284994439071) (71079531175)))
theorem certifiedThreeSubtree833_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree833 ⟨186831077376, 188978561024, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree833_supported : certifiedThreeSubtree833.supported := by
  norm_num [certifiedThreeSubtree833, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree834 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (284759365099) (71056786593))) (.leaf 1024 .earlyPair (.separate (284902073847) (71087564810)))
theorem certifiedThreeSubtree834_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree834 ⟨184683593728, 186831077376, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree834_supported : certifiedThreeSubtree834.supported := by
  norm_num [certifiedThreeSubtree834, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree835 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284948704284) (71113392864))
theorem certifiedThreeSubtree835_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree835 ⟨184683593728, 185757335552, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree835_supported : certifiedThreeSubtree835.supported := by
  norm_num [certifiedThreeSubtree835, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree836 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284894657048) (71088880627))
theorem certifiedThreeSubtree836_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree836 ⟨185757335552, 186831077376, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree836_supported : certifiedThreeSubtree836.supported := by
  norm_num [certifiedThreeSubtree836, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree837 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (285042839304) (71113429059))
theorem certifiedThreeSubtree837_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree837 ⟨186831077376, 187904819200, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree837_supported : certifiedThreeSubtree837.supported := by
  norm_num [certifiedThreeSubtree837, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree838 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284985920386) (71083897026))
theorem certifiedThreeSubtree838_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree838 ⟨187904819200, 188978561024, 150323855360, 152471339008⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree838_supported : certifiedThreeSubtree838.supported := by
  norm_num [certifiedThreeSubtree838, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree839 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285034424839) (71116411119))
theorem certifiedThreeSubtree839_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree839 ⟨186831077376, 187904819200, 152471339008, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree839_supported : certifiedThreeSubtree839.supported := by
  norm_num [certifiedThreeSubtree839, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree840 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285036713031) (71092550818))
theorem certifiedThreeSubtree840_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree840 ⟨187904819200, 188978561024, 152471339008, 153545080832⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree840_supported : certifiedThreeSubtree840.supported := by
  norm_num [certifiedThreeSubtree840, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree841 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (285129761052) (71120380468))
theorem certifiedThreeSubtree841_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree841 ⟨187904819200, 188978561024, 153545080832, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree841_supported : certifiedThreeSubtree841.supported := by
  norm_num [certifiedThreeSubtree841, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree842 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (283986928228) (71023939414))) (.leaf 1024 .earlyPair (.separate (284310038224) (71086754502)))
theorem certifiedThreeSubtree842_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree842 ⟨171798691840, 176093659136, 154618822656, 158913789952⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree842_supported : certifiedThreeSubtree842.supported := by
  norm_num [certifiedThreeSubtree842, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree843 : ProposedSubdivision := .leaf 2048 .earlyPair (.separate (284187225990) (71089307417))
theorem certifiedThreeSubtree843_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree843 ⟨171798691840, 173946175488, 158913789952, 163208757248⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree843_supported : certifiedThreeSubtree843.supported := by
  norm_num [certifiedThreeSubtree843, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree844 : ProposedSubdivision := .leaf 1024 .earlyPair (.separate (284423021572) (71107550008))
theorem certifiedThreeSubtree844_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree844 ⟨173946175488, 176093659136, 158913789952, 161061273600⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree844_supported : certifiedThreeSubtree844.supported := by
  norm_num [certifiedThreeSubtree844, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
