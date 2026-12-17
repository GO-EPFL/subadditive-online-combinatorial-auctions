import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1686 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (215623532695) (33751416397))
theorem certifiedThreeSubtree1686_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1686 ⟨216895848448, 217969590272, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1686_supported : certifiedThreeSubtree1686.supported := by
  norm_num [certifiedThreeSubtree1686, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1687 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (215858099624) (33735454759))
theorem certifiedThreeSubtree1687_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1687 ⟨217969590272, 219043332096, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1687_supported : certifiedThreeSubtree1687.supported := by
  norm_num [certifiedThreeSubtree1687, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1688 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215907710772) (33715489887))) (.leaf 1024 .earlyPair (.coupled (215998124829) (33689305029)))
theorem certifiedThreeSubtree1688_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1688 ⟨216895848448, 219043332096, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1688_supported : certifiedThreeSubtree1688.supported := by
  norm_num [certifiedThreeSubtree1688, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1689 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215864725144) (33721239303))) (.leaf 1024 .earlyPair (.coupled (215956786812) (33695505104)))
theorem certifiedThreeSubtree1689_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1689 ⟨214748364800, 216895848448, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1689_supported : certifiedThreeSubtree1689.supported := by
  norm_num [certifiedThreeSubtree1689, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1690 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216005325573) (33675500287))) (.leaf 1024 .earlyPair (.coupled (216096837542) (33649572961)))
theorem certifiedThreeSubtree1690_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1690 ⟨214748364800, 216895848448, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1690_supported : certifiedThreeSubtree1690.supported := by
  norm_num [certifiedThreeSubtree1690, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1691 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216047748940) (33669448894))) (.leaf 1024 .earlyPair (.coupled (216137622641) (33643075189)))
theorem certifiedThreeSubtree1691_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1691 ⟨216895848448, 219043332096, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1691_supported : certifiedThreeSubtree1691.supported := by
  norm_num [certifiedThreeSubtree1691, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1692 : ProposedSubdivision := .leaf 2048 .earlyPair (.coupled (216354034138) (33653174356))
theorem certifiedThreeSubtree1692_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1692 ⟨216895848448, 219043332096, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1692_supported : certifiedThreeSubtree1692.supported := by
  norm_num [certifiedThreeSubtree1692, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1693 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (215947967317) (33709141463))) (.leaf 1024 .earlyPair (.coupled (216036752946) (33682512758)))
theorem certifiedThreeSubtree1693_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1693 ⟨219043332096, 221190815744, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1693_supported : certifiedThreeSubtree1693.supported := by
  norm_num [certifiedThreeSubtree1693, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1694 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216087453669) (33662803706))) (.leaf 1024 .earlyPair (.coupled (216175708144) (33635990345)))
theorem certifiedThreeSubtree1694_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1694 ⟨219043332096, 221190815744, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1694_supported : certifiedThreeSubtree1694.supported := by
  norm_num [certifiedThreeSubtree1694, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1695 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216124467354) (33655573047))) (.leaf 512 .earlyPair (.coupled (216643855144) (33678632508)))
theorem certifiedThreeSubtree1695_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1695 ⟨221190815744, 223338299392, 137438953472, 139586437120⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1695_supported : certifiedThreeSubtree1695.supported := by
  norm_num [certifiedThreeSubtree1695, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1696 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216549924866) (33628457891))) (.leaf 512 .earlyPair (.coupled (216781659551) (33631579166)))
theorem certifiedThreeSubtree1696_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1696 ⟨221190815744, 223338299392, 139586437120, 141733920768⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1696_supported : certifiedThreeSubtree1696.supported := by
  norm_num [certifiedThreeSubtree1696, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1697 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216226418862) (33616388398))) (.leaf 512 .earlyPair (.coupled (216746259905) (33639625835)))
theorem certifiedThreeSubtree1697_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1697 ⟨219043332096, 221190815744, 141733920768, 143881404416⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1697_supported : certifiedThreeSubtree1697.supported := by
  norm_num [certifiedThreeSubtree1697, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1698 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216673606327) (33608906831))
theorem certifiedThreeSubtree1698_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1698 ⟨219043332096, 221190815744, 143881404416, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1698_supported : certifiedThreeSubtree1698.supported := by
  norm_num [certifiedThreeSubtree1698, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1699 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216708637257) (33600734382))) (.leaf 1024 .earlyPair (.coupled (216845597929) (33553571804)))
theorem certifiedThreeSubtree1699_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1699 ⟨221190815744, 223338299392, 141733920768, 146028888064⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1699_supported : certifiedThreeSubtree1699.supported := by
  norm_num [certifiedThreeSubtree1699, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1700 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216145388439) (33629677112))) (.leaf 1024 .earlyPair (.coupled (216236357077) (33603559282)))
theorem certifiedThreeSubtree1700_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1700 ⟨214748364800, 216895848448, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1700_supported : certifiedThreeSubtree1700.supported := by
  norm_num [certifiedThreeSubtree1700, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1701 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216284918264) (33583771650))) (.leaf 512 .earlyPair (.coupled (216806333032) (33607725215)))
theorem certifiedThreeSubtree1701_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1701 ⟨214748364800, 216895848448, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1701_supported : certifiedThreeSubtree1701.supported := by
  norm_num [certifiedThreeSubtree1701, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1702 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216326241855) (33577126270))) (.leaf 512 .earlyPair (.coupled (216846544286) (33600542770)))
theorem certifiedThreeSubtree1702_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1702 ⟨216895848448, 219043332096, 146028888064, 148176371712⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1702_supported : certifiedThreeSubtree1702.supported := by
  norm_num [certifiedThreeSubtree1702, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1703 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216773912783) (33569908568))
theorem certifiedThreeSubtree1703_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1703 ⟨216895848448, 219043332096, 148176371712, 150323855360⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1703_supported : certifiedThreeSubtree1703.supported := by
  norm_num [certifiedThreeSubtree1703, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1704 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (216710555877) (33557523539))) (.leaf 512 .earlyPair (.coupled (216944691557) (33561382451)))) (.leaf 1024 .earlyPair (.coupled (216872080439) (33530833366)))
theorem certifiedThreeSubtree1704_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1704 ⟨214748364800, 216895848448, 150323855360, 154618822656⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1704_supported : certifiedThreeSubtree1704.supported := by
  norm_num [certifiedThreeSubtree1704, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
