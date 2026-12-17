import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree48 : ProposedSubdivision := .leaf 2048 .bestConstant (.separate (281919877420) (71051587110))
theorem certifiedThreeSubtree48_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree48 ⟨130996502528, 133143986176, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree48_supported : certifiedThreeSubtree48.supported := by
  norm_num [certifiedThreeSubtree48, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree49 : ProposedSubdivision := .leaf 1024 .bestConstant (.separate (282119709903) (71123546960))
theorem certifiedThreeSubtree49_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree49 ⟨133143986176, 135291469824, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree49_supported : certifiedThreeSubtree49.supported := by
  norm_num [certifiedThreeSubtree49, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree50 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282258956330) (71103802458))) (.split (.leaf 512 .bestConstant (.separate (282417137633) (71127025158))) (.leaf 512 .bestConstant (.coupled (211566757747) (33643165321))))
theorem certifiedThreeSubtree50_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree50 ⟨135291469824, 137438953472, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree50_supported : certifiedThreeSubtree50.supported := by
  norm_num [certifiedThreeSubtree50, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree51 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (282258527305) (71076477073))) (.leaf 1024 .bestConstant (.coupled (211344341804) (33594911037)))
theorem certifiedThreeSubtree51_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree51 ⟨133143986176, 135291469824, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree51_supported : certifiedThreeSubtree51.supported := by
  norm_num [certifiedThreeSubtree51, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree52 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211524646970) (33622972203))) (.leaf 1024 .bestConstant (.coupled (211700154997) (33594069181)))
theorem certifiedThreeSubtree52_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree52 ⟨135291469824, 137438953472, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree52_supported : certifiedThreeSubtree52.supported := by
  norm_num [certifiedThreeSubtree52, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree53 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (281807101908) (71002332382))) (.leaf 1024 .bestConstant (.coupled (210969545834) (33535184401)))
theorem certifiedThreeSubtree53_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree53 ⟨128849018880, 130996502528, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree53_supported : certifiedThreeSubtree53.supported := by
  norm_num [certifiedThreeSubtree53, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree54 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211159335375) (33565656338))) (.leaf 1024 .bestConstant (.coupled (211337431971) (33538035624)))
theorem certifiedThreeSubtree54_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree54 ⟨130996502528, 133143986176, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree54_supported : certifiedThreeSubtree54.supported := by
  norm_num [certifiedThreeSubtree54, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree55 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211435308178) (33534187383))) (.leaf 512 .bestConstant (.coupled (211613512941) (33506797900)))) (.split (.leaf 512 .bestConstant (.coupled (211800622749) (33535776802))) (.leaf 512 .bestConstant (.coupled (211976456898) (33507439294))))
theorem certifiedThreeSubtree55_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree55 ⟨128849018880, 133143986176, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree55_supported : certifiedThreeSubtree55.supported := by
  norm_num [certifiedThreeSubtree55, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree56 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211521129839) (33566642786))) (.leaf 1024 .bestConstant (.coupled (211696871060) (33538080103)))
theorem certifiedThreeSubtree56_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree56 ⟨133143986176, 135291469824, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree56_supported : certifiedThreeSubtree56.supported := by
  norm_num [certifiedThreeSubtree56, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree57 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211874635080) (33564879551))) (.leaf 512 .bestConstant (.coupled (212334082718) (33560605448)))
theorem certifiedThreeSubtree57_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree57 ⟨135291469824, 137438953472, 214748364800, 219043332096⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree57_supported : certifiedThreeSubtree57.supported := by
  norm_num [certifiedThreeSubtree57, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree58 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (212157576522) (33534599057))) (.leaf 512 .bestConstant (.coupled (212331117529) (33505346926)))) (.leaf 1024 .bestConstant (.coupled (212447358866) (33551801410)))
theorem certifiedThreeSubtree58_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree58 ⟨133143986176, 137438953472, 219043332096, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree58_supported : certifiedThreeSubtree58.supported := by
  norm_num [certifiedThreeSubtree58, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree59 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.separate (281129165540) (70897934142))) (.leaf 1024 .bestConstant (.coupled (210608573712) (33487517827)))
theorem certifiedThreeSubtree59_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree59 ⟨120259084288, 124554051584, 223338299392, 227633266688⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree59_supported : certifiedThreeSubtree59.supported := by
  norm_num [certifiedThreeSubtree59, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree60 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (210584059172) (33427787945))) (.leaf 1024 .bestConstant (.coupled (210972473065) (33436333745)))
theorem certifiedThreeSubtree60_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree60 ⟨120259084288, 124554051584, 227633266688, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree60_supported : certifiedThreeSubtree60.supported := by
  norm_num [certifiedThreeSubtree60, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree61 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (210993053366) (33495100297))) (.leaf 1024 .bestConstant (.coupled (211368670688) (33499729125)))
theorem certifiedThreeSubtree61_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree61 ⟨124554051584, 128849018880, 223338299392, 227633266688⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree61_supported : certifiedThreeSubtree61.supported := by
  norm_num [certifiedThreeSubtree61, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree62 : ProposedSubdivision := .split (.leaf 1024 .bestConstant (.coupled (211351936015) (33441900276))) (.leaf 1024 .bestConstant (.coupled (211722702779) (33444584667)))
theorem certifiedThreeSubtree62_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree62 ⟨124554051584, 128849018880, 227633266688, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree62_supported : certifiedThreeSubtree62.supported := by
  norm_num [certifiedThreeSubtree62, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree63 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (211234558554) (33403692732))) (.leaf 512 .bestConstant (.coupled (211617735848) (33409896937)))) (.split (.leaf 512 .bestConstant (.coupled (211594196014) (33351688221))) (.leaf 512 .bestConstant (.coupled (211972452257) (33355918629))))
theorem certifiedThreeSubtree63_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree63 ⟨120259084288, 124554051584, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree63_supported : certifiedThreeSubtree63.supported := by
  norm_num [certifiedThreeSubtree63, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
