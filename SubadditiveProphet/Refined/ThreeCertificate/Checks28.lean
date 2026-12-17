import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree528 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (287060012848) (70878851233))) (.leaf 1024 .earlyPair (.separate (286828851209) (70823085665)))
theorem certifiedThreeSubtree528_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree528 ⟨246960619520, 249108103168, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree528_supported : certifiedThreeSubtree528.supported := by
  norm_num [certifiedThreeSubtree528, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree529 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286849495064) (70851408157))) (.leaf 1024 .earlyPair (.coupled (215855051874) (33873324600)))
theorem certifiedThreeSubtree529_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree529 ⟨244813135872, 246960619520, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree529_supported : certifiedThreeSubtree529.supported := by
  norm_num [certifiedThreeSubtree529, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree530 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286991583377) (70874965613))) (.leaf 512 .earlyPair (.coupled (216286885606) (33829754984)))
theorem certifiedThreeSubtree530_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree530 ⟨246960619520, 249108103168, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree530_supported : certifiedThreeSubtree530.supported := by
  norm_num [certifiedThreeSubtree530, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree531 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286802296957) (70787509140))) (.leaf 512 .earlyPair (.separate (286940180878) (70804687390)))
theorem certifiedThreeSubtree531_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree531 ⟨249108103168, 253403070464, 85899345920, 90194313216⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree531_supported : certifiedThreeSubtree531.supported := by
  norm_num [certifiedThreeSubtree531, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree532 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286734797021) (70775846156))) (.leaf 1024 .earlyPair (.separate (286870421866) (70796018904)))
theorem certifiedThreeSubtree532_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree532 ⟨249108103168, 253403070464, 90194313216, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree532_supported : certifiedThreeSubtree532.supported := by
  norm_num [certifiedThreeSubtree532, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree533 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (287072958207) (70820283213))) (.leaf 512 .earlyPair (.separate (287200719663) (70843163111)))
theorem certifiedThreeSubtree533_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree533 ⟨253403070464, 257698037760, 85899345920, 90194313216⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree533_supported : certifiedThreeSubtree533.supported := by
  norm_num [certifiedThreeSubtree533, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree534 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (287001008514) (70820436186))) (.leaf 1024 .earlyPair (.separate (287126645858) (70852896286)))
theorem certifiedThreeSubtree534_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree534 ⟨253403070464, 257698037760, 90194313216, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree534_supported : certifiedThreeSubtree534.supported := by
  norm_num [certifiedThreeSubtree534, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree535 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286804754220) (70790934952))) (.leaf 512 .earlyPair (.coupled (216184747942) (33866523593)))
theorem certifiedThreeSubtree535_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree535 ⟨249108103168, 251255586816, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree535_supported : certifiedThreeSubtree535.supported := by
  norm_num [certifiedThreeSubtree535, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree536 : ProposedSubdivision := .leaf 1024 .earlyPair (.coupled (216088092209) (33864243857))
theorem certifiedThreeSubtree536_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree536 ⟨251255586816, 253403070464, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree536_supported : certifiedThreeSubtree536.supported := by
  norm_num [certifiedThreeSubtree536, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree537 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216202152132) (33827684028))) (.leaf 1024 .earlyPair (.coupled (216338461825) (33763076788)))
theorem certifiedThreeSubtree537_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree537 ⟨249108103168, 253403070464, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree537_supported : certifiedThreeSubtree537.supported := by
  norm_num [certifiedThreeSubtree537, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree538 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216212918434) (33799181466))) (.leaf 512 .earlyPair (.coupled (216625091915) (33751445037)))
theorem certifiedThreeSubtree538_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree538 ⟨253403070464, 257698037760, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree538_supported : certifiedThreeSubtree538.supported := by
  norm_num [certifiedThreeSubtree538, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree539 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (216759394290) (33715803351))) (.leaf 512 .earlyPair (.coupled (216888505570) (33649094714)))
theorem certifiedThreeSubtree539_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree539 ⟨253403070464, 257698037760, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree539_supported : certifiedThreeSubtree539.supported := by
  norm_num [certifiedThreeSubtree539, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree540 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286726177528) (70623681084))) (.leaf 512 .earlyPair (.separate (287051594837) (70719293017)))
theorem certifiedThreeSubtree540_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree540 ⟨257698037760, 261993005056, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree540_supported : certifiedThreeSubtree540.supported := by
  norm_num [certifiedThreeSubtree540, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree541 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286968603227) (70649657962))) (.split (.leaf 256 .earlyPair (.separate (287390343429) (70801086993))) (.leaf 512 .earlyPair (.separate (286712878889) (70610991517))))
theorem certifiedThreeSubtree541_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree541 ⟨261993005056, 266287972352, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree541_supported : certifiedThreeSubtree541.supported := by
  norm_num [certifiedThreeSubtree541, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree542 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286979362217) (70712750640))) (.split (.leaf 512 .earlyPair (.separate (287002846051) (70756603158))) (.leaf 512 .earlyPair (.separate (287122913379) (70787424592))))
theorem certifiedThreeSubtree542_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree542 ⟨257698037760, 261993005056, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree542_supported : certifiedThreeSubtree542.supported := by
  norm_num [certifiedThreeSubtree542, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree543 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (287213371499) (70774382424))) (.split (.leaf 512 .earlyPair (.separate (287238156309) (70820690786))) (.leaf 512 .earlyPair (.separate (287348656893) (70847111564))))
theorem certifiedThreeSubtree543_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree543 ⟨261993005056, 266287972352, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree543_supported : certifiedThreeSubtree543.supported := by
  norm_num [certifiedThreeSubtree543, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree544 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (287191636822) (70702743544))) (.leaf 1024 .earlyPair (.separate (287113620290) (70703169253)))
theorem certifiedThreeSubtree544_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree544 ⟨266287972352, 270582939648, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree544_supported : certifiedThreeSubtree544.supported := by
  norm_num [certifiedThreeSubtree544, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree545 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (287429929444) (70727436884))) (.split (.leaf 512 .earlyPair (.separate (287051328626) (70673163891))) (.leaf 256 .earlyPair (.coupled (217374571481) (33816212048))))
theorem certifiedThreeSubtree545_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree545 ⟨270582939648, 274877906944, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree545_supported : certifiedThreeSubtree545.supported := by
  norm_num [certifiedThreeSubtree545, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree546 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (287431501174) (70814301661))) (.split (.leaf 512 .earlyPair (.separate (287455354323) (70867216449))) (.leaf 256 .earlyPair (.coupled (217555630832) (33747781430))))
theorem certifiedThreeSubtree546_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree546 ⟨266287972352, 270582939648, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree546_supported : certifiedThreeSubtree546.supported := by
  norm_num [certifiedThreeSubtree546, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree547 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217148835832) (33749442153))) (.leaf 512 .earlyPair (.coupled (217368897166) (33643220532)))
theorem certifiedThreeSubtree547_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree547 ⟨270582939648, 274877906944, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree547_supported : certifiedThreeSubtree547.supported := by
  norm_num [certifiedThreeSubtree547, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree548 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (286928616786) (70762624659))) (.leaf 512 .earlyPair (.coupled (216450849141) (33822543588)))
theorem certifiedThreeSubtree548_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree548 ⟨257698037760, 261993005056, 85899345920, 90194313216⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree548_supported : certifiedThreeSubtree548.supported := by
  norm_num [certifiedThreeSubtree548, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
