import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree148 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.separate (285987651779) (70371811040))) (.split (.leaf 256 .earlyPair (.separate (286044603188) (70453281185))) (.leaf 256 .earlyPair (.separate (286311471796) (70474889917))))) (.split (.split (.leaf 256 .earlyPair (.separate (285894827395) (70307914040))) (.leaf 256 .earlyPair (.separate (286129863432) (70320376765)))) (.split (.leaf 256 .earlyPair (.separate (286557576596) (70486634504))) (.leaf 256 .earlyPair (.separate (286783774921) (70498613390)))))
theorem certifiedThreeSubtree148_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree148 ⟨257698037760, 274877906944, 34359738368, 51539607552⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree148_supported : certifiedThreeSubtree148.supported := by
  norm_num [certifiedThreeSubtree148, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree149 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285921951646) (70425740542))) (.leaf 512 .earlyPair (.separate (286179339443) (70440126034)))
theorem certifiedThreeSubtree149_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree149 ⟨257698037760, 266287972352, 51539607552, 60129542144⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree149_supported : certifiedThreeSubtree149.supported := by
  norm_num [certifiedThreeSubtree149, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree150 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286585332257) (70604738957))) (.split (.leaf 256 .earlyPair (.separate (287113045447) (70670861467))) (.leaf 512 .earlyPair (.separate (286645217156) (70550663202))))
theorem certifiedThreeSubtree150_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree150 ⟨257698037760, 266287972352, 60129542144, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree150_supported : certifiedThreeSubtree150.supported := by
  norm_num [certifiedThreeSubtree150, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree151 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (286416524183) (70453139423))) (.leaf 512 .earlyPair (.separate (286641450493) (70485118061)))
theorem certifiedThreeSubtree151_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree151 ⟨266287972352, 274877906944, 51539607552, 60129542144⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree151_supported : certifiedThreeSubtree151.supported := by
  norm_num [certifiedThreeSubtree151, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree152 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (287344337566) (70702868869))) (.leaf 512 .earlyPair (.separate (286872388874) (70593074141)))) (.leaf 1024 .earlyPair (.separate (286896410701) (70581117115)))
theorem certifiedThreeSubtree152_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree152 ⟨266287972352, 274877906944, 60129542144, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree152_supported : certifiedThreeSubtree152.supported := by
  norm_num [certifiedThreeSubtree152, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree153 : ProposedSubdivision := .split (.split (.leaf 128 .earlyPair (.separate (284962875672) (70798022456))) (.leaf 256 .earlyPair (.separate (283908114586) (70459406030)))) (.split (.leaf 256 .earlyPair (.separate (284166097470) (70590919094))) (.leaf 256 .earlyPair (.separate (284685033265) (70664207737))))
theorem certifiedThreeSubtree153_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree153 ⟨206158430208, 214748364800, 68719476736, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree153_supported : certifiedThreeSubtree153.supported := by
  norm_num [certifiedThreeSubtree153, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree154 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (284413478775) (70555481591))) (.leaf 256 .earlyPair (.separate (284889312670) (70617427265)))) (.split (.leaf 256 .earlyPair (.separate (285174106195) (70758143066))) (.leaf 512 .earlyPair (.separate (284842432059) (70613289289))))
theorem certifiedThreeSubtree154_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree154 ⟨214748364800, 223338299392, 68719476736, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree154_supported : certifiedThreeSubtree154.supported := by
  norm_num [certifiedThreeSubtree154, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree155 : ProposedSubdivision := .split (.leaf 256 .earlyPair (.separate (284943800183) (70799265224))) (.leaf 512 .earlyPair (.separate (284654964589) (70665718288)))
theorem certifiedThreeSubtree155_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree155 ⟨206158430208, 214748364800, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree155_supported : certifiedThreeSubtree155.supported := by
  norm_num [certifiedThreeSubtree155, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree156 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284915594869) (70795748941))) (.leaf 1024 .earlyPair (.separate (285008039697) (70767469276)))
theorem certifiedThreeSubtree156_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree156 ⟨206158430208, 214748364800, 94489280512, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree156_supported : certifiedThreeSubtree156.supported := by
  norm_num [certifiedThreeSubtree156, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree157 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285128922627) (70742468128))) (.leaf 1024 .earlyPair (.separate (285180028810) (70706777677)))
theorem certifiedThreeSubtree157_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree157 ⟨214748364800, 223338299392, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree157_supported : certifiedThreeSubtree157.supported := by
  norm_num [certifiedThreeSubtree157, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree158 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285322077255) (70772702724))) (.split (.leaf 256 .earlyPair (.separate (285720535198) (70911546055))) (.leaf 512 .earlyPair (.separate (285154223659) (70728840506))))
theorem certifiedThreeSubtree158_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree158 ⟨214748364800, 219043332096, 94489280512, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree158_supported : certifiedThreeSubtree158.supported := by
  norm_num [certifiedThreeSubtree158, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree159 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285800389980) (70872280601))) (.leaf 512 .earlyPair (.separate (285223725642) (70692180937)))) (.split (.leaf 512 .earlyPair (.separate (285371149719) (70765403436))) (.leaf 512 .earlyPair (.separate (285581521113) (70791885146))))
theorem certifiedThreeSubtree159_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree159 ⟨219043332096, 223338299392, 94489280512, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree159_supported : certifiedThreeSubtree159.supported := by
  norm_num [certifiedThreeSubtree159, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree160 : ProposedSubdivision := .split (.leaf 256 .earlyPair (.separate (285336910431) (70691597965))) (.leaf 512 .earlyPair (.separate (284964315331) (70543551658)))
theorem certifiedThreeSubtree160_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree160 ⟨223338299392, 231928233984, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree160_supported : certifiedThreeSubtree160.supported := by
  norm_num [certifiedThreeSubtree160, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree161 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285275964803) (70679204520))) (.leaf 1024 .earlyPair (.separate (285287595407) (70629517252)))
theorem certifiedThreeSubtree161_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree161 ⟨223338299392, 231928233984, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree161_supported : certifiedThreeSubtree161.supported := by
  norm_num [certifiedThreeSubtree161, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree162 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285359262193) (70591593989))) (.leaf 512 .earlyPair (.separate (285729331839) (70636298256)))
theorem certifiedThreeSubtree162_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree162 ⟨231928233984, 240518168576, 68719476736, 77309411328⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree162_supported : certifiedThreeSubtree162.supported := by
  norm_num [certifiedThreeSubtree162, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree163 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285534441395) (70615093212))) (.leaf 512 .earlyPair (.separate (285885789476) (70711576992)))
theorem certifiedThreeSubtree163_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree163 ⟨231928233984, 236223201280, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree163_supported : certifiedThreeSubtree163.supported := by
  norm_num [certifiedThreeSubtree163, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree164 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285897108664) (70663784512))) (.split (.leaf 256 .earlyPair (.separate (286308457733) (70802956561))) (.leaf 512 .earlyPair (.separate (285690270228) (70609973920))))
theorem certifiedThreeSubtree164_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree164 ⟨236223201280, 240518168576, 77309411328, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree164_supported : certifiedThreeSubtree164.supported := by
  norm_num [certifiedThreeSubtree164, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree165 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285459864066) (70703879894))) (.split (.leaf 256 .earlyPair (.separate (285864045610) (70833825663))) (.leaf 512 .earlyPair (.separate (285277241900) (70657128029))))
theorem certifiedThreeSubtree165_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree165 ⟨223338299392, 227633266688, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree165_supported : certifiedThreeSubtree165.supported := by
  norm_num [certifiedThreeSubtree165, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree166 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285911808754) (70802396766))) (.leaf 512 .earlyPair (.separate (285315069179) (70617669700)))) (.leaf 1024 .earlyPair (.separate (285815863343) (70748885835)))
theorem certifiedThreeSubtree166_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree166 ⟨227633266688, 231928233984, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree166_supported : certifiedThreeSubtree166.supported := by
  norm_num [certifiedThreeSubtree166, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree167 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285430939892) (70727098694))) (.leaf 512 .earlyPair (.separate (285631769873) (70755574238)))
theorem certifiedThreeSubtree167_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree167 ⟨223338299392, 227633266688, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree167_supported : certifiedThreeSubtree167.supported := by
  norm_num [certifiedThreeSubtree167, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree168 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285785475113) (70823449537))) (.leaf 1024 .earlyPair (.separate (285588643555) (70745983194)))
theorem certifiedThreeSubtree168_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree168 ⟨223338299392, 227633266688, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree168_supported : certifiedThreeSubtree168.supported := by
  norm_num [certifiedThreeSubtree168, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree169 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (285826347078) (70778458356))) (.leaf 512 .earlyPair (.separate (286014798750) (70808215860)))
theorem certifiedThreeSubtree169_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree169 ⟨227633266688, 231928233984, 94489280512, 98784247808⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree169_supported : certifiedThreeSubtree169.supported := by
  norm_num [certifiedThreeSubtree169, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree170 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285780217599) (70772237555))) (.leaf 1024 .earlyPair (.separate (285965756041) (70799728665)))
theorem certifiedThreeSubtree170_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree170 ⟨227633266688, 231928233984, 98784247808, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree170_supported : certifiedThreeSubtree170.supported := by
  norm_num [certifiedThreeSubtree170, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree171 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.separate (285839025863) (70703935338))) (.split (.leaf 512 .earlyPair (.separate (285851866464) (70735454548))) (.leaf 512 .earlyPair (.separate (286031297000) (70754889583))))
theorem certifiedThreeSubtree171_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree171 ⟨231928233984, 236223201280, 85899345920, 94489280512⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree171_supported : certifiedThreeSubtree171.supported := by
  norm_num [certifiedThreeSubtree171, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
