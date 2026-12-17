import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree1582 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (219259155845) (33031943814))) (.leaf 256 .earlyPair (.coupled (219537257618) (32948377086)))) (.leaf 512 .earlyPair (.coupled (219552102784) (32968951737)))) (.split (.leaf 512 .earlyPair (.coupled (219637892548) (32885423537))) (.leaf 512 .earlyPair (.coupled (220092798577) (32796439663))))
theorem certifiedThreeSubtree1582_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1582 ⟨163208757248, 171798691840, 240518168576, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1582_supported : certifiedThreeSubtree1582.supported := by
  norm_num [certifiedThreeSubtree1582, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1583 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (219227950311) (32882523807))) (.leaf 256 .bestConstant (.coupled (220277186437) (32841651778)))) (.split (.leaf 256 .bestConstant (.coupled (220340681022) (32757382622))) (.leaf 256 .bestConstant (.coupled (220816080337) (32672014147))))
theorem certifiedThreeSubtree1583_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1583 ⟨154618822656, 163208757248, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1583_supported : certifiedThreeSubtree1583.supported := by
  norm_num [certifiedThreeSubtree1583, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1584 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (220742156036) (32754060653))) (.leaf 256 .earlyPair (.coupled (221188157527) (32661093486)))) (.split (.leaf 256 .bestConstant (.coupled (221272209833) (32581187988))) (.leaf 256 .earlyPair (.coupled (221709883107) (32485206368))))
theorem certifiedThreeSubtree1584_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1584 ⟨163208757248, 171798691840, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1584_supported : certifiedThreeSubtree1584.supported := by
  norm_num [certifiedThreeSubtree1584, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1585 : ProposedSubdivision := .split (.leaf 1024 .earlyPair (.coupled (216429367496) (33385356999))) (.leaf 512 .earlyPair (.coupled (216954306722) (33368873903)))
theorem certifiedThreeSubtree1585_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1585 ⟨171798691840, 176093659136, 206158430208, 210453397504⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1585_supported : certifiedThreeSubtree1585.supported := by
  norm_num [certifiedThreeSubtree1585, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1586 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (217005295556) (33325022786))) (.leaf 512 .earlyPair (.coupled (217242857520) (33286186640)))
theorem certifiedThreeSubtree1586_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1586 ⟨171798691840, 176093659136, 210453397504, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1586_supported : certifiedThreeSubtree1586.supported := by
  norm_num [certifiedThreeSubtree1586, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1587 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217189283503) (33329448847))) (.leaf 512 .earlyPair (.coupled (217419123945) (33288484613)))) (.split (.leaf 512 .earlyPair (.coupled (217475244871) (33245800073))) (.leaf 512 .earlyPair (.coupled (217702572144) (33203907401))))
theorem certifiedThreeSubtree1587_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1587 ⟨176093659136, 180388626432, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1587_supported : certifiedThreeSubtree1587.supported := by
  norm_num [certifiedThreeSubtree1587, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1588 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217293886149) (33242816504))) (.leaf 512 .earlyPair (.coupled (217528842696) (33203010666)))) (.split (.leaf 256 .earlyPair (.coupled (218148037658) (33201658938))) (.leaf 256 .earlyPair (.coupled (218650736799) (33219016417))))
theorem certifiedThreeSubtree1588_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1588 ⟨171798691840, 176093659136, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1588_supported : certifiedThreeSubtree1588.supported := by
  norm_num [certifiedThreeSubtree1588, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1589 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217758701489) (33161687772))) (.leaf 256 .earlyPair (.coupled (218823888773) (33218138293)))) (.split (.leaf 256 .earlyPair (.coupled (218607620754) (33117839844))) (.leaf 256 .earlyPair (.coupled (219102023520) (33132026465))))
theorem certifiedThreeSubtree1589_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1589 ⟨176093659136, 180388626432, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1589_supported : certifiedThreeSubtree1589.supported := by
  norm_num [certifiedThreeSubtree1589, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1590 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (217643941305) (33246025112))) (.leaf 512 .earlyPair (.coupled (217863844943) (33202112891)))) (.split (.leaf 512 .earlyPair (.coupled (217924950040) (33160551512))) (.leaf 512 .earlyPair (.coupled (218142485530) (33115773871))))
theorem certifiedThreeSubtree1590_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1590 ⟨180388626432, 184683593728, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1590_supported : certifiedThreeSubtree1590.supported := by
  norm_num [certifiedThreeSubtree1590, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1591 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218078940676) (33156789038))) (.leaf 512 .earlyPair (.coupled (218289330822) (33110093321)))) (.split (.leaf 256 .earlyPair (.coupled (218923638501) (33109399966))) (.leaf 256 .earlyPair (.coupled (219407132642) (33119898691))))
theorem certifiedThreeSubtree1591_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1591 ⟨184683593728, 188978561024, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1591_supported : certifiedThreeSubtree1591.supported := by
  norm_num [certifiedThreeSubtree1591, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1592 : ProposedSubdivision := .split (.split (.split (.leaf 256 .earlyPair (.coupled (218771706126) (33114904443))) (.leaf 256 .earlyPair (.coupled (219260555391) (33127219831)))) (.leaf 512 .earlyPair (.coupled (219114052003) (33067676241)))) (.split (.leaf 512 .earlyPair (.coupled (219259096821) (33059783010))) (.leaf 512 .earlyPair (.coupled (219528950951) (32970597217))))
theorem certifiedThreeSubtree1592_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1592 ⟨180388626432, 188978561024, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1592_supported : certifiedThreeSubtree1592.supported := by
  norm_num [certifiedThreeSubtree1592, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1593 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218509358068) (33160995047))) (.leaf 512 .earlyPair (.coupled (218788053297) (33075942214)))) (.split (.leaf 512 .earlyPair (.coupled (218957132766) (33073088293))) (.leaf 512 .earlyPair (.coupled (219231187640) (32986338581))))
theorem certifiedThreeSubtree1593_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1593 ⟨171798691840, 180388626432, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1593_supported : certifiedThreeSubtree1593.supported := by
  norm_num [certifiedThreeSubtree1593, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1594 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219064339432) (32990476095))) (.leaf 256 .earlyPair (.coupled (219904188982) (32944370238)))) (.split (.leaf 512 .earlyPair (.coupled (219502941823) (32899220087))) (.leaf 256 .earlyPair (.coupled (220338206289) (32850716518))))
theorem certifiedThreeSubtree1594_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1594 ⟨171798691840, 180388626432, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1594_supported : certifiedThreeSubtree1594.supported := by
  norm_num [certifiedThreeSubtree1594, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1595 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219385964168) (32979687216))) (.leaf 512 .earlyPair (.coupled (219655645477) (32891356264)))) (.split (.leaf 512 .earlyPair (.coupled (219796641530) (32881095365))) (.leaf 256 .earlyPair (.coupled (220628468067) (32829390194))))
theorem certifiedThreeSubtree1595_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1595 ⟨180388626432, 188978561024, 223338299392, 231928233984⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1595_supported : certifiedThreeSubtree1595.supported := by
  norm_num [certifiedThreeSubtree1595, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1596 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.coupled (220307579793) (32860249632))) (.leaf 512 .earlyPair (.coupled (220706969657) (32756876228)))
theorem certifiedThreeSubtree1596_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1596 ⟨180388626432, 188978561024, 231928233984, 240518168576⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1596_supported : certifiedThreeSubtree1596.supported := by
  norm_num [certifiedThreeSubtree1596, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1597 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (218495114331) (33062064228))) (.leaf 256 .earlyPair (.coupled (219542030252) (33110137801)))) (.split (.leaf 256 .earlyPair (.coupled (219335254072) (33012313019))) (.leaf 256 .earlyPair (.coupled (219811425531) (33019972451))))
theorem certifiedThreeSubtree1597_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1597 ⟨188978561024, 193273528320, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1597_supported : certifiedThreeSubtree1597.supported := by
  norm_num [certifiedThreeSubtree1597, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1598 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.coupled (219461685549) (33000730838))) (.leaf 256 .earlyPair (.coupled (219932944640) (33006707508)))) (.leaf 512 .earlyPair (.coupled (219780615088) (32945385558)))
theorem certifiedThreeSubtree1598_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1598 ⟨193273528320, 197568495616, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1598_supported : certifiedThreeSubtree1598.supported := by
  norm_num [certifiedThreeSubtree1598, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1599 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219660416175) (32959140451))) (.leaf 512 .earlyPair (.coupled (219926194576) (32868507687)))) (.split (.leaf 512 .earlyPair (.coupled (220044556489) (32853660365))) (.leaf 512 .earlyPair (.coupled (220306490534) (32761680911))))
theorem certifiedThreeSubtree1599_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1599 ⟨188978561024, 197568495616, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1599_supported : certifiedThreeSubtree1599.supported := by
  norm_num [certifiedThreeSubtree1599, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1600 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (219889790646) (32929398211))) (.leaf 512 .earlyPair (.coupled (220151966930) (32836617671)))) (.split (.leaf 512 .earlyPair (.coupled (220248654318) (32817440991))) (.leaf 256 .earlyPair (.coupled (221074606268) (32759906059))))
theorem certifiedThreeSubtree1600_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1600 ⟨197568495616, 206158430208, 206158430208, 214748364800⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1600_supported : certifiedThreeSubtree1600.supported := by
  norm_num [certifiedThreeSubtree1600, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree1601 : ProposedSubdivision := .split (.split (.leaf 512 .earlyPair (.coupled (220412195419) (32743605410))) (.leaf 256 .earlyPair (.coupled (221237221210) (32686932845)))) (.leaf 512 .earlyPair (.coupled (221141410225) (32681671044)))
theorem certifiedThreeSubtree1601_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree1601 ⟨197568495616, 206158430208, 214748364800, 223338299392⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree1601_supported : certifiedThreeSubtree1601.supported := by
  norm_num [certifiedThreeSubtree1601, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
