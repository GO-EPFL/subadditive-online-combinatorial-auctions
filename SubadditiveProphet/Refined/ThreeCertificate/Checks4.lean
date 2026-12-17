import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeCertificate.FusedChecker
import SubadditiveProphet.Refined.ThreeCertificate.GridCache

namespace SubadditiveProphet.Refined.ThreeScalarReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def certifiedThreeSubtree84 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (213963139791) (33340735816))) (.leaf 256 .bestConstant (.coupled (214558276781) (33390955166)))) (.leaf 512 .bestConstant (.coupled (214454564250) (33345172075)))) (.split (.split (.leaf 256 .bestConstant (.coupled (214637054610) (33320751759))) (.leaf 256 .bestConstant (.coupled (215218812485) (33366039000)))) (.leaf 512 .bestConstant (.coupled (215108796615) (33318273290))))
theorem certifiedThreeSubtree84_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree84 ⟨128849018880, 137438953472, 240518168576, 249108103168⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree84_supported : certifiedThreeSubtree84.supported := by
  norm_num [certifiedThreeSubtree84, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree85 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214779980837) (33280490590))) (.leaf 512 .bestConstant (.coupled (215101758953) (33214891558)))) (.split (.leaf 512 .bestConstant (.coupled (215426602558) (33250601583))) (.leaf 512 .bestConstant (.coupled (215740956904) (33182091293))))
theorem certifiedThreeSubtree85_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree85 ⟨128849018880, 137438953472, 249108103168, 257698037760⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree85_supported : certifiedThreeSubtree85.supported := by
  norm_num [certifiedThreeSubtree85, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree86 : ProposedSubdivision := .split (.split (.leaf 512 .bestConstant (.coupled (214069738344) (33192500359))) (.leaf 256 .bestConstant (.coupled (214967407481) (33180078542)))) (.split (.leaf 256 .bestConstant (.coupled (215327115698) (33223291268))) (.leaf 256 .bestConstant (.coupled (215648844594) (33158476916))))
theorem certifiedThreeSubtree86_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree86 ⟨120259084288, 128849018880, 257698037760, 266287972352⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree86_supported : certifiedThreeSubtree86.supported := by
  norm_num [certifiedThreeSubtree86, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree87 : ProposedSubdivision := .split (.leaf 512 .bestConstant (.coupled (215158684867) (33151893561))) (.leaf 512 .bestConstant (.coupled (215825915544) (33125044855)))
theorem certifiedThreeSubtree87_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree87 ⟨120259084288, 128849018880, 266287972352, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree87_supported : certifiedThreeSubtree87.supported := by
  norm_num [certifiedThreeSubtree87, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree88 : ProposedSubdivision := .split (.split (.split (.leaf 256 .bestConstant (.coupled (215986825675) (33195450873))) (.leaf 256 .bestConstant (.coupled (216301038726) (33127688310)))) (.leaf 512 .bestConstant (.coupled (216471073763) (33189245878)))) (.split (.leaf 512 .bestConstant (.coupled (216464823328) (33089363122))) (.leaf 512 .bestConstant (.coupled (217076841620) (33045379959))))
theorem certifiedThreeSubtree88_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree88 ⟨128849018880, 137438953472, 257698037760, 274877906944⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree88_supported : certifiedThreeSubtree88.supported := by
  norm_num [certifiedThreeSubtree88, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree89 : ProposedSubdivision := .split (.split (.leaf 64 .bestConstant (.separate (274902856116) (69077296644))) (.leaf 128 .bestConstant (.separate (276773032755) (69318022662)))) (.split (.leaf 128 .bestConstant (.separate (276850830792) (69568384325))) (.leaf 256 .bestConstant (.separate (279657579173) (70085977922))))
theorem certifiedThreeSubtree89_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree89 ⟨137438953472, 171798691840, 0, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree89_supported : certifiedThreeSubtree89.supported := by
  norm_num [certifiedThreeSubtree89, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree90 : ProposedSubdivision := .split (.split (.split (.leaf 64 .earlyPair (.separate (281325516967) (70149189071))) (.leaf 128 .earlyPair (.separate (280218949634) (69891743455)))) (.split (.leaf 128 .earlyPair (.separate (281565228186) (70041986690))) (.split (.leaf 64 .earlyPair (.separate (283154961297) (70567972368))) (.leaf 128 .earlyPair (.separate (281423606548) (69991505145)))))) (.split (.split (.leaf 128 .earlyPair (.coupled (212080779015) (69558569179))) (.split (.leaf 128 .earlyPair (.separate (280546870522) (70071829192))) (.leaf 128 .earlyPair (.separate (282177549900) (70368143406))))) (.split (.split (.leaf 128 .earlyPair (.separate (281827855719) (70194733447))) (.leaf 128 .earlyPair (.separate (283221807800) (70434070295)))) (.split (.leaf 256 .earlyPair (.separate (282038378739) (70247737181))) (.leaf 256 .earlyPair (.separate (283342342088) (70477708587))))))
theorem certifiedThreeSubtree90_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree90 ⟨171798691840, 206158430208, 0, 68719476736⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree90_supported : certifiedThreeSubtree90.supported := by
  norm_num [certifiedThreeSubtree90, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree91 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (278600450054) (69934750942))) (.leaf 128 .bestConstant (.separate (280810657014) (70509509264)))) (.split (.split (.leaf 64 .bestConstant (.separate (282078914343) (70673000250))) (.leaf 128 .bestConstant (.separate (280770260537) (70203602102)))) (.split (.leaf 128 .bestConstant (.separate (280933336137) (70389664478))) (.leaf 128 .earlyPair (.separate (282706976461) (70734458889)))))
theorem certifiedThreeSubtree91_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree91 ⟨137438953472, 171798691840, 68719476736, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree91_supported : certifiedThreeSubtree91.supported := by
  norm_num [certifiedThreeSubtree91, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree92 : ProposedSubdivision := .split (.split (.leaf 128 .bestConstant (.separate (278971302874) (70083876177))) (.leaf 128 .bestConstant (.separate (281033978587) (70546285960)))) (.split (.leaf 128 .bestConstant (.separate (281069843637) (70658313092))) (.leaf 256 .bestConstant (.separate (281416239270) (70652756473))))
theorem certifiedThreeSubtree92_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree92 ⟨137438953472, 154618822656, 103079215104, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree92_supported : certifiedThreeSubtree92.supported := by
  norm_num [certifiedThreeSubtree92, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree93 : ProposedSubdivision := .split (.split (.leaf 256 .bestConstant (.separate (281297470023) (70507381655))) (.split (.leaf 128 .earlyPair (.separate (283314685907) (70854606261))) (.leaf 256 .earlyPair (.separate (282638270341) (70695092475))))) (.split (.split (.leaf 256 .bestConstant (.separate (281918735520) (70608884931))) (.leaf 256 .bestConstant (.separate (282832647354) (70861167267)))) (.split (.split (.leaf 128 .earlyPair (.separate (283358534436) (70928226185))) (.leaf 256 .earlyPair (.separate (282550608292) (70645409021)))) (.split (.leaf 256 .earlyPair (.separate (282664870054) (70741968459))) (.leaf 256 .earlyPair (.separate (283414767842) (70893927413))))))
theorem certifiedThreeSubtree93_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree93 ⟨154618822656, 171798691840, 103079215104, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree93_supported : certifiedThreeSubtree93.supported := by
  norm_num [certifiedThreeSubtree93, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree94 : ProposedSubdivision := .split (.split (.leaf 128 .earlyPair (.separate (282471155094) (70581781553))) (.leaf 256 .earlyPair (.separate (282402016668) (70440260900)))) (.split (.leaf 256 .earlyPair (.separate (282709928410) (70637526800))) (.split (.leaf 256 .earlyPair (.separate (282951108301) (70527764875))) (.leaf 256 .earlyPair (.separate (283807716487) (70759581344)))))
theorem certifiedThreeSubtree94_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree94 ⟨171798691840, 188978561024, 68719476736, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree94_supported : certifiedThreeSubtree94.supported := by
  norm_num [certifiedThreeSubtree94, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree95 : ProposedSubdivision := .split (.split (.leaf 128 .earlyPair (.separate (284172173172) (70731072402))) (.leaf 256 .earlyPair (.separate (283433645267) (70553571550)))) (.split (.leaf 256 .earlyPair (.separate (283836501501) (70557456195))) (.split (.leaf 128 .earlyPair (.separate (284622509550) (70794051080))) (.leaf 256 .earlyPair (.separate (283615882769) (70491721496)))))
theorem certifiedThreeSubtree95_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree95 ⟨188978561024, 206158430208, 68719476736, 85899345920⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree95_supported : certifiedThreeSubtree95.supported := by
  norm_num [certifiedThreeSubtree95, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree96 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (284267285469) (70774289915))) (.split (.leaf 256 .earlyPair (.separate (283452216661) (70601107200))) (.leaf 256 .earlyPair (.separate (284064450750) (70729479760))))) (.split (.split (.leaf 256 .earlyPair (.separate (283846810061) (70606416088))) (.leaf 256 .earlyPair (.separate (284411131110) (70704952700)))) (.split (.leaf 256 .earlyPair (.separate (284643061606) (70820807132))) (.leaf 512 .earlyPair (.separate (284399181002) (70713897896)))))
theorem certifiedThreeSubtree96_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree96 ⟨188978561024, 206158430208, 85899345920, 103079215104⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree96_supported : certifiedThreeSubtree96.supported := by
  norm_num [certifiedThreeSubtree96, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree97 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (283266231551) (70738883828))) (.split (.leaf 128 .earlyPair (.separate (284004256570) (70975082825))) (.leaf 256 .earlyPair (.separate (283138321334) (70689196511))))) (.split (.leaf 512 .earlyPair (.separate (283854931959) (70789418049))) (.split (.leaf 256 .earlyPair (.separate (283816894157) (70826682546))) (.leaf 512 .earlyPair (.separate (283670194314) (70738883194)))))
theorem certifiedThreeSubtree97_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree97 ⟨171798691840, 188978561024, 103079215104, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree97_supported : certifiedThreeSubtree97.supported := by
  norm_num [certifiedThreeSubtree97, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree98 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (283283806989) (70804324985))) (.leaf 256 .earlyPair (.separate (283978249733) (70921212284)))) (.split (.leaf 512 .earlyPair (.separate (283338124052) (70824009287))) (.leaf 512 .earlyPair (.separate (284011978767) (70948271580))))
theorem certifiedThreeSubtree98_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree98 ⟨171798691840, 180388626432, 120259084288, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree98_supported : certifiedThreeSubtree98.supported := by
  norm_num [certifiedThreeSubtree98, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree99 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (283848105379) (70845234995))) (.split (.leaf 256 .earlyPair (.separate (284693361483) (70982245264))) (.leaf 512 .earlyPair (.separate (284303555817) (70889705193))))
theorem certifiedThreeSubtree99_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree99 ⟨180388626432, 188978561024, 120259084288, 128849018880⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree99_supported : certifiedThreeSubtree99.supported := by
  norm_num [certifiedThreeSubtree99, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree100 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284084753805) (70881936666))) (.leaf 512 .earlyPair (.separate (284483372635) (70995678863)))
theorem certifiedThreeSubtree100_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree100 ⟨180388626432, 184683593728, 128849018880, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree100_supported : certifiedThreeSubtree100.supported := by
  norm_num [certifiedThreeSubtree100, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree101 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284697262881) (71001791142))) (.split (.leaf 512 .earlyPair (.separate (284285416967) (70910036791))) (.leaf 512 .earlyPair (.separate (284581117709) (70962317310))))
theorem certifiedThreeSubtree101_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree101 ⟨184683593728, 188978561024, 128849018880, 137438953472⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree101_supported : certifiedThreeSubtree101.supported := by
  norm_num [certifiedThreeSubtree101, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree102 : ProposedSubdivision := .split (.leaf 256 .earlyPair (.separate (284268633848) (70824208488))) (.leaf 512 .earlyPair (.separate (284072048025) (70728174975)))
theorem certifiedThreeSubtree102_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree102 ⟨188978561024, 197568495616, 103079215104, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree102_supported : certifiedThreeSubtree102.supported := by
  norm_num [certifiedThreeSubtree102, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree103 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284278492741) (70845287101))) (.leaf 1024 .earlyPair (.separate (284460000278) (70842211773)))
theorem certifiedThreeSubtree103_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree103 ⟨188978561024, 197568495616, 111669149696, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree103_supported : certifiedThreeSubtree103.supported := by
  norm_num [certifiedThreeSubtree103, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree104 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284633162055) (70830512377))) (.leaf 1024 .earlyPair (.separate (284769001813) (70813427124)))
theorem certifiedThreeSubtree104_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree104 ⟨197568495616, 206158430208, 103079215104, 111669149696⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree104_supported : certifiedThreeSubtree104.supported := by
  norm_num [certifiedThreeSubtree104, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree105 : ProposedSubdivision := .split (.leaf 512 .earlyPair (.separate (284846644014) (70863625409))) (.split (.leaf 256 .earlyPair (.separate (285232399252) (70984583723))) (.leaf 512 .earlyPair (.separate (284709852201) (70826252082))))
theorem certifiedThreeSubtree105_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree105 ⟨197568495616, 201863462912, 111669149696, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree105_supported : certifiedThreeSubtree105.supported := by
  norm_num [certifiedThreeSubtree105, ProposedSubdivision.supported, MeshSupported]

def certifiedThreeSubtree106 : ProposedSubdivision := .split (.split (.leaf 256 .earlyPair (.separate (285380458480) (70976823244))) (.leaf 512 .earlyPair (.separate (284846593754) (70804306713)))) (.split (.leaf 512 .earlyPair (.separate (284968040578) (70873126025))) (.leaf 512 .earlyPair (.separate (285218907626) (70909500265))))
theorem certifiedThreeSubtree106_checked : FusedChecker.checks GridCache.grid certifiedThreeSubtree106 ⟨201863462912, 206158430208, 111669149696, 120259084288⟩ = true := by
  decide +kernel
theorem certifiedThreeSubtree106_supported : certifiedThreeSubtree106.supported := by
  norm_num [certifiedThreeSubtree106, ProposedSubdivision.supported, MeshSupported]


end SubadditiveProphet.Refined.ThreeScalarReplay
