import SubadditiveProphet.Refined.FiveCertificate.Checks8
import SubadditiveProphet.Refined.FiveCertificate.Checks9
import SubadditiveProphet.Refined.FiveBasicTransfer

namespace SubadditiveProphet.Refined.Five
open Budgets.Interval

private noncomputable def checkedFiveSplit0 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,false), (3,false), (0,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,false), (3,false), (0,false)] 1 checkedFiveShard1 checkedFiveShard2
private noncomputable def checkedFiveSplit1 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,false), (3,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,false), (3,false)] 0 checkedFiveSplit0 checkedFiveShard3
private noncomputable def checkedFiveSplit2 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,false)] 3 checkedFiveSplit1 checkedFiveShard4
private noncomputable def checkedFiveSplit3 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false), (0,false), (1,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false), (0,false), (1,true)] 2 checkedFiveShard6 checkedFiveShard7
private noncomputable def checkedFiveSplit4 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false), (0,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false), (0,false)] 1 checkedFiveShard5 checkedFiveSplit3
private noncomputable def checkedFiveSplit5 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false), (0,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false), (0,true)] 1 checkedFiveShard8 checkedFiveShard9
private noncomputable def checkedFiveSplit6 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true), (3,false)] 0 checkedFiveSplit4 checkedFiveSplit5
private noncomputable def checkedFiveSplit7 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false), (2,true)] 3 checkedFiveSplit6 checkedFiveShard10
private noncomputable def checkedFiveSplit8 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,false)] 2 checkedFiveSplit2 checkedFiveSplit7
private noncomputable def checkedFiveSplit9 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false), (1,false), (2,true), (3,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false), (1,false), (2,true), (3,true)] 0 checkedFiveShard13 checkedFiveShard14
private noncomputable def checkedFiveSplit10 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false), (1,false), (2,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false), (1,false), (2,true)] 3 checkedFiveShard12 checkedFiveSplit9
private noncomputable def checkedFiveSplit11 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false), (1,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false), (1,false)] 2 checkedFiveShard11 checkedFiveSplit10
private noncomputable def checkedFiveSplit12 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false), (0,false)] 1 checkedFiveSplit11 checkedFiveShard15
private noncomputable def checkedFiveSplit13 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false), (3,false)] 0 checkedFiveSplit12 checkedFiveShard16
private noncomputable def checkedFiveSplit14 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,false)] 3 checkedFiveSplit13 checkedFiveShard17
private noncomputable def checkedFiveSplit15 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,false), (1,false), (2,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,false), (1,false), (2,false)] 3 checkedFiveShard18 checkedFiveShard19
private noncomputable def checkedFiveSplit16 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,false), (1,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,false), (1,false)] 2 checkedFiveSplit15 checkedFiveShard20
private noncomputable def checkedFiveSplit17 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,false)] 1 checkedFiveSplit16 checkedFiveShard21
private noncomputable def checkedFiveSplit18 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,true), (1,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,true), (1,false)] 2 checkedFiveShard22 checkedFiveShard23
private noncomputable def checkedFiveSplit19 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false), (0,true)] 1 checkedFiveSplit18 checkedFiveShard24
private noncomputable def checkedFiveSplit20 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true), (3,false)] 0 checkedFiveSplit17 checkedFiveSplit19
private noncomputable def checkedFiveSplit21 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true), (2,true)] 3 checkedFiveSplit20 checkedFiveShard25
private noncomputable def checkedFiveSplit22 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false), (1,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false), (1,true)] 2 checkedFiveSplit14 checkedFiveSplit21
private noncomputable def checkedFiveSplit23 : AlgebraBranch [(0,false), (1,false), (2,true), (0,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,false)] 1 checkedFiveSplit8 checkedFiveSplit22
private noncomputable def checkedFiveSplit24 : AlgebraBranch [(0,false), (1,false), (2,true), (0,true), (1,false), (2,true), (3,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,true), (1,false), (2,true), (3,false)] 0 checkedFiveShard27 checkedFiveShard28
private noncomputable def checkedFiveSplit25 : AlgebraBranch [(0,false), (1,false), (2,true), (0,true), (1,false), (2,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,true), (1,false), (2,true)] 3 checkedFiveSplit24 checkedFiveShard29
private noncomputable def checkedFiveSplit26 : AlgebraBranch [(0,false), (1,false), (2,true), (0,true), (1,false)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,true), (1,false)] 2 checkedFiveShard26 checkedFiveSplit25
private noncomputable def checkedFiveSplit27 : AlgebraBranch [(0,false), (1,false), (2,true), (0,true), (1,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,true), (1,true)] 2 checkedFiveShard30 checkedFiveShard31
private noncomputable def checkedFiveSplit28 : AlgebraBranch [(0,false), (1,false), (2,true), (0,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true), (0,true)] 1 checkedFiveSplit26 checkedFiveSplit27
private noncomputable def checkedFiveSplit29 : AlgebraBranch [(0,false), (1,false), (2,true)] := AlgebraBranch.combine [(0,false), (1,false), (2,true)] 0 checkedFiveSplit23 checkedFiveSplit28
private noncomputable def checkedFiveSplit30 : AlgebraBranch [(0,false), (1,false)] := AlgebraBranch.combine [(0,false), (1,false)] 2 checkedFiveShard0 checkedFiveSplit29
private noncomputable def checkedFiveSplit31 : AlgebraBranch [(0,false)] := AlgebraBranch.combine [(0,false)] 1 checkedFiveSplit30 checkedFiveShard32
private noncomputable def checkedFiveSplit32 : AlgebraBranch [(0,true), (1,false), (2,true)] := AlgebraBranch.combine [(0,true), (1,false), (2,true)] 0 checkedFiveShard34 checkedFiveShard35
private noncomputable def checkedFiveSplit33 : AlgebraBranch [(0,true), (1,false)] := AlgebraBranch.combine [(0,true), (1,false)] 2 checkedFiveShard33 checkedFiveSplit32
private noncomputable def checkedFiveSplit34 : AlgebraBranch [(0,true)] := AlgebraBranch.combine [(0,true)] 1 checkedFiveSplit33 checkedFiveShard36
private noncomputable def checkedFiveSplit35 : AlgebraBranch [] := AlgebraBranch.combine [] 0 checkedFiveSplit31 checkedFiveSplit34

noncomputable def checkedFive : AlgebraBranch [] := checkedFiveSplit35

theorem five_small_scalar_bound : FiveSmallScalarBound := checkedFive.budget

end SubadditiveProphet.Refined.Five
