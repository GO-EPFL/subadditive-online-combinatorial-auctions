import SubadditiveProphet.Budgets.Grid

/-! Cache of the grid endpoints occurring in the five-record certificate.
Every cached integer interval is checked against the grid Taylor evaluator. -/
namespace SubadditiveProphet.Budgets.Interval.Grid

private inductive ExpCache where
  | empty
  | node (key : ℤ) (entry : Grid) (left right : ExpCache)

private def ExpCache.valid : ExpCache → Bool
  | .empty => true
  | .node key value left right => decide (value = expAt key) && left.valid && right.valid

private def ExpCache.lookup (z : ℤ) : ExpCache → Grid
  | .empty => expAt z
  | .node key value left right =>
    if z < key then left.lookup z
    else if key < z then right.lookup z
    else value

private theorem ExpCache.lookup_sound (z : ℤ) (C : ExpCache) :
    C.valid = true → C.lookup z = expAt z := by
  induction C with
  | empty => intro _; rfl
  | node key value left right hl hr =>
    intro hv
    simp only [ExpCache.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    unfold ExpCache.lookup
    split_ifs with l r
    · exact hl hv.1.2
    · exact hr hv.2
    · have h : z = key := le_antisymm (le_of_not_gt r) (le_of_not_gt l)
      simpa [h] using hv.1.1

private def fiveCache : ExpCache :=
  .node (0) ⟨999999000,1000001000⟩
  (.node (-112500000) ⟨893596343,893598350⟩
    (.node (-234375000) ⟨791064107,791066115⟩
      (.node (-359375000) ⟨698111505,698113513⟩
        (.node (-500000000) ⟨606529655,606531662⟩
          (.node (-750000000) ⟨472365535,472367542⟩
            (.node (-1000000000) ⟨367878185,367880192⟩
              (.empty)
              (.empty))
            (.node (-625000000) ⟨535260422,535262429⟩
              (.empty)
              (.empty)))
          (.node (-406250000) ⟨666142608,666144616⟩
            (.node (-437500000) ⟨645647523,645649531⟩
              (.empty)
              (.empty))
            (.node (-375000000) ⟨687288275,687290282⟩
              (.empty)
              (.empty))))
        (.node (-296875000) ⟨743135893,743137901⟩
          (.node (-328125000) ⟨720271975,720273983⟩
            (.node (-343750000) ⟨709105178,709107186⟩
              (.empty)
              (.empty))
            (.node (-312500000) ⟨731614625,731616632⟩
              (.empty)
              (.empty)))
          (.node (-265625000) ⟨766725591,766727599⟩
            (.node (-281250000) ⟨754838598,754840606⟩
              (.empty)
              (.empty))
            (.node (-250000000) ⟨778799779,778801786⟩
              (.empty)
              (.empty)))))
      (.node (-156250000) ⟨855344324,855346332⟩
        (.node (-187500000) ⟨829028115,829030122⟩
          (.node (-203125000) ⟨816175209,816177218⟩
            (.node (-218750000) ⟨803521570,803523578⟩
              (.empty)
              (.empty))
            (.node (-200000000) ⟨818729749,818731756⟩
              (.empty)
              (.empty)))
          (.node (-171875000) ⟨842083423,842085432⟩
            (.node (-175000000) ⟨839456017,839458024⟩
              (.empty)
              (.empty))
            (.node (-162500000) ⟨850015086,850017093⟩
              (.empty)
              (.empty))))
        (.node (-137500000) ⟨871533346,871535353⟩
          (.node (-143750000) ⟨866103243,866105251⟩
            (.node (-150000000) ⟨860706973,860708979⟩
              (.empty)
              (.empty))
            (.node (-140625000) ⟨868814052,868816060⟩
              (.empty)
              (.empty)))
          (.node (-125000000) ⟨882495899,882497906⟩
            (.node (-131250000) ⟨876997493,876999501⟩
              (.empty)
              (.empty))
            (.node (-118750000) ⟨888028776,888030784⟩
              (.empty)
              (.empty))))))
    (.node (-50000000) ⟨951228421,951230428⟩
      (.node (-75000000) ⟨927742483,927744490⟩
        (.node (-93750000) ⟨910509356,910511364⟩
          (.node (-106250000) ⟨899198816,899200825⟩
            (.node (-109375000) ⟨896393202,896395210⟩
              (.empty)
              (.empty))
            (.node (-100000000) ⟨904836414,904838421⟩
              (.empty)
              (.empty)))
          (.node (-81250000) ⟨921962167,921964175⟩
            (.node (-87500000) ⟨916217868,916219875⟩
              (.empty)
              (.empty))
            (.node (-78125000) ⟨924847809,924849817⟩
              (.empty)
              (.empty))))
        (.node (-62500000) ⟨939412059,939414066⟩
          (.node (-68750000) ⟨933559037,933561045⟩
            (.node (-71875000) ⟨930646215,930648223⟩
              (.empty)
              (.empty))
            (.node (-65625000) ⟨936480975,936482983⟩
              (.empty)
              (.empty)))
          (.node (-56250000) ⟨945301777,945303785⟩
            (.node (-59375000) ⟨942352316,942354324⟩
              (.empty)
              (.empty))
            (.node (-53125000) ⟨948260468,948262476⟩
              (.empty)
              (.empty)))))
      (.node (-25000000) ⟨975308908,975310915⟩
        (.node (-37500000) ⟨963193414,963195421⟩
          (.node (-43750000) ⟨957192222,957194230⟩
            (.node (-46875000) ⟨954205662,954207670⟩
              (.empty)
              (.empty))
            (.node (-40625000) ⟨960188130,960190138⟩
              (.empty)
              (.empty)))
          (.node (-31250000) ⟨969232230,969234238⟩
            (.node (-34375000) ⟨966208105,966210113⟩
              (.empty)
              (.empty))
            (.node (-28125000) ⟨972265822,972267830⟩
              (.empty)
              (.empty))))
        (.node (-12500000) ⟨987576797,987578804⟩
          (.node (-18750000) ⟨981423684,981425692⟩
            (.node (-21875000) ⟨978361518,978363526⟩
              (.empty)
              (.empty))
            (.node (-15625000) ⟨984495433,984497441⟩
              (.empty)
              (.empty)))
          (.node (-6250000) ⟨993768487,993770495⟩
            (.node (-9375000) ⟨990667804,990669812⟩
              (.empty)
              (.empty))
            (.node (-3125000) ⟨996878873,996880881⟩
              (.empty)
              (.empty)))))))
  (.node (300000000) ⟨1349857806,1349859810⟩
    (.node (131250000) ⟨1140251807,1140253815⟩
      (.node (65625000) ⟨1067825205,1067827213⟩
        (.node (37500000) ⟨1038210996,1038213003⟩
          (.node (18750000) ⟨1018925884,1018927892⟩
            (.node (9375000) ⟨1009418082,1009420090⟩
              (.empty)
              (.empty))
            (.node (28125000) ⟨1028523240,1028525248⟩
              (.empty)
              (.empty)))
          (.node (56250000) ⟨1057861115,1057863123⟩
            (.node (46875000) ⟨1047990000,1047992008⟩
              (.empty)
              (.empty))
            (.node (62500000) ⟨1064493457,1064495464⟩
              (.empty)
              (.empty))))
        (.node (103125000) ⟨1108628977,1108630985⟩
          (.node (84375000) ⟨1088035828,1088037836⟩
            (.node (75000000) ⟨1077883149,1077885156⟩
              (.empty)
              (.empty))
            (.node (93750000) ⟨1098284138,1098286146⟩
              (.empty)
              (.empty)))
          (.node (121875000) ⟨1129611889,1129613897⟩
            (.node (112500000) ⟨1119071255,1119073262⟩
              (.empty)
              (.empty))
            (.node (125000000) ⟨1133147451,1133149458⟩
              (.empty)
              (.empty)))))
      (.node (196875000) ⟨1217590828,1217592836⟩
        (.node (159375000) ⟨1172776652,1172778660⟩
          (.node (150000000) ⟨1161833240,1161835246⟩
            (.node (140625000) ⟨1150991942,1150993950⟩
              (.empty)
              (.empty))
            (.node (156250000) ⟨1169117444,1169119452⟩
              (.empty)
              (.empty)))
          (.node (178125000) ⟨1194973681,1194975689⟩
            (.node (168750000) ⟨1183823144,1183825152⟩
              (.empty)
              (.empty))
            (.node (187500000) ⟨1206229247,1206231254⟩
              (.empty)
              (.empty))))
        (.node (225000000) ⟨1252321714,1252323721⟩
          (.node (215625000) ⟨1240636051,1240638059⟩
            (.node (206250000) ⟨1229059428,1229061436⟩
              (.empty)
              (.empty))
            (.node (218750000) ⟨1244519106,1244521114⟩
              (.empty)
              (.empty)))
          (.node (250000000) ⟨1284024415,1284026422⟩
            (.node (243750000) ⟨1276024282,1276026290⟩
              (.empty)
              (.empty))
            (.node (262500000) ⟨1300175466,1300177473⟩
              (.empty)
              (.empty))))))
    (.node (765625000) ⟨2150336893,2150338901⟩
      (.node (625000000) ⟨1868244952,1868246959⟩
        (.node (500000000) ⟨1648720267,1648722274⟩
          (.node (375000000) ⟨1454990411,1454992418⟩
            (.node (312500000) ⟨1366836939,1366838946⟩
              (.empty)
              (.empty))
            (.node (450000000) ⟨1568311182,1568313189⟩
              (.empty)
              (.empty)))
          (.node (593750000) ⟨1810765067,1810767076⟩
            (.node (562500000) ⟨1755053652,1755055659⟩
              (.empty)
              (.empty))
            (.node (600000000) ⟨1822117797,1822119800⟩
              (.empty)
              (.empty))))
        (.node (703125000) ⟨2020054514,2020056522⟩
          (.node (671875000) ⟨1957903942,1957905951⟩
            (.node (656250000) ⟨1927549442,1927551450⟩
              (.empty)
              (.empty))
            (.node (687500000) ⟨1988736459,1988738466⟩
              (.empty)
              (.empty)))
          (.node (734375000) ⟨2084177956,2084179964⟩
            (.node (718750000) ⟨2051865760,2051867769⟩
              (.empty)
              (.empty))
            (.node (750000000) ⟨2116998995,2117001002⟩
              (.empty)
              (.empty)))))
      (.node (890625000) ⟨2436650984,2436652994⟩
        (.node (828125000) ⟨2289021746,2289023754⟩
          (.node (796875000) ⟨2218595934,2218597942⟩
            (.node (781250000) ⟨2184199781,2184201789⟩
              (.empty)
              (.empty))
            (.node (812500000) ⟨2253533746,2253535753⟩
              (.empty)
              (.empty)))
          (.node (859375000) ⟨2361683109,2361685119⟩
            (.node (843750000) ⟨2325068600,2325070611⟩
              (.empty)
              (.empty))
            (.node (875000000) ⟨2398874209,2398876219⟩
              (.empty)
              (.empty))))
        (.node (953125000) ⟨2593801449,2593803459⟩
          (.node (921875000) ⟨2513998585,2514000593⟩
            (.node (906250000) ⟨2475022652,2475024665⟩
              (.empty)
              (.empty))
            (.node (937500000) ⟨2553588297,2553590304⟩
              (.empty)
              (.empty)))
          (.node (984375000) ⟨2676137513,2676139522⟩
            (.node (968750000) ⟨2634647865,2634649873⟩
              (.empty)
              (.empty))
            (.node (1000000000) ⟨2718280521,2718282528⟩
              (.empty)
              (.empty)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem fiveCache_valid : fiveCache.valid = true := by decide +kernel

def cachedExp (I : Grid) : Grid :=
  ⟨(fiveCache.lookup I.lo).lo,(fiveCache.lookup I.hi).hi⟩

theorem cachedExp_eq (I : Grid) : I.cachedExp = I.exp := by
  unfold cachedExp exp
  rw [ExpCache.lookup_sound I.lo fiveCache fiveCache_valid,
    ExpCache.lookup_sound I.hi fiveCache fiveCache_valid]

theorem Contains.cachedExp {I : Grid} {x : ℝ} (h : I.Contains x)
    (hl : |I.lo| ≤ unit) (hh : |I.hi| ≤ unit) : I.cachedExp.Contains (Real.exp x) := by
  rw [cachedExp_eq]
  exact h.exp hl hh

end SubadditiveProphet.Budgets.Interval.Grid
