import SubadditiveProphet.Budgets.Interval

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open SubadditiveProphet.Budgets.Interval Finset
open scoped BigOperators

def bins : ℕ := 96
def scale : ℕ := 10^12

def lowerUnits : List ℕ :=
  [ 477838269923, 472886622549, 467986287121, 463136731914, 458337430714, 453587862757,
    448887512678, 444235870452, 439632431339, 435076695829, 430568169589, 426106363407,
    421690793144, 417320979673, 412996448836, 408716731387, 404481362943, 400289883933,
    396141839547, 392036779691, 387974258932, 383953836456, 379975076013, 376037545878,
    372140818798, 368284471945, 364468086876, 360691249484, 356953549951, 353254582707,
    266357292483, 263597138115, 260865586126, 258162340120, 255487106774, 252839595804,
    250219519934, 247626594866, 245060539245, 242521074635, 240007925484, 237520819095,
    235059485597, 232623657917, 230213071747, 227827465520, 225466580378, 223130160148,
    220817951308, 218529702966, 216265166829, 214024097177, 211806250835, 209611387151,
    207439267963, 205289657579, 203162322751, 201057032645, 198973558820, 196911675204,
    194871158065, 192851785991, 190853339864, 188875602837, 186918360310, 184981399907,
    183064511451, 181167486946, 179290120550, 177432208552, 175593549355, 173773943450,
    171973193395, 170191103795, 168427481278, 166682134477, 164954874010, 163245512453,
    161553864329, 159879746079, 158222976049, 156583374466, 154960763420, 153354966844,
    151765810499, 150193121946, 148636730538, 147096467392, 145572165380, 144063659101,
    142570784871, 141093380701, 139631286281, 138184342962, 136752393740, 135335283236 ]

def rowCount : List ℕ :=
  [ 4644, 4578, 4507, 4430, 4356, 4268, 4190, 4094, 4002, 3908, 3806, 3704,
    3598, 3494, 3382, 3274, 3160, 3044, 2928, 2816, 2700, 2584, 2462, 2352,
    2252, 2150, 2066, 1978, 1892, 1818, 880, 874, 861, 847, 840, 834,
    822, 817, 809, 797, 792, 780, 770, 764, 751, 743, 731, 720,
    712, 698, 692, 677, 669, 655, 644, 632, 620, 608, 597, 585,
    573, 561, 550, 536, 530, 514, 504, 489, 479, 465, 453, 440,
    428, 420, 402, 394, 381, 369, 361, 347, 337, 330, 314, 308,
    298, 288, 282, 271, 263, 259, 247, 239, 235, 224, 218, 214 ]

def rowWeight : List ℕ :=
  [ 608013026351906, 585177773915770, 562926122571619, 541255543263312, 520171542900724, 499687116975242,
    479809712820496, 460548732369374, 441911239563272, 423897756418490, 406514808958832, 389762835270984,
    373640037316208, 358145216568014, 343276583717078, 329032841575342, 315408812636976, 302398830654000,
    289997133638420, 278200228547252, 266998124915582, 256386931070342, 246351327047458, 236865852622762,
    227891892652626, 219399983931900, 211359139532256, 203739762547654, 196512704718178, 189654973829108,
    82678427944942, 80259716475768, 77899193748102, 75588600575036, 73324065059724, 71113389755658,
    68941788048314, 66811487169908, 64730914951349, 62688340391231, 60689916082470, 58739010760854,
    56825970580306, 54960453468588, 53135611818231, 51352470793076, 49615688229532, 47917379723690,
    46263801125834, 44650372463860, 43077673194190, 41548145964695, 40054900321103, 38607590123445,
    37193443627348, 35825398489938, 34488912926628, 33197818755372, 31937345985158, 30721211166466,
    29534951038847, 28391008346183, 27277564046662, 26203828895130, 25161465526888, 24155349796120,
    23181862548036, 22241146802650, 21334152593446, 20456389948924, 19614117595481, 18796892658822,
    18016778026450, 17261804365612, 16536944751890, 15843508134982, 15172276301422, 14534040712567,
    13917250266229, 13325409818315, 12759956208475, 12212526403662, 11690681415844, 11190213341992,
    10705472318778, 10245084583598, 9802094894922, 9373292138526, 8967478890332, 8575181538819,
    8196820180143, 7838926043849, 7492357055799, 7157729020666, 6842443333868, 6537062626022 ]

def totalCount : ℕ := rowCount.sum
def totalWeight : ℕ := rowWeight.sum

def rLo : ℚ := 0.36787944117144232159
def rHi : ℚ := 0.36787944117144232160
def stretchUpper : ℚ := 1.10517091807564762482
def lateBreakpointUpper : ℚ := 0.26914634923663000

private theorem bounds_r : (Box.mk rLo rHi).Contains SubadditiveProphet.r := by
  have h := Box.contains_expPoint (-1) 24 (by decide) (by norm_num)
  simpa only [SubadditiveProphet.r, Rat.cast_neg, Rat.cast_one] using
    h.weaken (J := Box.mk rLo rHi) (by decide +kernel) (by decide +kernel)

theorem r_lower : (rLo : ℝ) ≤ SubadditiveProphet.r := bounds_r.1
theorem r_upper : SubadditiveProphet.r ≤ (rHi : ℝ) := bounds_r.2

theorem stretch_upper : Real.exp (1/10) ≤ (stretchUpper : ℝ) := by
  have h := Box.contains_expPoint (1/10) 21 (by decide) (by norm_num)
  have h' := h.weaken (J := Box.mk (1:ℚ) stretchUpper) (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h'.2

theorem late_breakpoint_upper :
    SubadditiveProphet.r * Real.exp (-(5/16)) ≤ (lateBreakpointUpper : ℝ) := by
  have h := bounds_r.mul (Box.contains_expPoint (-(5/16)) 21 (by decide) (by norm_num))
  have h' := h.weaken (J := Box.mk 0 lateBreakpointUpper) (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using h'.2


/-- Lower bounds at right endpoints, in units of the integer certificate. -/
def units (n : ℕ) : ℕ := lowerUnits[n]?.getD 0

def earlyFactor (n : ℕ) : ℚ := if n < 30 then 21/16 else 1

def endpointBound (n : ℕ) : ℚ := (units n : ℚ)/scale

private def endpointCheck (n : ℕ) : Bool :=
  decide (endpointBound n ≤ earlyFactor n * rLo *
    (Box.expPoint (-((n+1:ℕ):ℚ)/96) 24).lo ∧ 0 ≤ (Box.expPoint (-((n+1:ℕ):ℚ)/96) 24).lo)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem endpoint_certificate : ((List.range bins).all endpointCheck) = true := by decide +kernel

theorem endpoint_lower {n : ℕ} (hn : n < bins) :
    (endpointBound n : ℝ) ≤ (earlyFactor n : ℝ) * SubadditiveProphet.r * Real.exp (-((n+1:ℕ):ℝ)/96) := by
  have check := of_decide_eq_true
    (List.all_eq_true.mp endpoint_certificate n (List.mem_range.mpr hn))
  have hc : endpointBound n ≤ earlyFactor n*rLo*(Box.expPoint (-((n+1:ℕ):ℚ)/96) 24).lo ∧
      0 ≤ (Box.expPoint (-((n+1:ℕ):ℚ)/96) 24).lo := check
  have harg : |(-((n+1:ℕ):ℚ)/96)| ≤ 1 := by
    have hn' : (n:ℚ) ≤ 95 := by unfold bins at hn; exact_mod_cast (show n ≤ 95 by omega)
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))]
    push_cast
    linarith
  have hB := (Box.contains_expPoint (-((n+1:ℕ):ℚ)/96) 24 (by decide) harg).1
  have hf : 0 ≤ (earlyFactor n : ℝ) := by
    unfold earlyFactor
    split_ifs <;> push_cast <;> norm_num
  have hcast := (Rat.cast_le (K := ℝ)).mpr hc.1
  push_cast at hcast hB ⊢
  calc
    _ ≤ _ := hcast
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left r_lower hf) hB
      (by exact_mod_cast hc.2) (mul_nonneg hf (Real.exp_pos _).le)

theorem bin_lower {n : ℕ} (hn : n < bins) {s : ℝ} (hs : s ≤ ((n+1:ℕ):ℝ)/96) :
    (endpointBound n : ℝ) ≤ (earlyFactor n : ℝ) * SubadditiveProphet.r * Real.exp (-s) := by
  have hf : 0 ≤ (earlyFactor n : ℝ) := by
    unfold earlyFactor
    split_ifs <;> push_cast <;> norm_num
  exact (endpoint_lower hn).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hs])) (mul_nonneg hf (Real.exp_pos _).le))

def included (a b c : ℕ) : Bool := decide (scale < a + b + c)
def excess (a b c : ℕ) : ℕ := a+b+c-scale

/-- Accumulate a pair section. The last coordinate traverses a decreasing
list, so the first nonpositive cell ends the section. -/
def pairStats (a b : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | c :: cs =>
      if included a b c then
        let tail := pairStats a b cs
        (tail.1+1,tail.2+excess a b c)
      else (0,0)

def sectionStats (a : ℕ) : ℕ × ℕ :=
  (lowerUnits.map fun b => pairStats a b lowerUnits).foldl
    (fun acc p => (acc.1+p.1,acc.2+p.2)) (0,0)

def sectionCheck (i : ℕ) : Bool :=
  decide (sectionStats (units i) = (rowCount[i]?.getD 0,rowWeight[i]?.getD 0))

end SubadditiveProphet.Refined.ThreeDateCertificate
