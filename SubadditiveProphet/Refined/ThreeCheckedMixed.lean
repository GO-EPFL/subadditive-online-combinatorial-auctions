import SubadditiveProphet.Refined.ThreeActualOverlap
import SubadditiveProphet.Refined.ThreeActualMixedMember
import SubadditiveProphet.Refined.ThreeActualTwoRivals
import SubadditiveProphet.Refined.ThreeCheckedStageProfile
import SubadditiveProphet.Refined.ThreeScalarShared
import SubadditiveProphet.Refined.ThreeReturnRates

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction ThreeScalarReplay
open SubadditiveProphet.Budgets.ThreeInventory (rivals commonDates pairDates commonFraction pairOnlyFraction)

variable {n m q k : ℕ}
private abbrev scaled (a : ℤ) : ℝ := (ThreeDyadic.value a:ℚ)

private theorem shape_eq_paired (W : Fin 3 → Construction.Path k q) (i : Fin k) (s : Fin 3)
    (h : i ∈ singletonDates W s) : dateShape W i = .paired s (mem_singletonDates.mp h) := by
  have hp := mem_singletonDates.mp h
  cases hh : dateShape W i with
  | clean hC => exact ((by decide : ∀ s : Fin 3, (rivals s).1 ≠ (rivals s).2) s (hC hp.shared)).elim
  | unanimous hU => exact (hp.distinct (hU s (rivals s).1)).elim
  | paired t ht =>
    have he : t = s := by
      by_contra hn
      exact (disjoint_left.mp (singletonDates_disjoint W hn)) (mem_singletonDates.mpr ht) h
    subst t
    rfl

private theorem member_other_prefix (W : Fin 3 → Construction.Path k q) (i : Fin k)
    (s j : Fin 3) (hjs : j ≠ s) :
    overlapLength (W j) (W s) (Iio i) = normalizedPrefix (commonDates W) i + recordPairPrefix W (mate s j) i := by
  fin_cases s <;> fin_cases j <;> try (exact (hjs rfl).elim)
  · exact (own_pair_prefix_partition W 1 i).1
  · exact (own_pair_prefix_partition W 2 i).1
  · exact (own_pair_prefix_partition W 0 i).1
  · exact (own_pair_prefix_partition W 2 i).2
  · exact (own_pair_prefix_partition W 0 i).2
  · exact (own_pair_prefix_partition W 1 i).2

private theorem member_diff {W : Fin 3 → Construction.Path k q} {i : Fin k} {s j : Fin 3}
    (hp : PairAt W i s) (hjs : j ≠ s) : W s i ≠ W j i := by
  rcases mate_pair s j hjs with ⟨hj,_⟩ | ⟨hj,_⟩
  · simpa only [hj] using hp.distinct
  · rw [hj,← hp.shared]
    exact hp.distinct

private theorem mixed_merit_bound {bin : Bin} {V a b x y : ℝ} {c : Conditions}
    (hBin : BinEnclosure bin V a b) (hC : SharedEnclosure c x y) :
    scaled (mixedMerit c bin) ≤ 2*(b*(2-b))*r^3*Real.exp x-r^3*Real.exp (2*x+y) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (ThreeDyadic.value_mul_le bin.h c.merit)
  push_cast at h
  have h0 := mul_le_mul_of_nonneg_left hC.singleMerit hBin.hNonneg
  have hPos : 0 ≤ r^3*Real.exp x := mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_right hBin.hLo hPos
  have he : scaled (mixedMerit c bin) = 2*scaled (ThreeDyadic.mul bin.h c.merit)-scaled c.fHi := by
    unfold mixedMerit scaled ThreeDyadic.value
    push_cast
    ring
  rw [he]
  nlinarith only [h,h0,h1,hC.jointFee]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
/-- At a mixed date the singleton uses its ordinary two-rival piece. The
shared members' early extensions earn the checked gain after one joint fee. -/
theorem uniform_checked_mixed_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (n m q : ℕ), n*m=k → 16∣n → (n:ℤ)∣ThreeDyadic.unit →
        ∀ (B : Bounds) (policy : ThreeScalarReplay.Policy) (R : Fin 3 → RegularRecord (n*m) q)
          (F : Finset (Fin (n*m))) (i : Fin (n*m)) (s : Fin 3),
          (makeGrid n).valid=true →
          0 ≤ B.x0 → 0 ≤ B.y0 → B.x1 ≤ ThreeDyadic.unit → B.y1 ≤ ThreeDyadic.unit →
          let W (j : Fin 3) := (R j).val.witness
          let x := dateLength (commonDates W)
          let y := dateLength (pairDates W)
          let c := conditions B (makeGrid n)
          let stage : StageProfile (n*m) := checkedStageProfile B policy
          let plan := planOfRectangle B policy W F
          let L := (F.card:ℝ)/((n*m:ℕ):ℝ)
          B.has x y → i ∈ singletonDates W s → F ⊆ univ \ overlapDates W →
          L ≤ scaled c.eligible → scaled c.eligible-1/((n*m:ℕ):ℝ) < L →
          3*stage.nominal i-stageDeficit (commonDates W) (singletonDates W) stage i-e k ≤
            (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i := by
  classical
  obtain ⟨eS,heS,hS⟩ := uniform_selected_two_rival_rebate
  obtain ⟨eP,heP,hP⟩ := uniform_mixed_member_rebate
  let err (k : ℕ) := eS k+2*eP k+2/(k:ℝ)
  have hKlim : Tendsto (fun k : ℕ => (2:ℝ)/k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine ⟨err,by simpa [err] using (heS.add (heP.const_mul (2:ℝ))).add hKlim,?_⟩
  filter_upwards [hS,hP,eventually_ge_atTop 1] with k hS hP hk
  refine ⟨by unfold err; positivity [hS.1,hP.1],?_⟩
  intro n m q hK hn hd B policy R F i s hGrid hx0 hy0 hx1 hy1
  subst k
  dsimp only
  let W (j : Fin 3) := (R j).val.witness
  let E := commonDates W
  let x := dateLength E
  let y := dateLength (pairDates W)
  let xs := normalizedPrefix E i
  let ys := normalizedPrefix (pairDates W) i
  let yp (j : Fin 3) := recordPairPrefix W j i
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  let plan := planOfRectangle B policy W F
  let c := conditions B (makeGrid n)
  let a := stageBaseMass i
  let b := stageB i
  let ρ := stageSurvival i
  let v := reducedStageDerivative B i
  let q₀ := checkedSlope B i
  let cap := (1+v)*x+v*y
  let L := (F.card:ℝ)/((n*m:ℕ):ℝ)
  let active : Prop := plan.paired i && decide (Schedule.early i)
  let G := if active then F else ∅
  let LG := (G.card:ℝ)/((n*m:ℕ):ℝ)
  let Y := stageNominal i
  let X₀ := r^2*b*(2-b)
  let fee := r^3*Real.exp (2*x+y)
  let merit := 2*(b*(2-b))*r^3*Real.exp x-fee
  intro hBox hi hF hL hLmesh
  change B.has x y at hBox
  change L ≤ scaled c.eligible at hL
  change scaled c.eligible-1/((n*m:ℕ):ℝ)<L at hLmesh
  have hp := mem_singletonDates.mp hi
  have hShape := shape_eq_paired W i s hi
  have hE : i ∉ E := fun h => disjoint_left.mp (singletonDates_common_disjoint W s) h hi
  have hTri : 0≤x ∧ 0≤y ∧ x+y≤1 :=
    SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hk
  have hBin := cover_date_bin_enclosed hn hd i
  have hShared := shared_conditions_sound B (makeGrid n) hBox hx0 hy0 hx1 hy1 hTri.2.2
  have hElig := conditions_eligible_sound B (makeGrid n) hBox hTri.1 hTri.2.2 hx1
  have hRates := checked_stage_rates_real B policy hn hd i hGrid hBox hTri.1 hTri.2.1 hTri.2.2
  change 0≤v ∧ v≤scaled c.v ∧ 0≤q₀ ∧ q₀≤ρ*b*a ∧
    q₀*cap≤ρ*b^2*(3-2*b)-Y ∧ stage.commonRate i=3*(1+v)*q₀ ∧ stage.pairRate i=2*v*q₀ at hRates
  have hDerivative := conditions_room_sound B (makeGrid n) hBox hTri.1 hTri.2.1 hTri.2.2
  have hV : v ≤ 1-r*Real.exp (x+y) := by
    refine hRates.2.1.trans ?_
    have hh := hDerivative.2.1
    rw [show x+y-1 = -1+(x+y) by ring,Real.exp_add] at hh
    exact hh
  have hV1 : v ≤ 1 := hV.trans (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have ha : 0≤a := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hb := stage_breakpoint_bounds i
  have hNom := stageNominal_eq_rebate hn hd hGrid i hb.1 hb.2
  have hStageFactor : fourDateFactor (decide (Schedule.early i)) = stageFactor i := by
    by_cases he : Schedule.early i
    · norm_num [fourDateFactor,stageFactor,he,earlyFactor,window]
    · simp [fourDateFactor,stageFactor,he]
  have hxPrefix : 0 ≤ xs ∧ xs ≤ x :=
    ⟨(actual_two_rival_profile W s i).1,(actual_two_rival_profile W s i).2.1⟩
  have hkR : (0:ℝ)<((n*m:ℕ):ℝ) := by exact_mod_cast hk
  have hG : G ⊆ F := by unfold G; split_ifs <;> simp
  have hLG : LG ≤ L := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hG) hkR.le
  have hLG0 : 0 ≤ LG := div_nonneg (Nat.cast_nonneg _) hkR.le
  have hRoom : G=∅ ∨ a*(1+xs+LG*r*Real.exp x)≤b := by
    by_cases hEmpty : G=∅
    · exact Or.inl hEmpty
    · right
      have hAct : active := by by_contra h'; exact hEmpty (if_neg h')
      have he := of_decide_eq_true (Bool.and_eq_true_iff.mp hAct).2
      have hl : 0<LG := div_pos (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hEmpty))) hkR
      have hTop : r*Real.exp x*LG ≤ max 0 (5/16-x) :=
        (mul_le_mul_of_nonneg_left (hLG.trans hL) (mul_nonneg (Real.exp_pos (-1)).le (Real.exp_pos x).le)).trans hElig.2.2
      have hPos : 0 < r*Real.exp x*LG := mul_pos (mul_pos (Real.exp_pos (-1)) (Real.exp_pos x)) hl
      have hXT : x<5/16 := by
        by_contra! h'
        rw [max_eq_left (by linarith only [h'])] at hTop
        exact (not_lt_of_ge hTop) hPos
      rw [max_eq_right (by linarith only [hXT])] at hTop
      unfold b stageB
      rw [show stageFactor i=21/16 by simp [stageFactor,he]]
      have hFit : 1+xs+LG*r*Real.exp x ≤ (21/16:ℝ) := by nlinarith only [hTop,hxPrefix.2]
      exact (mul_le_mul_of_nonneg_left hFit ha).trans_eq (mul_comm _ _)
  have hFee : plan.smoothFeeAt W i = LG*fee := by
    unfold CoverPlan.smoothFeeAt
    rw [hShape]
    change (match (if active then some (.mixedPair s) else none) with
      | none => 0 | some g => plan.smoothGroupFee W g) = _
    by_cases hAct : active
    · rw [if_pos hAct]
      simp only [CoverPlan.smoothGroupFee,plan,planOfRectangle_eligible,LG,G,if_pos hAct,fee,x,y,E,
        commonFraction,pairOnlyFraction,dateLength]
      ring
    · rw [if_neg hAct]
      simp [LG,G,hAct]
  have hMeritCap : merit ≤ 2 := by
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r ≤ 1 := Real.exp_le_exp.mpr (by norm_num : (-1:ℝ)≤0) |>.trans_eq Real.exp_zero
    have hRX : r*Real.exp x ≤ 1 := by
      unfold r
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith only [hTri.2.1,hTri.2.2])
    have hRX' := (mul_le_of_le_one_right (sq_nonneg r) hRX).trans (pow_le_one₀ hr0 hr1)
    have hRX'' : r^3*Real.exp x ≤ 1 := by nlinarith only [hRX']
    have hh1 : b*(2-b)≤1 := by nlinarith only [sq_nonneg (1-b)]
    have hh := mul_le_mul hh1 hRX'' (mul_nonneg (pow_nonneg hr0 3) (Real.exp_pos _).le) zero_le_one
    unfold merit fee
    nlinarith only [hh,show 0 ≤ r^3*Real.exp (2*x+y) by positivity]
  have hCredit : stage.pairCredit i ≤ LG*merit + 2/((n*m:ℕ):ℝ) := by
    by_cases hAct : active
    · have hBoth := Bool.and_eq_true_iff.mp hAct
      have he := of_decide_eq_true hBoth.2
      have heBin := (aligned_early_iff hn i).mp he
      have hGood := hBoth.1
      change plan.paired i=true at hGood
      rw [planOfRectangle_mixed_action] at hGood
      have hMZ : 0<mixedMerit c (checkedBin i) := of_decide_eq_true hGood
      have hLo : 0 ≤ scaled (mixedMerit c (checkedBin i)) := by
        unfold scaled ThreeDyadic.value
        exact Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast hMZ.le) (by norm_num [ThreeDyadic.unit]))
      have hMerit0 : 0 ≤ merit := hLo.trans (mixed_merit_bound hBin hShared)
      have hNum := mixed_pair_credit_sound hBin hShared (L := scaled c.eligible) ⟨hElig.1,le_rfl⟩
      change scaled (ThreeDyadic.mul c.eligible (max 0 (mixedMerit c (checkedBin i)))) ≤
        scaled c.eligible*max 0 merit at hNum
      rw [max_eq_right hMerit0] at hNum
      have hGap : scaled c.eligible-LG ≤ 1/((n*m:ℕ):ℝ) := by
        unfold LG G
        rw [if_pos hAct]
        linarith only [hLmesh]
      have hG1 := mul_le_mul_of_nonneg_right hGap hMerit0
      have hG2 := mul_le_mul_of_nonneg_left hMeritCap (show 0 ≤ 1/((n*m:ℕ):ℝ) by positivity)
      change (if 16*(dateBin i).val<5*n then scaled (ThreeDyadic.mul c.eligible
        (max 0 (mixedMerit c (checkedBin i)))) else 0) ≤ _
      rw [if_pos heBin]
      have hEq : (1/((n*m:ℕ):ℝ))*2=2/((n*m:ℕ):ℝ) := by ring
      calc
        _ ≤ scaled c.eligible*merit := hNum
        _ = LG*merit+(scaled c.eligible-LG)*merit := by ring
        _ ≤ LG*merit+2/((n*m:ℕ):ℝ) :=
          add_le_add_right (hG1.trans (hG2.trans_eq hEq)) (LG*merit)
    · have hz : stage.pairCredit i=0 := by
        by_cases he : Schedule.early i
        · have heBin := (aligned_early_iff hn i).mp he
          have hBad : ¬ 0<mixedMerit c (checkedBin i) := by
            simpa [active,he,plan,planOfRectangle_mixed_action,c,checkedBin] using hAct
          change (if 16*(dateBin i).val<5*n then scaled (ThreeDyadic.mul c.eligible
            (max 0 (mixedMerit c (checkedBin i)))) else 0) = _
          rw [if_pos heBin,max_eq_left (not_lt.mp hBad)]
          simp [scaled,ThreeDyadic.mul,ThreeDyadic.value]
        · have heBin : ¬16*(dateBin i).val<5*n := fun h => he ((aligned_early_iff hn i).mpr h)
          exact if_neg heBin
      rw [hz]
      simp [LG,G,hAct]
      positivity
  have hPrefix_le (j : Fin 3) : yp j ≤ y := by
    have hSub : singletonDates W j ⊆ pairDates W := by
      intro d hd
      rw [pairDates_eq_singletonDates]
      exact mem_biUnion.mpr ⟨j,mem_univ _,hd⟩
    exact (recordPair_prefix_le_total W j i).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hSub) hkR.le)
  let pay (j : Fin 3) : ℝ := (effectiveRebate i (W j i) ((plan.selected R j).piece i):ℝ)
  have hRiv1 : (rivals s).1 ≠ s := (by decide : ∀ s : Fin 3, (rivals s).1≠s) s
  have hRiv2 : (rivals s).2 ≠ s := (by decide : ∀ s : Fin 3, (rivals s).2≠s) s
  have hSingleton : Y-stage.miss i*(Real.exp (x+recordPairLength W s)-1)+
      q₀*((1+v)*xs+v*(ys-yp s))-eS (n*m) ≤ pay s := by
    let r₁ := W (rivals s).1
    let r₂ := W (rivals s).2
    have hOffer : (plan.selected R s).rival i=some (.two r₁ r₂) := by
      change plan.offer W i s (dateShape W i) = _
      rw [hShape]
      simp [CoverPlan.offer,r₁,r₂]
    have hPiece := selectedPiece_eq_offeredPiece (plan.selected R s) hOffer
    have hLocal := hS.2 q (R s).val r₁ r₂ i ∅
      (member_diff hp hRiv1).symm (member_diff hp hRiv2).symm
      (fun _ h => (notMem_empty _ h).elim) v (x+y) q₀ cap (stage.miss i)
    let σ := overlapLength r₁ r₂ univ
    let l₁ := overlapLength (W s) r₁ (Iio i)
    let l₂ := overlapLength (W s) r₂ (Iio i)
    have hCommon : commonLength (R s).val.witness r₁ r₂ (Iio i)=xs := common_length_eq_prefix W s i
    have hPair : σ=x+recordPairLength W s := pair_length_eq_partition W s
    have hProfile := actual_two_rival_profile W s i
    change 0≤xs ∧ xs≤x ∧ x≤σ ∧ σ≤x+y ∧ σ+l₂-xs≤x+y ∧ l₁+l₂-2*xs=ys-yp s ∧ ys-yp s≤y at hProfile
    obtain ⟨_,hx',hxSigma,hSigma,hBound,hPast,hPast'⟩ := hProfile
    have hCap : (1+v)*xs+v*(ys-yp s)≤cap := by
      unfold cap
      nlinarith only [mul_le_mul_of_nonneg_left hx' (by linarith only [hRates.1] : 0≤1+v),
        mul_le_mul_of_nonneg_left hPast' hRates.1]
    have hStart := checked_stage_miss_sound B policy hn hd i hGrid hBox hTri.1 hTri.2.1 hTri.2.2
      ⟨hTri.1.trans hxSigma,hSigma⟩
    rw [hNom] at hStart
    dsimp only at hLocal
    rw [hCommon,hStageFactor] at hLocal
    have hRoomS := hRates.2.2.2.2.1
    change q₀*cap≤ρ*b^2*(3-2*b)-stageNominal i at hRoomS
    rw [hNom] at hRoomS
    have hRoomS' : q₀*cap≤ρ*(b^2*(3-2*b))-ρ*cappedRebate b (a*(2-r)) := by
      nlinarith only [hRoomS]
    have hLocal' := hLocal hBound hRates.1 hV (by simpa only [← hPast] using hCap)
      ⟨hRates.2.2.1,hRates.2.2.2.1⟩ hRoomS' hStart (Or.inl rfl)
    simp only [card_empty,Nat.cast_zero,zero_div,zero_mul,mul_zero,add_zero] at hLocal'
    change ρ*cappedRebate b (a*(2-r))-stage.miss i*(Real.exp σ-1)+
      q₀*((1+v)*xs+v*(l₁+l₂-2*xs))-eS (n*m) ≤ _ at hLocal'
    rw [← hNom,hPair,hPast,offered_empty_twoDates,← hPiece] at hLocal'
    exact hLocal'

  have hMember (j : Fin 3) (hj : j≠s) :
      X₀+q₀*(xs+v*yp (mate s j))+X₀*LG*r*Real.exp x-eP (n*m) ≤ pay j := by
    let shared := W (mate s j)
    let other := W s
    have hPiece : (plan.selected R j).piece i=offeredPiece (R j).val i (.sharedAndOneDate shared other G) := by
      by_cases he : active
      · have hOffer : (plan.selected R j).rival i=some (.sharedAndOneDate shared other G) := by
          change plan.offer W i j (dateShape W i) = _
          rw [hShape]
          simp only [CoverPlan.offer,if_neg hj]
          change (if active then some (RivalPiece.sharedAndOneDate shared other plan.eligible) else some (RivalPiece.one other)) = _
          rw [if_pos he,show G=F from if_pos he,show plan.eligible=F from planOfRectangle_eligible B policy W F]
        exact selectedPiece_eq_offeredPiece _ hOffer
      · have hOffer : (plan.selected R j).rival i=some (.one other) := by
          change plan.offer W i j (dateShape W i)=_
          rw [hShape]
          simp only [CoverPlan.offer,if_neg hj]
          change (if active then some (RivalPiece.sharedAndOneDate shared other plan.eligible) else some (RivalPiece.one other)) = _
          rw [if_neg he]
        rw [selectedPiece_eq_offeredPiece _ hOffer,show G=∅ from if_neg he,offered_empty_sharedAndOne]
    have hClean : ∀ t∈G, Function.Injective fun l : Fin 3 => (![W j,shared,other] l) t := by
      intro t ht
      have hT := clean_of_not_mem_overlapDates W ((mem_sdiff.mp (hF (hG ht))).2)
      let rot : Fin 3 → Fin 3 := ![j,mate s j,s]
      have hInj : Function.Injective rot := (by decide : ∀ s j : Fin 3, j≠s →
        Function.Injective (![j,mate s j,s] : Fin 3 → Fin 3)) s j hj
      have hEq : (![W j,shared,other] : Fin 3 → Construction.Path (n*m) q) = W ∘ rot := by
        funext l; fin_cases l <;> rfl
      rw [hEq]
      exact hT.comp hInj
    have hMP := hP.2 q (R j).val shared other i E G (member_diff hp hj) hE
      (fun d hd => SubadditiveProphet.Budgets.ThreeInventory.common_agreement W d hd (mate s j) s)
      hClean xs (yp (mate s j)) v q₀ cap
    dsimp only at hMP
    rw [hStageFactor] at hMP
    have hCap : xs+v*yp (mate s j) ≤ cap := by
      unfold cap
      nlinarith only [mul_le_mul_of_nonneg_left (hPrefix_le (mate s j)) hRates.1,
        mul_nonneg hRates.1 hTri.1,hxPrefix.2]
    have hRoom' : q₀*cap≤ρ*(b^2*(3-2*b)-cappedRebate b (a*(2-r))) := by
      have h := hRates.2.2.2.2.1
      rw [show Y=ρ*cappedRebate b (a*(2-r)) from hNom] at h
      linarith only [h]
    have h := hMP (member_other_prefix W i s j hj).symm hxPrefix.1
      (by unfold yp recordPairPrefix normalizedPrefix; positivity) ⟨hRates.1,hV1⟩ hCap
      (stage_nominal_room hn hd hGrid i).1 ⟨hRates.2.2.1,hRates.2.2.2.1⟩ hRoom' hRoom
    rw [← hPiece] at h
    have hX0 : ρ*b*(2-b)*a = X₀ := by
      calc
        _ = ρ*(b*(2-b))*a := by ring
        _ = _ := stage_single_rebate_eq i
    change ρ*b*(2-b)*a+q₀*(xs+v*yp (mate s j))+ρ*b*(2-b)*a*(LG*r*Real.exp x)-eP (n*m) ≤ pay j at h
    rw [hX0] at h
    nlinarith only [h]
  have haMate : mate s (rivals s).1=(rivals s).2 := (by decide : ∀ s : Fin 3, mate s (rivals s).1=(rivals s).2) s
  have hbMate : mate s (rivals s).2=(rivals s).1 := (by decide : ∀ s : Fin 3, mate s (rivals s).2=(rivals s).1) s
  have hA := hMember (rivals s).1 hRiv1
  have hB := hMember (rivals s).2 hRiv2
  rw [haMate] at hA
  rw [hbMate] at hB
  have hSum : (plan.stageRebate R i:ℝ)=pay s+pay (rivals s).1+pay (rivals s).2 := by
    unfold CoverPlan.stageRebate
    push_cast
    change (∑ j, pay j) = _
    rw [Fin.sum_univ_three]
    fin_cases s
    · rfl
    · change pay 0+pay 1+pay 2=pay 1+pay 0+pay 2
      ring
    · change pay 0+pay 1+pay 2=pay 2+pay 0+pay 1
      ring
  have hPref : yp (rivals s).1+yp (rivals s).2=ys-yp s := by
    have h := sum_record_pair_prefix W i
    change (∑ j, yp j)=ys at h
    rw [Fin.sum_univ_three] at h
    fin_cases s
    · change yp 1+yp 2=ys-yp 0
      linarith only [h]
    · change yp 0+yp 2=ys-yp 1
      linarith only [h]
    · change yp 0+yp 1=ys-yp 2
      linarith only [h]
  have hPref' := congrArg (fun u : ℝ => q₀*v*u) hPref
  have hDA := stageDeficit_pair E (singletonDates W) stage hE hi (fun j hj hd =>
    disjoint_left.mp (singletonDates_disjoint W hj) hd hi)
  dsimp only at hDA
  rw [← pairDates_eq_singletonDates] at hDA
  have hDelta : stage.delta i=Y-X₀ := by
    have h := stageDelta_eq_difference i
    change stage.delta i=Y-r^2*b*(2-b) at h
    exact h
  change 3*Y-stageDeficit E (singletonDates W) stage i-err (n*m) ≤ _
  rw [hDA,hDelta,hRates.2.2.2.2.2.1,hRates.2.2.2.2.2.2,hSum,hFee]
  unfold err
  change 3*Y-(2*(Y-X₀)+(Real.exp (x+recordPairLength W s)-1)*stage.miss i-stage.pairCredit i-
    (3*(1+v)*q₀-2*v*q₀)*xs-2*v*q₀*(ys-yp s))-(eS (n*m)+2*eP (n*m)+2/((n*m:ℕ):ℝ)) ≤ _
  unfold merit at hCredit
  have hBonus : X₀*LG*r*Real.exp x=LG*(b*(2-b))*r^3*Real.exp x := by unfold X₀; ring
  rw [hBonus] at hA hB
  nlinarith only [hSingleton,hA,hB,hCredit,hPref']

end SubadditiveProphet.Refined.ThreeRecords
