import SubadditiveProphet.Refined.ThreeAssemble
import SubadditiveProphet.Refined.ThreeCheckedBridge
import SubadditiveProphet.Refined.ThreeCheckedCommon
import SubadditiveProphet.Refined.ThreeCheckedMixed
import SubadditiveProphet.Refined.ThreeCheckedLoss
import SubadditiveProphet.Refined.ThreeCheckedSelector
import SubadditiveProphet.Refined.ThreeUniformCoverLedger

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction ThreeScalarReplay
open SubadditiveProphet.Budgets.ThreeInventory (commonDates pairDates pairFraction rivals)
open SubadditiveProphet.Budgets.ThreeSelector (selectorSection)
noncomputable section

private theorem pairFraction_eq_lengths {k q : ℕ} (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    pairFraction W j = dateLength (commonDates W)+dateLength (singletonDates W j) := by
  unfold pairFraction dateLength
  rw [coincidence_count_partition,univ_inter,univ_inter,Nat.cast_add,add_div]

private theorem exponential_jointHit_rectangle {k q : ℕ} (hk : 0 < k) (W : Fin 3 → Construction.Path k q) :
    exponentialJointHit univ W = c^3+r^2*(∑ j : Fin 3,
      (Real.exp (dateLength (commonDates W)+dateLength (singletonDates W j))-1))-
      r^3*(Real.exp (2*dateLength (commonDates W)+dateLength (pairDates W))-1) := by
  classical
  rw [SubadditiveProphet.Budgets.ThreeInventory.three_exponential_jointHit hk]
  simp_rw [pairFraction_eq_lengths]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
  rfl

set_option maxHeartbeats 1800000 in
theorem uniform_checked_rectangle_cover : UniformRectangleThreeBound := by
  classical
  obtain ⟨ePrice,hPriceLim,hPrice⟩ := CoverPlan.uniform_price_of_stage_ledger
  obtain ⟨eClean,hCleanLim,hClean⟩ := uniform_checked_clean_rebate
  obtain ⟨eCommon,hCommonLim,hCommon⟩ := uniform_checked_common_rebate
  obtain ⟨eMixed,hMixedLim,hMixed⟩ := uniform_checked_mixed_rebate
  obtain ⟨eSelector,hSelectorLim,hSelector⟩ := uniform_actual_selector_net
  obtain ⟨C,hC,hSlope⟩ := exists_uniform_signed_slope_bound
  let diag (k : ℕ) := (C/2)/(k:ℝ)
  let slots (k : ℕ) := eClean k+eCommon k+eMixed k
  let err (k : ℕ) := ePrice k+slots k+eSelector k+diag k
  have hDiag : Tendsto diag atTop (𝓝 0) := by
    simpa [diag,div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C/2)
  have hSlots : Tendsto slots atTop (𝓝 0) := by
    simpa only [slots,add_zero] using (hCleanLim.add hCommonLim).add hMixedLim
  have hrLim : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨err,by simpa only [err,add_zero] using ((hPriceLim.add hSlots).add hSelectorLim).add hDiag,?_⟩
  filter_upwards [hPrice,hClean,hCommon,hMixed,hSelector,eventually_ge_atTop 2,
    SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hrLim] with k hPrice hClean hCommon hMixed hSelector hk hr
  intro n m hNM hMesh q B policy T R hRect hPass
  subst k
  dsimp only
  intro hBox hCover
  have hk₀ : 0 < n*m := by omega
  obtain ⟨hn,hn16,_,hnD⟩ := hMesh.parameters
  have hm : 0 < m := Nat.pos_of_mul_pos_left hk₀
  have hrQ : SubadditiveProphet.Schedule.r (n*m) ≤ 3/8 := (Rat.cast_le (K := ℝ)).mp hr.le
  have hkm : (0:ℝ) < ((n*m:ℕ):ℝ) := by exact_mod_cast hk₀
  let W (j : Fin 3) := (R j).val.witness
  let E := commonDates W
  let A := pairDates W
  let x := dateLength E
  let y := dateLength A
  have hTri : 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 :=
    SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hk₀
  change B.has x y at hBox
  have hIn : B.x0+B.y0 ≤ ThreeDyadic.unit := le_of_not_gt (fun h => (not_lt_of_ge hTri.2.2) (excluded_rectangle B hBox h))
  have hBounds := hRect
  obtain ⟨hX0,_,hX1,hY0,_,hY1⟩ := hBounds
  let g := makeGrid n
  let cond := conditions B g
  let acc := computeAcc B g cond policy
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  have hGrid : g.valid = true := (passes_grid_validity B g policy T hIn hPass).1
  obtain ⟨F,hF,hFLow,hFHigh,_⟩ := rectangle_has_cover_plan B policy W hk₀ hX1 hBox
  let plan := planOfRectangle B policy W F
  let bonus := cleanStageBonus plan
  have hPlanClean (s : Fin 3) (i : Fin (n*m)) (hi : i ∈ plan.eligible) :
      Function.Injective (fun l => CoverPlan.rotatedPaths W s l i) := by
    have h₀ := (mem_sdiff.mp (hF (show i ∈ F from hi))).2
    let p : Fin 3 → Fin 3 := ![(rivals s).1,(rivals s).2,s]
    have hp : Function.Injective p := (by decide : ∀ s : Fin 3,
      Function.Injective (![(rivals s).1,(rivals s).2,s] : Fin 3 → Fin 3)) s
    have hEq (l : Fin 3) : CoverPlan.rotatedPaths W s l i = W (p l) i := by fin_cases l <;> rfl
    simp_rw [hEq]
    exact (clean_of_not_mem_overlapDates W h₀).comp hp
  have hSlot₀ (i : Fin (n*m)) : i ∉ overlapDates W →
      3*stage.nominal i-stageDeficit E (singletonDates W) stage i+bonus i-slots (n*m) ≤
        (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i := by
    intro hi
    have hD := hClean.2 n m q rfl hn16 hnD B policy R F i hGrid hBox hi
    have hE : i ∉ E := fun h => hi (mem_union_left _ h)
    have hP (s : Fin 3) : i ∉ singletonDates W s := fun h => hi (mem_union_right _ (by
      rw [pairDates_eq_singletonDates]
      exact mem_biUnion.mpr ⟨s,mem_univ _,h⟩))
    rw [stageDeficit_distinct E (singletonDates W) stage hE hP,clean_smoothFee_zero B policy W F hi,sub_zero]
    rw [← pairDates_eq_singletonDates]
    change 3*stage.nominal i-stage.miss i*(∑ j : Fin 3, (Real.exp (x+recordPairLength W j)-1))+
      stage.commonRate i*normalizedPrefix E i+stage.pairRate i*normalizedPrefix A i+bonus i-eClean (n*m) ≤
      (plan.stageRebate R i:ℝ) at hD
    unfold recordPairLength x A at hD
    unfold slots
    linarith only [hD,hCommon.1,hMixed.1]
  have hSlot (i : Fin (n*m)) : 3*stage.nominal i-stageDeficit E (singletonDates W) stage i+bonus i-slots (n*m) ≤
        (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i := by
    by_cases hi : i ∈ overlapDates W
    · have hBonus : bonus i = 0 := planOfRectangle_cleanBonus_zero B policy W F hi
      rw [hBonus,add_zero]
      rcases mem_union.mp hi with hE | hA
      · have hP (j : Fin 3) : i ∉ singletonDates W j := fun hj =>
          disjoint_left.mp (singletonDates_common_disjoint W j) hE hj
        have hD := hCommon.2 n m q rfl hn16 hnD B policy R F i hrQ hGrid hX1 hY1 hX0 hY0 hBox hE
        change stage.commonCredit i+stage.commonSlope i*normalizedPrefix E i-eCommon (n*m) ≤
          (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i at hD
        rw [stageDeficit_common E (singletonDates W) stage hE hP]
        unfold slots
        linarith only [hD,hClean.1,hMixed.1]
      · have hA' : i ∈ univ.biUnion (singletonDates W) := (pairDates_eq_singletonDates W) ▸ hA
        obtain ⟨s,_,hs⟩ := mem_biUnion.mp hA'
        have hD := hMixed.2 n m q rfl hn16 hnD B policy R F i s hGrid hX0 hY0 hX1 hY1 hBox hs hF hFLow hFHigh
        change 3*stage.nominal i-stageDeficit E (singletonDates W) stage i-eMixed (n*m) ≤
          (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i at hD
        unfold slots
        linarith only [hD,hClean.1,hCommon.1]
    · exact hSlot₀ i hi
  have hLedger := hPrice.2 q R plan stage bonus (slots (n*m)) hrQ hCover hPlanClean hSlot
  have hLoss := checked_finite_ledger_loss hn hm hn16 hnD B policy T hRect hPass W hBox
  have hWmax := hSlope B n policy hRect hMesh
  let δ := |((ThreeDyadic.value acc.wmax:ℚ):ℝ)| * x/(2*((n*m:ℕ):ℝ))
  have hXbound : x ≤ 1 := by linarith only [hTri.2.1,hTri.2.2]
  have hδ : δ ≤ diag (n*m) := by
    unfold δ diag
    have hM := mul_le_mul hWmax hXbound hTri.1 hC
    rw [mul_one] at hM
    rw [div_div]
    exact div_le_div_of_nonneg_right hM (by positivity)
  let loss := -(r^2)*(∑ s : Fin 3, (Real.exp (x+dateLength (singletonDates W s))-1))+
    r^3*(Real.exp (2*x+y)-1)+normalizedDateSum univ (stageDeficit E (singletonDates W) stage)-δ
  change (if cond.near then loss ≤ -(266/10000)*x-(182/10000)*y else loss ≤ -(725/1000000)) at hLoss
  have hBonus_eq : bonus = fun i => stageSelectorCredit plan.triples i := by
    funext i
    exact cleanStageBonus_eq_selectorCredit plan i
  have hBonus : threeRecordSlack+loss-eSelector (n*m) ≤
      normalizedDateSum univ bonus-(inventoryMass (soleTripleGoods W plan.triples):ℝ) := by
    cases hNear : cond.near with
    | false =>
      have hn' : (conditions B (makeGrid n)).near = false := hNear
      have hT : plan.triples = ∅ := by simp only [plan,planOfRectangle_triples,hn',Bool.false_eq_true,if_false]
      simp only [hNear,Bool.false_eq_true,if_false] at hLoss
      have hL : loss ≤ -threeRecordSlack := by simpa only [threeRecordSlack] using hLoss
      rw [hBonus_eq,hT]
      have hZero : normalizedDateSum univ (fun i : Fin (n*m) => stageSelectorCredit ∅ i) = 0 := by
        simp [normalizedDateSum,stageSelectorCredit,selectorSection]
      have hEmpty : soleTripleGoods W ∅ = ∅ := by ext z; simp [soleTripleGoods]
      rw [hZero,hEmpty]
      simp [inventoryMass]
      linarith only [hL,hSelector.1]
    | true =>
      have hNear' : 2*x+y ≤ 1/10 := (near_rectangle B g hBox hNear).1.trans (by norm_num)
      have hSel := hSelector.2 q W hNear'
      have hn' : (conditions B (makeGrid n)).near = true := hNear
      have hT : plan.triples = ThreeDateCertificate.chosenDates (overlapDates W) := by
        simp only [plan,planOfRectangle_triples,hn',if_true]
      simp only [hNear,if_true] at hLoss
      rw [hBonus_eq,hT]
      change _ ≤ (∑ i, stageSelectorCredit _ i)/((n*m:ℕ):ℝ)-_
      change (725/1000000:ℝ)-(266/10000)*x-(182/10000)*y-eSelector (n*m) ≤ _ at hSel
      unfold threeRecordSlack
      linarith only [hSel,hLoss]
  rw [exponential_jointHit_rectangle hk₀ W] at hLedger
  have hNom : stage.nominal = nominalStageRebate (k := n*m) := rfl
  rw [hNom] at hLedger
  change 3*((Schedule.openingOnGrid (n*m):ℝ)-(SubadditiveProphet.Schedule.c (n*m):ℝ))+
    c^3+3*normalizedDateSum univ (nominalStageRebate (k := n*m))+threeRecordSlack-err (n*m) ≤ _
  unfold loss at hBonus
  unfold err
  linarith only [hLedger,hBonus,hδ]

end
end SubadditiveProphet.Refined.ThreeRecords
