import SubadditiveProphet.Refined.ThreeActualUnanimous
import SubadditiveProphet.Refined.ThreeCheckedStageProfile
import SubadditiveProphet.Refined.ThreeReturnRates
import SubadditiveProphet.Refined.ThreeUniformCoverLedger

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction ThreeScalarReplay ThreeDyadic

private abbrev scaled (a : ℤ) : ℝ := (ThreeDyadic.value a:ℚ)

private theorem checked_common_choice {n m q : ℕ} (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) (i : Fin (n*m)) :
    (planOfRectangle B policy W F).common i =
      match (checkedCommonTerms B policy i).decision with
      | .omitAll => .omitAll
      | .all => .all
      | .pair => .pair (leastSingleton W) := by
  exact planOfRectangle_common_action B policy W F i

private theorem checked_shape_common {k q : ℕ} (W : Fin 3 → Construction.Path k q) (i : Fin k)
    (h : i ∈ SubadditiveProphet.Budgets.ThreeInventory.commonDates W) :
    dateShape W i = .unanimous
      (fun j l => SubadditiveProphet.Budgets.ThreeInventory.common_agreement W i h j l) := by
  have hShared := SubadditiveProphet.Budgets.ThreeInventory.common_agreement W i h
  cases he : dateShape W i with
  | clean hc => exact ((by decide : (0:Fin 3)≠1) (hc (hShared 0 1))).elim
  | paired s hs => exact (hs.distinct (hShared s _)).elim
  | unanimous hs => rfl

private theorem unanimous_terms_cases (B : Bounds) (c : Conditions)
    (policy : ThreeScalarReplay.Policy) (bin : Bin) (early : Bool) (q : ℤ) :
    let u := unanimousTerms B c policy bin early q
    (u.decision=.omitAll ∧ u.coefficient=0 ∧ u.fee=0) ∨
      (u.decision=.all ∧ u.coefficient=3*mul bin.h (min c.first (mul bin.Rb c.second)) ∧ u.fee=c.fHi) ∨
      (u.decision=.pair ∧
        let sq := if early then mul bin.X0lo (divLo ThreeDyadic.window (max ThreeDyadic.window B.x1)) else q
        let t := mul bin.h (min c.first (mul bin.Rb c.thirdFactor))
        u.coefficient=t+2*sq ∧ u.fee=c.twoFee-2*bin.X0lo+2*sq) := by
  unfold unanimousTerms
  dsimp only
  split
  · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · split
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

/-- Both checked unanimous actions and omission realize the actual menu
payoff in the common-date field of the loss ledger. -/
theorem uniform_checked_common_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (n m q : ℕ), n*m=k → 16∣n → (n:ℤ)∣ThreeDyadic.unit →
        ∀ (B : Bounds) (policy : ThreeScalarReplay.Policy) (R : Fin 3 → RegularRecord (n*m) q)
          (F : Finset (Fin (n*m))) (i : Fin (n*m)),
          SubadditiveProphet.Schedule.r (n*m)≤3/8 → (makeGrid n).valid=true →
          B.x1≤ThreeDyadic.unit → B.y1≤ThreeDyadic.unit → 0≤B.x0 → 0≤B.y0 →
          let W (j : Fin 3) := (R j).val.witness
          let E := SubadditiveProphet.Budgets.ThreeInventory.commonDates W
          let P := SubadditiveProphet.Budgets.ThreeInventory.pairDates W
          let x := dateLength E
          let y := dateLength P
          let stage : StageProfile (n*m) := checkedStageProfile B policy
          let plan := planOfRectangle B policy W F
          B.has x y → i∈E →
          stage.commonCredit i+stage.commonSlope i*normalizedPrefix E i-e k ≤
            (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i := by
  classical
  obtain ⟨ea,hea,hAll⟩ := uniform_unanimous_all_rebate
  obtain ⟨ep,hep,hPair⟩ := uniform_unanimous_pair_rebate
  let e (k : ℕ) := ea k+ep k
  refine ⟨e,by simpa only [e,add_zero] using hea.add hep,?_⟩
  filter_upwards [hAll,hPair,eventually_ge_atTop 2] with k hA hP hk
  refine ⟨add_nonneg hA.1 hP.1,?_⟩
  intro n m q hK hn hd B policy R F i hr hGrid hX1 hY1 hX0 hY0
  subst k
  dsimp only
  let W (j : Fin 3) := (R j).val.witness
  let E := SubadditiveProphet.Budgets.ThreeInventory.commonDates W
  let P := SubadditiveProphet.Budgets.ThreeInventory.pairDates W
  let x := dateLength E
  let y := dateLength P
  let xs := normalizedPrefix E i
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  let plan := planOfRectangle B policy W F
  let u := checkedCommonTerms B policy i
  let c := conditions B (makeGrid n)
  let bin := checkedBin i
  let a := stageBaseMass i
  let b := stageB i
  let V := stageFactor i
  let ρ := stageSurvival i
  intro hBox hi
  change B.has x y at hBox
  change i∈E at hi
  have hShape := checked_shape_common W i hi
  have hShared := SubadditiveProphet.Budgets.ThreeInventory.common_agreement W i hi
  have hTri : 0≤x ∧ 0≤y ∧ x+y≤1 :=
    SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) (by omega)
  have hXS : 0≤xs := by unfold xs normalizedPrefix; positivity
  have hBin : BinEnclosure bin V a b := cover_date_bin_enclosed hn hd i
  have hC := shared_conditions_sound B (makeGrid n) hBox hX0 hY0 hX1 hY1 hTri.2.2
  have hb := stage_breakpoint_bounds i
  have hAction := checked_common_choice B policy W F i
  have hCases :
      (u.decision=.omitAll ∧ u.coefficient=0 ∧ u.fee=0) ∨
      (u.decision=.all ∧
        u.coefficient=3*mul bin.h (min c.first (mul bin.Rb c.second)) ∧ u.fee=c.fHi) ∨
      (u.decision=.pair ∧
        let q := capped bin.slope bin.room c.roomLength
        let sq := if 16*(dateBin i).val<5*n then mul bin.X0lo (divLo ThreeDyadic.window (max ThreeDyadic.window B.x1)) else q
        let t := mul bin.h (min c.first (mul bin.Rb c.thirdFactor))
        u.coefficient=t+2*sq ∧ u.fee=c.twoFee-2*bin.X0lo+2*sq) := by
    have h := unanimous_terms_cases B c policy bin (decide (16*(dateBin i).val<5*n))
      (capped bin.slope bin.room c.roomLength)
    simpa only [u,checkedCommonTerms,decide_eq_true_eq] using h
  change scaled u.coefficient-scaled u.fee+scaled u.coefficient*xs-e (n*m) ≤
    (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i
  rcases hCases with ⟨hDec,hC₀,hF₀⟩ | ⟨hDec,hCJ,hCF⟩ | ⟨hDec,hCP⟩
  · have hAct : plan.common i=.omitAll := by
      change plan.common i = (match u.decision with
        | .omitAll => CommonAction.omitAll | .all => CommonAction.all | .pair => CommonAction.pair (leastSingleton W)) at hAction
      rwa [hDec] at hAction
    have hNone (j : Fin 3) : (plan.selected R j).piece i=∅ := by
      have hh : (plan.selected R j).rival i=none := by
        change plan.offer W i j (dateShape W i)=none
        rw [hShape]
        simp [CoverPlan.offer,hAct]
      simp [SelectedPieces.piece,hh]
    have hZero : plan.stageRebate R i=0 := by
      unfold CoverPlan.stageRebate
      exact sum_eq_zero fun j _ => by
        rw [hNone,effectiveRebate_empty _ _ (Schedule.breakpoint_bounds hk hr i)]
    rw [hZero,hC₀,hF₀]
    simp only [CoverPlan.smoothFeeAt,hShape,CoverPlan.sharedKind,hAct]
    norm_num [scaled,ThreeDyadic.value]
    linarith only [hA.1,hP.1]
  · have hAct : plan.common i=.all := by
      change plan.common i = (match u.decision with
        | .omitAll => CommonAction.omitAll | .all => CommonAction.all | .pair => CommonAction.pair (leastSingleton W)) at hAction
      rwa [hDec] at hAction
    have hRebate := hA.2 q R plan i hShared hAct
    dsimp only at hRebate
    rw [stageFactor_eq_checker i] at hRebate
    let f := r^3*Real.exp (2*x+y)
    have hFactor :
        3*(b*(2-b))*min f (ρ*b)*Real.exp (-x-2*y/3) =
          3*(b*(2-b))*min (r^3*Real.exp (x+y/3)) (V*r^2*Real.exp (-x-2*y/3)) := by
      have hExp : f*Real.exp (-x-2*y/3)=r^3*Real.exp (x+y/3) := by
        unfold f
        rw [mul_assoc,←Real.exp_add,show 2*x+y+(-x-2*y/3)=x+y/3 by ring]
      have hh : ρ*b=V*r^2 := stageSurvival_mul_B i
      rw [mul_assoc,min_mul_of_nonneg _ _ (Real.exp_pos _).le,hExp,hh]
    change 3*(b*(2-b))*min f (ρ*b)*Real.exp (-x-2*y/3)*(1+xs)-ea (n*m)≤
      (plan.stageRebate R i:ℝ) at hRebate
    rw [hFactor] at hRebate
    have hBound := unanimous_all_credit_sound hBin hC hXS
    rw [hCJ,hCF]
    simp only [CoverPlan.smoothFeeAt,hShape,CoverPlan.sharedKind,hAct,CoverPlan.smoothGroupFee]
    change scaled _-scaled _+scaled _*xs-e (n*m)≤(plan.stageRebate R i:ℝ)-f
    unfold e f
    nlinarith only [hRebate,hBound,hP.1]
  · have hAct : plan.common i=.pair (leastSingleton W) := by
      change plan.common i = (match u.decision with
        | .omitAll => CommonAction.omitAll | .all => CommonAction.all | .pair => CommonAction.pair (leastSingleton W)) at hAction
      rwa [hDec] at hAction
    let j := leastSingleton W
    let qRate := checkedSlope B i
    let v := reducedStageDerivative B i
    let cap := (1+v)*x+v*y
    let qZ := capped bin.slope bin.room c.roomLength
    let sq := if 16*(dateBin i).val<5*n then mul bin.X0lo (divLo ThreeDyadic.window (max ThreeDyadic.window B.x1)) else qZ
    let X₀ := r^2*b*(2-b)
    have hX : 0≤X₀ := mul_nonneg (mul_nonneg (sq_nonneg _) hb.1) (by linarith only [hb.2])
    have hQ := checked_stage_rates_real B policy hn hd i hGrid hBox hTri.1 hTri.2.1 hTri.2.2
    have hA' := (stage_nominal_room hn hd hGrid i).1
    have hY : recordPairLength W j≤y/3 := by
      have hh : (3:ℝ)*((singletonDates W j).card:ℝ) ≤ (P.card:ℝ) :=
        by exact_mod_cast leastSingleton_at_most_average W
      have hkR : (0:ℝ)<(n*m:ℕ) := by exact_mod_cast (show 0<n*m by omega)
      unfold recordPairLength y dateLength
      have hh' := div_le_div_of_nonneg_right hh hkR.le
      rw [mul_div_assoc] at hh'
      linarith only [hh']
    have hCap : x≤cap := by
      unfold cap
      nlinarith only [mul_nonneg hQ.1 hTri.1,mul_nonneg hQ.1 hTri.2.1]
    have hRoom : qRate*cap≤ρ*(b^2*(3-2*b)-cappedRebate b (a*(2-r))) := by
      have hh := hQ.2.2.2.2.1
      rw [stageNominal_eq_rebate hn hd hGrid i hb.1 hb.2] at hh
      nlinarith only [hh]
    have hSlope : if Schedule.early i then scaled sq≤X₀*((5/16)/max (5/16) x) else scaled sq≤qRate := by
      by_cases hEarly : Schedule.early i
      · rw [if_pos hEarly]
        have hEarly' := (aligned_early_iff hn i).mp hEarly
        unfold sq
        rw [if_pos hEarly']
        exact early_pair_slope_sound B bin hBox hX hBin.X0Lo
      · have hEarly' : ¬16*(dateBin i).val<5*n := fun h => hEarly ((aligned_early_iff hn i).mpr h)
        rw [if_neg hEarly]
        unfold sq
        rw [if_neg hEarly']
        rfl
    have hApply := hP.2 q R plan i j qRate (scaled sq) cap hShared hAct
    dsimp only at hApply
    rw [stageFactor_eq_checker i] at hApply
    have hX₀ : ρ*b*(2-b)*a=X₀ := by
      have h := stage_single_rebate_eq i
      unfold X₀
      change ρ*(b*(2-b))*a=_ at h
      linarith only [h,show ρ*b*(2-b)*a=ρ*(b*(2-b))*a by ring]
    have hRebate := hApply hY hCap hA' ⟨hQ.2.2.1,hQ.2.2.2.1⟩ hRoom (by
      change if Schedule.early i then scaled sq ≤ (ρ*b*(2-b)*a)*((5/16)/max (5/16) x) else scaled sq≤qRate
      rwa [hX₀])
    have hBound := unanimous_pair_credit_sound (sq := sq) hBin hC hXS (le_refl (scaled sq))
    have hFactor : ρ*b=V*r^2 := stageSurvival_mul_B i
    change 2*(ρ*b*(2-b)*a)+2*scaled sq*xs+b*(2-b)*min (r^3*Real.exp (x+y/3))
      (ρ*b*Real.exp (-x))*(1+xs)-r^2*Real.exp (x+y/3)-ep (n*m) ≤
      (plan.stageRebate R i:ℝ)-r^2*Real.exp (x+recordPairLength W j) at hRebate
    rw [hX₀,hFactor] at hRebate
    obtain ⟨hCoeff,hFee⟩ := hCP
    rw [hCoeff,hFee]
    simp only [CoverPlan.smoothFeeAt,hShape,CoverPlan.sharedKind,hAct,CoverPlan.smoothGroupFee]
    have hPair : SubadditiveProphet.Budgets.ThreeInventory.pairFraction W j=x+recordPairLength W j :=
      pair_length_eq_partition W j
    rw [hPair]
    unfold e
    nlinarith only [hRebate,hBound,hA.1]

end SubadditiveProphet.Refined.ThreeRecords
