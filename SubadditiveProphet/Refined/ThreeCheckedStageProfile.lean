import SubadditiveProphet.Refined.FourLocalRebate
import SubadditiveProphet.Refined.ThreeFiniteLossLedger
import SubadditiveProphet.Refined.ThreeScalarCoverPlan
import SubadditiveProphet.Refined.ThreeScalarStageBound
import SubadditiveProphet.Refined.ThreeStageRebate

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction ThreeScalarReplay ThreeDyadic

variable {n m : ℕ}

private abbrev R (a : ℤ) : ℝ := (value a:ℚ)

noncomputable def stageBaseMass (i : Fin (n*m)) : ℝ := r*Real.exp (-((i.val:ℝ)/(n*m:ℕ)))
noncomputable def stageFactor (i : Fin (n*m)) : ℝ := if Schedule.early i then 21/16 else 1
noncomputable def stageSurvival (i : Fin (n*m)) : ℝ := r*Real.exp ((i.val:ℝ)/(n*m:ℕ))
noncomputable def stageB (i : Fin (n*m)) : ℝ := stageFactor i*stageBaseMass i
noncomputable def stageNominal (i : Fin (n*m)) : ℝ :=
  stageFactor i*r^2*(stageB i*(1-stageB i)+stageBaseMass i*(2-r))
noncomputable def stageDelta (i : Fin (n*m)) : ℝ :=
  stageFactor i*r^2*stageBaseMass i*(1-r+(stageFactor i-1)*(1-stageB i))

def checkedBin (i : Fin (n*m)) : Bin := makeBin n (dateBin i).val

def checkedCommonTerms (B : Bounds) (policy : ThreeScalarReplay.Policy) (i : Fin (n*m)) : UnanimousTerms :=
  let j := (dateBin i).val
  let c := conditions B (makeGrid n)
  let b := checkedBin i
  unanimousTerms B c policy b (decide (16*j<5*n)) (capped b.slope b.room c.roomLength)

/-- Real stage coefficients from the checked rectangle. The rebate
quantities use the actual date, while the admissible rates and selected
credits are constant on each aligned bin. -/
noncomputable def checkedStageProfile (B : Bounds) (policy : ThreeScalarReplay.Policy) : StageProfile (n*m) :=
  let c := conditions B (makeGrid n)
  ⟨stageNominal,stageDelta,
    (fun i => R (if c.higher then (checkedBin i).sharp else (checkedBin i).loss)),
    (fun i => R (commonRate c (checkedBin i))),
    (fun i => R (pairRate c (checkedBin i))),
    (fun i => R (checkedCommonTerms B policy i).coefficient),
    (fun i => R (checkedCommonTerms B policy i).coefficient-R (checkedCommonTerms B policy i).fee),
    (fun i => if 16*(dateBin i).val<5*n then R (mul c.eligible (max 0 (mixedMerit c (checkedBin i)))) else 0)⟩

theorem physical_time_in_bin (i : Fin (n*m)) :
    ((dateBin i).val:ℝ)/n ≤ (i.val:ℝ)/((n*m:ℕ):ℝ) ∧
      (i.val:ℝ)/((n*m:ℕ):ℝ) ≤ ((dateBin i).val+1:ℝ)/n := by
  have hk := Nat.zero_lt_of_lt i.isLt
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_mul_pos_right hk
  have hm : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_mul_pos_left hk
  have hkm : (0:ℝ)<((n*m:ℕ):ℝ) := by exact_mod_cast hk
  have hIdx : ((dateOffset i).val:ℝ)+(m:ℝ)*(dateBin i).val=i.val := by exact_mod_cast dateBin_index i
  constructor
  · push_cast
    apply (div_le_div_iff₀ hn (mul_pos hn hm)).mpr
    have h := mul_le_mul_of_nonneg_right (show ((dateBin i).val:ℝ)*(m:ℝ)≤(i.val:ℝ) by
      nlinarith only [hIdx,(Nat.cast_nonneg (dateOffset i).val : (0:ℝ)≤_)]) hn.le
    nlinarith only [h]
  · have hh : ((i.val:ℝ)+1)/((n*m:ℕ):ℝ) ≤ ((dateBin i).val+1:ℝ)/n := by
      simpa only [Nat.cast_mul] using (date_in_bin i).2
    exact (div_le_div_of_nonneg_right (by norm_num : (i.val:ℝ) ≤ (i.val:ℝ)+1) hkm.le).trans hh

theorem cover_date_bin_enclosed (hn : 16 ∣ n) (hdvd : (n:ℤ) ∣ ThreeDyadic.unit) (i : Fin (n*m)) :
    BinEnclosure (checkedBin i) (stageFactor i) (stageBaseMass i) (stageB i) := by
  unfold checkedBin stageB stageFactor stageBaseMass
  simp only [aligned_early_iff hn i]
  exact makeAlignedBin_sound (dateBin i).isLt hdvd _ (physical_time_in_bin i).1 (physical_time_in_bin i).2

private theorem valid_bin_room (n i : ℕ) (hi : i<n) (h : (makeGrid n).valid=true) :
    0 ≤ (makeBin n i).room := by
  have h' : ((List.range n).map (makeBin n)).all (fun b => decide (0≤b.room)) = true :=
    (Bool.and_eq_true_iff.mp h).1
  exact of_decide_eq_true (List.all_eq_true.mp h' _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem stageSurvival_mul_base (i : Fin (n*m)) : stageSurvival i*stageBaseMass i=r^2 := by
  unfold stageSurvival stageBaseMass
  rw [show r*Real.exp ((i.val:ℝ)/(n*m:ℕ))*(r*Real.exp (-((i.val:ℝ)/(n*m:ℕ)))) =
      r^2*(Real.exp ((i.val:ℝ)/(n*m:ℕ))*Real.exp (-((i.val:ℝ)/(n*m:ℕ)))) by ring]
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem stageSurvival_mul_B (i : Fin (n*m)) : stageSurvival i*stageB i=stageFactor i*r^2 := by
  unfold stageB
  rw [mul_left_comm,stageSurvival_mul_base]

theorem stage_single_rebate_eq (i : Fin (n*m)) :
    stageSurvival i*(stageB i*(2-stageB i))*stageBaseMass i = r^2*stageB i*(2-stageB i) := by
  linear_combination (stageB i*(2-stageB i))*stageSurvival_mul_base i

theorem stageDelta_eq_difference (i : Fin (n*m)) :
    stageDelta i = stageNominal i-r^2*stageB i*(2-stageB i) := by
  unfold stageDelta stageNominal stageB
  ring

theorem stage_nominal_room (hn : 16 ∣ n) (hd : (n:ℤ) ∣ unit)
    (hGrid : (makeGrid n).valid=true) (i : Fin (n*m)) :
    stageB i ≤ stageBaseMass i*(2-r) ∧ stageBaseMass i*(2-r) ≤ stageB i*(2-stageB i) := by
  have hA : 0 < stageBaseMass i := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hV : 1 ≤ stageFactor i ∧ stageFactor i ≤ 21/16 := by unfold stageFactor; split_ifs <;> norm_num
  have hρ : 0 < r := Real.exp_pos _
  have hR : r ≤ 3/8 := by linarith only [r_coarse.2]
  have hFirst : stageB i ≤ stageBaseMass i*(2-r) := by
    unfold stageB
    rw [mul_comm (stageFactor i)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hV.2,hR]) hA.le
  have hBin := cover_date_bin_enclosed hn hd i
  change BinEnclosure (checkedBin i) (stageFactor i) (stageBaseMass i) (stageB i) at hBin
  have hValid : 0 ≤ (checkedBin i).room := by
    have h' : ((List.range n).map (makeBin n)).all (fun b => decide (0≤b.room))=true :=
      (Bool.and_eq_true_iff.mp hGrid).1
    exact of_decide_eq_true (List.all_eq_true.mp h' _ (List.mem_map.mpr
      ⟨(dateBin i).val,List.mem_range.mpr (dateBin i).isLt,rfl⟩))
  have hNumRoom : 0 ≤ R (checkedBin i).room := Rat.cast_nonneg.mpr
    (div_nonneg (by exact_mod_cast hValid) (by norm_num [unit]))
  have hRoom := hNumRoom.trans hBin.roomLo
  have hp : 0 < stageFactor i*r^2*stageBaseMass i :=
    mul_pos (mul_pos ((by norm_num : (0:ℝ)<1).trans_le hV.1) (sq_pos_of_pos hρ)) hA
  have h' := nonneg_of_mul_nonneg_right hRoom hp
  refine ⟨hFirst,?_⟩
  change 0 ≤ 2*stageFactor i-stageFactor i*stageB i-(2-r) at h'
  unfold stageB at h' ⊢
  have h := mul_nonneg hA.le h'
  nlinarith only [h]

theorem stageNominal_eq_rebate (hn : 16 ∣ n) (hd : (n:ℤ) ∣ unit)
    (hGrid : (makeGrid n).valid=true) (i : Fin (n*m)) (hb : 0 ≤ stageB i) (hb' : stageB i ≤ 1) :
    stageNominal i = stageSurvival i*cappedRebate (stageB i) (stageBaseMass i*(2-r)) := by
  obtain ⟨ha,ha'⟩ := stage_nominal_room hn hd hGrid i
  rw [cappedRebate_middle hb hb' ha ha']
  have h := stageSurvival_mul_B i
  unfold stageNominal
  linear_combination -(stageB i*(1-stageB i)+stageBaseMass i*(2-r))*h


theorem stageFactor_eq_checker (i : Fin (n*m)) :
    fourDateFactor (decide (Schedule.early i)) = stageFactor i := by
  by_cases h : Schedule.early i <;> norm_num [stageFactor,fourDateFactor,h,earlyFactor,window]

theorem stage_factor_bounds (i : Fin (n*m)) : 1 ≤ stageFactor i ∧ stageFactor i ≤ 21/16 := by
  unfold stageFactor
  split_ifs <;> norm_num

theorem stage_breakpoint_bounds (i : Fin (n*m)) : 0 ≤ stageB i ∧ stageB i ≤ 1 := by
  have hA : 0 ≤ stageBaseMass i ∧ stageBaseMass i ≤ 3/8 := by
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r ≤ 3/8 := by linarith only [r_coarse.2]
    have he : Real.exp (-((i.val:ℝ)/(n*m:ℕ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact ⟨mul_nonneg hr0 (Real.exp_pos _).le,(mul_le_of_le_one_right hr0 he).trans hr1⟩
  have hV := stage_factor_bounds i
  unfold stageB
  refine ⟨mul_nonneg (by linarith only [hV.1]) hA.1,?_⟩
  have h := mul_le_mul hV.2 hA.2 hA.1 (by norm_num : (0:ℝ)≤21/16)
  exact h.trans (by norm_num)

private theorem R_order {x y : ℤ} (h : x ≤ y) : R x ≤ R y :=
  Rat.cast_le.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit]))

/-- The checker may use the sharper date charge precisely when its
verified derivative puts the entire starting mass beyond the breakpoint. -/
theorem checked_stage_miss_sound (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (hn : 16 ∣ n) (hd : (n:ℤ) ∣ unit) (i : Fin (n*m))
    (hG : (makeGrid n).valid=true) {x y σ : ℝ} (h : B.has x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hTotal : x+y≤1) (hσ : 0 ≤ σ ∧ σ≤x+y) :
    let d := (checkedStageProfile B policy : StageProfile (n*m)).miss i
    stageNominal i-d*(Real.exp σ-1) ≤
      stageSurvival i*cappedRebate (stageB i) (stageBaseMass i*(2-r*Real.exp σ)) := by
  let c := conditions B (makeGrid n)
  let a := stageBaseMass i
  let b := stageB i
  let V := stageFactor i
  let ρ := stageSurvival i
  let d := (checkedStageProfile B policy : StageProfile (n*m)).miss i
  let mass := a*(2-r*Real.exp σ)
  let nominal := a*(2-r)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num [r])
  have ha : 0 ≤ a := mul_nonneg hr0 (Real.exp_pos _).le
  have hρ : 0 ≤ ρ := mul_nonneg hr0 (Real.exp_pos _).le
  have hb := stage_breakpoint_bounds i
  have hEnclosure : BinEnclosure (checkedBin i) V a b := cover_date_bin_enclosed hn hd i
  have hRoom := conditions_room_sound B (makeGrid n) h hx hy hTotal
  change 0 ≤ R c.v ∧ R c.v ≤ 1-Real.exp (x+y-1) ∧ _ at hRoom
  have hR : r*Real.exp σ ≤ 1 := by
    unfold r
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hTotal,hσ.2])
  have hMass : mass ≤ nominal := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hσ.1) hr0
    unfold mass nominal
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) ha
  have hEq : stageNominal i = ρ*cappedRebate b nominal :=
    stageNominal_eq_rebate hn hd hG i hb.1 hb.2
  change stageNominal i-d*(Real.exp σ-1) ≤ ρ*cappedRebate b mass
  rw [hEq]
  by_cases hSharp : c.higher
  · have hWin : R ThreeDyadic.window=(5/16:ℝ) := by norm_num [R,value,ThreeDyadic.window,unit]
    have hv := R_order (of_decide_eq_true hSharp : ThreeDyadic.window ≤ c.v)
    rw [hWin] at hv
    have hv' : R c.v ≤ 1-r*Real.exp σ := by
      have he : Real.exp (x+y-1) = r*Real.exp (x+y) := by
        rw [show x+y-1 = -1+(x+y) by ring,Real.exp_add,r]
      have h' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσ.2) hr0
      rw [he] at hRoom
      exact hRoom.2.1.trans (sub_le_sub_left h' _)
    have hStart : b ≤ mass := by
      unfold b stageB stageFactor mass
      have h' : (21/16:ℝ) ≤ 2-r*Real.exp σ := by linarith only [hv,hv']
      split_ifs
      · exact (mul_le_mul_of_nonneg_right h' ha).trans_eq (mul_comm _ _)
      · exact (mul_le_mul_of_nonneg_right (by linarith only [hR] : (1:ℝ)≤2-r*Real.exp σ) ha).trans_eq (mul_comm _ _)
    obtain ⟨hNom₁,hNom₂⟩ := stage_nominal_room hn hd hG i
    have hRhoB : ρ*b=V*r^2 := stageSurvival_mul_B i
    refine two_rival_starting_rebate_sharp hb.1 hb.2 hσ.1 hStart (hMass.trans hNom₂) hNom₁ hNom₂ ?_
    change ρ*b*a*r ≤ R (if c.higher then (checkedBin i).sharp else (checkedBin i).loss)
    rw [if_pos hSharp,hRhoB,mul_comm (V*r^2*a) r]
    exact hEnclosure.sharpHi
  · have hBase : ρ*cappedRebate b a=r^2*b*(2-b) := by
      have hA : a≤b := le_mul_of_one_le_left ha (stage_factor_bounds i).1
      rw [TwoBaseline.cappedRebate_at_small hb.1 hb.2 hA]
      unfold ρ b a
      linear_combination (stageB i*(2-stageB i))*stageSurvival_mul_base i
    refine two_rival_starting_rebate hρ hr0 hr1 hσ.1 hR ?_
    rw [←hEq,hBase,←stageDelta_eq_difference]
    change r/(1-r)*stageDelta i ≤ R (if c.higher then (checkedBin i).sharp else (checkedBin i).loss)
    rw [if_neg hSharp]
    exact hEnclosure.lossHi


noncomputable def checkedSlope (B : Bounds) (i : Fin (n*m)) : ℝ :=
  let bin := checkedBin i
  let c := conditions B (makeGrid n)
  R (capped bin.slope bin.room c.roomLength)

noncomputable def reducedStageDerivative (B : Bounds) (i : Fin (n*m)) : ℝ :=
  let bin := checkedBin i
  let c := conditions B (makeGrid n)
  let q := capped bin.slope bin.room c.roomLength
  R (mul c.v q)/R q

private theorem int_nonneg_of_R_nonneg {d : ℤ} (h : 0 ≤ R d) : 0 ≤ d := by
  have hq : (0:ℚ) ≤ value d := Rat.cast_nonneg.mp h
  unfold value at hq
  have h' := (le_div_iff₀ (by norm_num [unit] : (0:ℚ)<unit)).mp hq
  rw [zero_mul] at h'
  exact_mod_cast h'

theorem cover_date_capped_rate_sound (B : Bounds) (hn : 16 ∣ n)
    (hdvd : (n:ℤ) ∣ ThreeDyadic.unit) (i : Fin (n*m)) (hGrid : (makeGrid n).valid=true)
    {x y : ℝ} (h : B.has x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hTotal : x+y≤1) :
    let c := conditions B (makeGrid n)
    let v := R c.v
    let q := checkedSlope B i
    0 ≤ q ∧ q ≤ stageFactor i*r^2*stageBaseMass i ∧
      q*((1+v)*x+v*y) ≤ stageFactor i*r^2*stageBaseMass i*(2*stageFactor i-stageFactor i*stageB i-(2-r)) := by
  let c := conditions B (makeGrid n)
  let bin := checkedBin i
  let v := R c.v
  let q := checkedSlope B i
  have hRoom := conditions_room_sound B (makeGrid n) h hx hy hTotal
  change 0 ≤ v ∧ v ≤ _ ∧ (1+v)*x+v*y ≤ R c.roomLength at hRoom
  have hLen : 0 ≤ c.roomLength := int_nonneg_of_R_nonneg
    ((add_nonneg (mul_nonneg (by linarith only [hRoom.1]) hx)
      (mul_nonneg hRoom.1 hy)).trans hRoom.2.2)
  have hBound := capped_sound (makeBin_slope_nonneg n (dateBin i).val)
    (valid_bin_room n (dateBin i).val (dateBin i).isLt hGrid) hLen
  change 0 ≤ q ∧ q ≤ R bin.slope ∧ q*R c.roomLength ≤ R bin.room at hBound
  have hBin := cover_date_bin_enclosed hn hdvd i
  exact ⟨hBound.1,hBound.2.1.trans hBin.slopeLo,
    ((mul_le_mul_of_nonneg_left hRoom.2.2 hBound.1).trans hBound.2.2).trans hBin.roomLo⟩

/-- The single downward rounding of the derivative-times-slope is
equivalent to a smaller admissible derivative in both credit rates. -/
theorem checked_stage_rates_real (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (hn : 16 ∣ n) (hd : (n:ℤ) ∣ unit) (i : Fin (n*m))
    (hGrid : (makeGrid n).valid=true) {x y : ℝ} (h : B.has x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hTotal : x+y≤1) :
    let c := conditions B (makeGrid n)
    let v := reducedStageDerivative B i
    let q := checkedSlope B i
    let stage : StageProfile (n*m) := checkedStageProfile B policy
    0 ≤ v ∧ v ≤ R c.v ∧ 0 ≤ q ∧ q ≤ stageSurvival i*stageB i*stageBaseMass i ∧
      q*((1+v)*x+v*y) ≤ stageSurvival i*(stageB i)^2*(3-2*stageB i)-stageNominal i ∧
      stage.commonRate i = 3*(1+v)*q ∧ stage.pairRate i=2*v*q := by
  let c := conditions B (makeGrid n)
  let bin := checkedBin i
  let qZ := capped bin.slope bin.room c.roomLength
  let q := R qZ
  let qv := R (mul c.v qZ)
  let v := qv/q
  have hRoom := conditions_room_sound B (makeGrid n) h hx hy hTotal
  have hCap := cover_date_capped_rate_sound B hn hd i hGrid h hx hy hTotal
  change 0 ≤ R c.v ∧ _ at hRoom
  change 0 ≤ q ∧ q ≤ stageFactor i*r^2*stageBaseMass i ∧
    q*((1+R c.v)*x+R c.v*y) ≤ stageFactor i*r^2*stageBaseMass i*
      (2*stageFactor i-stageFactor i*stageB i-(2-r)) at hCap
  have hq := hCap.1
  have hvZ : 0 ≤ c.v := int_nonneg_of_R_nonneg hRoom.1
  have hqZ : 0 ≤ qZ := int_nonneg_of_R_nonneg hq
  have hqv₀ : 0 ≤ qv := Rat.cast_nonneg.mpr (div_nonneg
    (by exact_mod_cast (Int.ediv_nonneg (Int.mul_nonneg hvZ hqZ) (by norm_num [unit]))) (by norm_num [unit]))
  have hqv : qv ≤ R c.v*q := by
    simpa only [Rat.cast_mul] using (Rat.cast_le (K:=ℝ)).mpr (value_mul_le c.v qZ)
  have hv₀ : 0 ≤ v := div_nonneg hqv₀ hq
  have hv : v ≤ R c.v := by
    rcases eq_or_lt_of_le hq with h0 | hp
    · unfold v
      rw [← h0,div_zero]
      exact hRoom.1
    · exact (div_le_iff₀ hp).mpr hqv
  have hqvEq : v*q=qv := by
    rcases eq_or_lt_of_le hq with h0 | hp
    · have hEq : qv=0 := le_antisymm (by simpa [←h0] using hqv) hqv₀
      rw [← h0,hEq,mul_zero]
    · exact div_mul_cancel₀ _ hp.ne'
  have hRhoB := stageSurvival_mul_B i
  have hCap' := hCap.2.2
  rw [← hRhoB] at hCap'
  have hm : q*((1+v)*x+v*y) ≤ q*((1+R c.v)*x+R c.v*y) :=
    mul_le_mul_of_nonneg_left (by
      nlinarith only [mul_le_mul_of_nonneg_right hv hx,mul_le_mul_of_nonneg_right hv hy]) hq
  have hEq : stageSurvival i*stageB i*stageBaseMass i*
      (2*stageFactor i-stageFactor i*stageB i-(2-r)) =
      stageSurvival i*(stageB i)^2*(3-2*stageB i)-stageNominal i := by
    rw [stageNominal,← hRhoB]
    unfold stageB
    ring
  have hR := stage_rates_sound hvZ hqZ
  change R (commonRate c bin) - R (pairRate c bin) = 3*q+qv ∧ _ at hR
  have hp : R (pairRate c bin)=2*qv := by
    unfold pairRate
    dsimp [R,qv,qZ,ThreeDyadic.value]
    push_cast
    ring
  change 0 ≤ v ∧ v ≤ R c.v ∧ 0 ≤ q ∧ q ≤ _ ∧ q*((1+v)*x+v*y) ≤ _ ∧
    R (commonRate c bin)=3*(1+v)*q ∧ R (pairRate c bin)=2*v*q
  exact ⟨hv₀,hv,hq,(by rw [hRhoB]; exact hCap.2.1),(hm.trans hCap').trans_eq hEq,
    by nlinarith only [hR.1,hp,hqvEq],by nlinarith only [hp,hqvEq]⟩

end SubadditiveProphet.Refined.ThreeRecords
