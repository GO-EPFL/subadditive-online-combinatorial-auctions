import SubadditiveProphet.Refined.ThreeFiniteLossLedger
import SubadditiveProphet.Refined.TwoCoefficientLimit
import SubadditiveProphet.Refined.TwoStageAreas

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology
open scoped BigOperators

variable {k : ℕ}

noncomputable def nominalStageRebate (i : Fin k) : ℝ :=
  let V : ℝ := if Schedule.early i then 21/16 else 1
  let a := r*Real.exp (-((i.val:ℝ)/k))
  let b := V*a
  V*r^2*(b*(1-b)+a*(2-r))

private theorem normalized_difference_le {k : ℕ} (hk : 0<k) (D : Finset (Fin k))
    (f g : Fin k → ℝ) {ε : ℝ} (he : 0≤ε) (h : ∀ i ∈ D, |f i-g i|≤ε) :
    |normalizedDateSum D f-normalizedDateSum D g|≤ε := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hc : D.card≤k := by simpa using card_le_univ D
  have hPaid := mul_le_mul_of_nonneg_right (show (D.card:ℝ)≤k by exact_mod_cast hc) he
  have hSum := sum_le_sum (s := D) (fun i hi => (abs_le.mp (h i hi)).2)
  have hLow := sum_le_sum (s := D) (fun i hi => (abs_le.mp (h i hi)).1)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hSum hLow
  unfold normalizedDateSum
  rw [← sub_div,abs_div,abs_of_nonneg hkR.le,div_le_iff₀ hkR]
  exact abs_le.mpr ⟨by nlinarith only [hLow,hPaid],by nlinarith only [hSum,hPaid]⟩

private theorem tendsto_of_uniform_normalized {f g : ℕ → ℝ} {L : ℝ}
    (hG : Tendsto g atTop (𝓝 L))
    (h : ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, |f k-g k| ≤ ε) :
    Tendsto f atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),Metric.tendsto_nhds.mp hG (ε/2) (by positivity)] with k h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  exact (abs_sub_le (f k) (g k) L).trans_lt (by linarith only [h₁,h₂])

private noncomputable def smoothSurvivalAvg (D : ∀ k : ℕ, Finset (Fin k)) (k : ℕ) : ℝ :=
  normalizedDateSum (D k) (fun i => Real.exp (-((i.val:ℝ)/k)))

private noncomputable def finiteSurvivalAvg (D : ∀ k : ℕ, Finset (Fin k)) (k : ℕ) : ℝ :=
  normalizedDateSum (D k) (fun i => (SubadditiveProphet.Schedule.u i:ℝ))

private theorem smooth_survival_avg_limit (D : ∀ k : ℕ, Finset (Fin k)) {L : ℝ}
    (h : Tendsto (finiteSurvivalAvg D) atTop (𝓝 L)) :
    Tendsto (smoothSurvivalAvg D) atTop (𝓝 L) := by
  apply tendsto_of_uniform_normalized h
  obtain ⟨e,he,hSurv⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 1
  intro ε hε
  have hSmall := he.eventually_lt_const hε
  filter_upwards [hSmall,hSurv,eventually_ge_atTop 1] with k hSmall hS hk
  apply normalized_difference_le hk _ _ _ hε.le
  intro i hi
  have hS' := hS i.val (by simp [i.isLt.le])
  unfold SubadditiveProphet.Schedule.u
  rw [abs_sub_comm,Rat.cast_pow]
  simpa only [neg_div] using hS'.trans hSmall.le

private theorem all_smooth_survival_limit :
    Tendsto (smoothSurvivalAvg (fun _ => univ)) atTop (𝓝 c) := by
  apply smooth_survival_avg_limit
  have he (k : ℕ) : finiteSurvivalAvg (fun _ => univ) k = (SubadditiveProphet.Schedule.c k:ℝ) := by
    unfold finiteSurvivalAvg normalizedDateSum
    have h := congrArg (fun x : ℚ => (x:ℝ)) (SubadditiveProphet.Schedule.average_u k)
    push_cast at h
    exact h
  rw [show finiteSurvivalAvg (fun _ => univ) = (fun k => (SubadditiveProphet.Schedule.c k:ℝ)) from funext he]
  simpa [SubadditiveProphet.Schedule.c,c] using
    (tendsto_const_nhds (x := (1:ℝ))).sub SubadditiveProphet.Schedule.tendsto_r

private abbrev lateWindow (k : ℕ) := SubadditiveProphet.Budgets.lateDates k (Schedule.earlyCount k)

private theorem late_smooth_survival_limit :
    Tendsto (smoothSurvivalAvg lateWindow) atTop (𝓝 (earlySurvival-r)) := by
  apply smooth_survival_avg_limit
  have he (k : ℕ) : finiteSurvivalAvg lateWindow k =
      (Schedule.earlyProduct k:ℝ)-(SubadditiveProphet.Schedule.r k:ℝ) := by
    have hCount : Schedule.earlyCount k≤k := by unfold Schedule.earlyCount; omega
    unfold finiteSurvivalAvg normalizedDateSum lateWindow
    have h := congrArg (fun x : ℚ => (x:ℝ)) (SubadditiveProphet.Budgets.late_survival_average hCount)
    push_cast at h
    simpa only [Schedule.earlyProduct,Rat.cast_pow] using h
  rw [show finiteSurvivalAvg lateWindow = _ from funext he]
  exact Schedule.earlyProduct_tendsto.sub SubadditiveProphet.Schedule.tendsto_r

private noncomputable def smoothBreakpointAvg (k : ℕ) : ℝ :=
  normalizedDateSum univ (fun i : Fin k =>
    TwoBaseline.breakpointRebate (decide (Schedule.early i)) ((i.val:ℝ)/k))

private theorem smooth_breakpoint_avg_limit : Tendsto smoothBreakpointAvg atTop (𝓝 firstRebateIntegral) := by
  apply tendsto_of_uniform_normalized TwoBaseline.fullBreakpointAverage_limit
  intro ε hε
  filter_upwards [TwoBaseline.uniform_grid_coefficients ε hε,eventually_ge_atTop 1] with k hC hk
  apply normalized_difference_le hk _ _ _ hε.le
  intro i hi
  rw [abs_sub_comm]
  exact (hC i (decide (Schedule.early i)) decide_eq_true_iff).2.1.le

theorem nominalStageRebate_eq (i : Fin k) :
    nominalStageRebate i =
      TwoBaseline.breakpointRebate (decide (Schedule.early i)) ((i.val:ℝ)/k) +
      r^3*(if Schedule.early i then earlyFactor*(1+c-earlyFactor) else c)*
        Real.exp (-((i.val:ℝ)/k)) := by
  unfold nominalStageRebate TwoBaseline.breakpointRebate TwoBaseline.basicRebate
    TwoBaseline.breakpointMass TwoBaseline.dateFactor TwoBaseline.baseMass earlyFactor window c
  by_cases h : Schedule.early i <;> simp [h] <;> ring

/-- The actual mesh's nominal stage rebate converges to the constant used
by the paper's three-record budget. -/
theorem nominalStageRebate_average_limit :
    Tendsto (fun k => normalizedDateSum univ (nominalStageRebate (k := k))) atTop (𝓝 twoRivalIntegral) := by
  let A := earlyFactor*(1+c-earlyFactor)
  have hEq (k : ℕ) : normalizedDateSum univ (nominalStageRebate (k := k)) =
      smoothBreakpointAvg k+
        r^3*(A*(smoothSurvivalAvg (fun _ => univ) k-smoothSurvivalAvg lateWindow k)+
          c*smoothSurvivalAvg lateWindow k) := by
    classical
    unfold smoothBreakpointAvg smoothSurvivalAvg normalizedDateSum
    have hLate (i : Fin k) : i∈lateWindow k ↔ ¬Schedule.early i := by
      simp only [lateWindow,SubadditiveProphet.Budgets.mem_lateDates,Schedule.early,Schedule.earlyCount]
      omega
    have he (i : Fin k) :
        nominalStageRebate i =
          TwoBaseline.breakpointRebate (decide (Schedule.early i)) ((i.val:ℝ)/k) +
          r^3*(A*Real.exp (-((i.val:ℝ)/k))+
             if i∈lateWindow k then (c-A)*Real.exp (-((i.val:ℝ)/k)) else 0) := by
      rw [nominalStageRebate_eq]
      by_cases h : Schedule.early i
      · have hNot : i∉lateWindow k := fun hi => (hLate i).mp hi h
        simp [h,hNot,A]
        ring
      · have hYes : i∈lateWindow k := (hLate i).mpr h
        simp [h,hYes,A]
        ring
    simp_rw [he]
    simp only [sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter]
    ring
  simp_rw [hEq]
  have h := smooth_breakpoint_avg_limit.add
    ((((all_smooth_survival_limit.sub late_smooth_survival_limit).const_mul A).add
      (late_smooth_survival_limit.const_mul c)).const_mul (r^3))
  have hL : firstRebateIntegral+r^3*(A*(c-(earlySurvival-r))+c*(earlySurvival-r)) =
      twoRivalIntegral := by unfold A twoRivalIntegral c; ring
  exact hL ▸ h

end SubadditiveProphet.Refined.ThreeRecords
