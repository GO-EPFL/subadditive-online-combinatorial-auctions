import SubadditiveProphet.Refined.TwoStageRebate
import SubadditiveProphet.Refined.BaseTail

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset Filter Topology
open SubadditiveProphet.Schedule (w u w_pos tendsto_r)
open Budgets (lateDates late_survival_average late_survival_sq_average)

noncomputable section

private theorem grid_tail_eq (k m : ℕ) (hk : 1 < k) (hm : m ≤ k) (v : ℚ) :
    (∑ i ∈ lateDates k m, basicRate v i)/(k:ℚ) = finiteBasicTail v k m := by
  let rk := SubadditiveProphet.Schedule.r k
  have hu := late_survival_average hm
  have hu₂ := late_survival_sq_average hk hm
  unfold basicRate
  simp only [← mul_sum,sum_sub_distrib]
  calc
    _ = rk^3/w k*(2*v*((∑ i ∈ lateDates k m,u i)/(k:ℚ)) -
      v^2*rk*((∑ i ∈ lateDates k m,(u i)^2)/(k:ℚ))) := by ring
    _ = _ := by rw [hu,hu₂]; unfold finiteBasicTail; ring

def earlyBasicAverage (k : ℕ) : ℝ :=
  (∑ i ∈ earlyDates k, onGridX0 i)/(k:ℝ)

def fullBreakpointAverage (k : ℕ) : ℝ := (∑ i : Fin k, onGridX i)/(k:ℝ)

private theorem early_eq_prefix (k : ℕ) : earlyDates k = univ \ lateDates k (Schedule.earlyCount k) := by
  apply Finset.ext
  intro i
  simp [earlyDates,lateDates,Schedule.early,Schedule.earlyCount]
  omega

private theorem grid_areas_eq {k : ℕ} (hk : 1 < k) :
    earlyBasicAverage k = ((finiteBasicTail (21/16) k 0 - finiteBasicTail (21/16) k (Schedule.earlyCount k):ℚ):ℝ) ∧
    fullBreakpointAverage k = earlyFactor*earlyBasicAverage k + (finiteBasicTail 1 k (Schedule.earlyCount k):ℝ) := by
  classical
  let m := Schedule.earlyCount k
  have hm : m ≤ k := by unfold m Schedule.earlyCount; omega
  have hsum (v : ℚ) : (∑ i : Fin k,basicRate v i)/(k:ℚ) = finiteBasicTail v k 0 := by
    simpa [lateDates] using grid_tail_eq k 0 hk (by omega) v
  have he (i : Fin k) : i ∈ earlyDates k ↔ Schedule.early i := by simp [earlyDates]
  have hl (i : Fin k) : i ∈ lateDates k m ↔ ¬ Schedule.early i := by
    simp only [Budgets.mem_lateDates,m,Schedule.earlyCount,Schedule.early]
    omega
  have hEarly : earlyBasicAverage k = ((finiteBasicTail (21/16) k 0 - finiteBasicTail (21/16) k m:ℚ):ℝ) := by
    unfold earlyBasicAverage
    have hR : ∀ i ∈ earlyDates k, onGridX0 i = (basicRate (21/16) i:ℝ) := by
      intro i hi
      simp only [onGridX0,firstBasicRebate_eq hk,if_pos ((he i).mp hi)]
    rw [sum_congr rfl hR,early_eq_prefix,← Rat.cast_sum]
    have h := Finset.sum_sdiff (f := basicRate (21/16)) (subset_univ (lateDates k m))
    have h' := congrArg (fun x : ℚ => x/k) h
    rw [add_div, grid_tail_eq k m hk hm, hsum] at h'
    exact_mod_cast (show (∑ i ∈ univ \ lateDates k m,basicRate (21/16) i)/(k:ℚ) =
      finiteBasicTail (21/16) k 0-finiteBasicTail (21/16) k m by linarith only [h'])
  refine ⟨hEarly,?_⟩
  unfold fullBreakpointAverage
  rw [← Finset.sum_sdiff (f := onGridX) (subset_univ (lateDates k m)),add_div]
  have h1 : (∑ i ∈ univ \ lateDates k m, onGridX i)/(k:ℝ) = earlyFactor*earlyBasicAverage k := by
    change (∑ i ∈ univ \ lateDates k (Schedule.earlyCount k), onGridX i)/(k:ℝ) = _
    rw [← early_eq_prefix]
    have hS : ∀ i ∈ earlyDates k, onGridX i = earlyFactor*onGridX0 i := by
      intro i hi
      simp only [onGridX,onGridFactor,if_pos ((he i).mp hi)]
    rw [sum_congr rfl hS,← mul_sum,mul_div_assoc]
    rfl
  have h2 : (∑ i ∈ lateDates k m, onGridX i)/(k:ℝ) = (finiteBasicTail 1 k m:ℝ) := by
    have hS : ∀ i ∈ lateDates k m, onGridX i = (basicRate 1 i:ℝ) := by
      intro i hi
      simp only [onGridX,onGridFactor,onGridX0,firstBasicRebate_eq hk,if_neg ((hl i).mp hi),one_mul]
    rw [sum_congr rfl hS,← Rat.cast_sum]
    exact_mod_cast grid_tail_eq k m hk hm 1
  rw [h1,h2]

private theorem tail_limit {v : ℚ} {a : ℝ} {m : ℕ → ℕ}
    (ha : Tendsto (fun k => ((w k:ℝ)^(m k))) atTop (𝓝 a)) :
    Tendsto (fun k => (finiteBasicTail v k (m k):ℝ)) atTop (𝓝 (basicRebateIntegral (v:ℝ) a r)) := by
  have hw : Tendsto (fun k : ℕ => (w k:ℝ)) atTop (𝓝 1) := by
    simpa [w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  have h := ((tendsto_r.pow 3).div hw one_ne_zero).mul
    (((ha.sub tendsto_r).const_mul (2*(v:ℝ))).sub
    (((ha.pow 2).sub (tendsto_r.pow 2)).mul (tendsto_r.const_mul ((v:ℝ)^2)) |>.div (hw.const_add 1) (by norm_num)))
  simp only [one_add_one_eq_two,div_one] at h
  have hl : r^3 * (2*(v:ℝ)*(a-r) - (a^2-r^2)*((v:ℝ)^2*r)/2) = basicRebateIntegral v a r := by
    unfold basicRebateIntegral
    ring
  rw [← hl]
  convert h using 1
  funext k
  unfold finiteBasicTail
  push_cast
  simp only [Pi.div_apply]
  ring

theorem earlyBasicAverage_limit :
    Tendsto earlyBasicAverage atTop (𝓝 (basicRebateIntegral earlyFactor 1 earlySurvival)) := by
  have hu : Tendsto (fun k : ℕ => (w k:ℝ)^(0:ℕ)) atTop (𝓝 1) := by simp
  have hv : Tendsto (fun k : ℕ => (w k:ℝ)^(Schedule.earlyCount k)) atTop (𝓝 earlySurvival) := by
    simpa [Schedule.earlyProduct] using Schedule.earlyProduct_tendsto
  have h := (tail_limit (v := 21/16) hu).sub (tail_limit (v := 21/16) hv)
  have hEq : basicRebateIntegral ((21/16:ℚ):ℝ) 1 r-
      basicRebateIntegral ((21/16:ℚ):ℝ) earlySurvival r = basicRebateIntegral earlyFactor 1 earlySurvival := by
    unfold basicRebateIntegral earlyFactor window
    push_cast
    ring
  rw [hEq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [← Rat.cast_sub,(grid_areas_eq (by omega : 1<k)).1]

theorem fullBreakpointAverage_limit : Tendsto fullBreakpointAverage atTop (𝓝 firstRebateIntegral) := by
  have hv : Tendsto (fun k : ℕ => (w k:ℝ)^(Schedule.earlyCount k)) atTop (𝓝 earlySurvival) := by
    simpa [Schedule.earlyProduct] using Schedule.earlyProduct_tendsto
  have h := (earlyBasicAverage_limit.const_mul earlyFactor).add (tail_limit (v := 1) hv)
  have hEq : earlyFactor*basicRebateIntegral earlyFactor 1 earlySurvival+
      basicRebateIntegral ((1:ℚ):ℝ) earlySurvival r = firstRebateIntegral := by
    unfold basicRebateIntegral firstRebateIntegral firstBreakpointIntegral
    norm_num
    ring
  rw [hEq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  exact (grid_areas_eq (show 1 < k by omega)).2.symm

end

end SubadditiveProphet.Refined.TwoBaseline
