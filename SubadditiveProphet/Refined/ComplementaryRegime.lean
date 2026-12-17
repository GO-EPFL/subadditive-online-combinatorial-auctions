import SubadditiveProphet.Refined.ComplementaryGrid
import SubadditiveProphet.Construction.SurvivalLimit
import SubadditiveProphet.Refined.Rebates

namespace SubadditiveProphet.Refined
open Finset Filter Topology Budgets.Interval Box
open SubadditiveProphet.Schedule (w)
noncomputable section

structure ComplementaryRegime (k : ℕ) : Prop where
  large : 10^15 ≤ k
  r_lower : (3678/10000:ℚ) ≤ SubadditiveProphet.Schedule.r k
  r_upper : SubadditiveProphet.Schedule.r k ≤ 368/1000
  early_tail : SubadditiveProphet.Schedule.r k*Schedule.earlyProduct k ≤ 27/100
  small_overlap : (9394/10000:ℚ) ≤ (w k)^(k/16)

private theorem short_survival_lower : (93941/100000:ℝ) < Real.exp (-(1/16:ℝ)) := by
  have h := contains_expPoint (-1/16) 10 (by decide) (by norm_num)
  have hp := (h.sub (contains_pt (93941/100000))).pos (by decide +kernel)
  norm_num at hp ⊢
  linarith only [hp]

theorem eventual_complementaryRegime : ∀ᶠ k : ℕ in atTop, ComplementaryRegime k := by
  have hR₁ : ((3678/10000:ℚ):ℝ) < r := by
    exact sub_pos.mp ((r_enclosed.sub (contains_pt (3678/10000))).pos (by decide +kernel))
  have hR₂ : r < ((368/1000:ℚ):ℝ) := by
    exact sub_pos.mp (((contains_pt (368/1000)).sub r_enclosed).pos (by decide +kernel))
  have hE : r*earlySurvival < ((27/100:ℚ):ℝ) := by
    exact sub_pos.mp (((contains_pt (27/100)).sub (r_enclosed.mul early_survival_enclosed)).pos (by decide +kernel))
  have hTail := SubadditiveProphet.Schedule.tendsto_r.mul Schedule.earlyProduct_tendsto
  obtain ⟨a,ha,hA⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 2
  have he : ∀ᶠ k in atTop, a k < (1/100000:ℝ) := ha.eventually_lt_const (by norm_num)
  filter_upwards [eventually_ge_atTop (10^15),SubadditiveProphet.Schedule.tendsto_r.eventually_const_lt hR₁,
    SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hR₂,hTail.eventually_lt_const hE,hA,he]
    with k hk hRlo hRhi hTail hA hea
  refine ⟨hk, (Rat.cast_le (K := ℝ)).mp hRlo.le,(Rat.cast_le (K := ℝ)).mp hRhi.le,?_,?_⟩
  · exact (Rat.cast_le (K := ℝ)).mp (by simpa only [Rat.cast_mul] using hTail.le)
  have hk₀ : 0 < k := by omega
  have hlo := (abs_le.mp (hA (k/16) (by omega))).1
  have hFloor : (16:ℝ)*((k/16:ℕ):ℝ) ≤ k := by exact_mod_cast (show 16*(k/16) ≤ k by omega)
  have hTime : - (1/16:ℝ) ≤ -((k/16:ℕ):ℝ)/(k:ℝ) := by
    apply (le_div_iff₀ (show (0:ℝ) < k by exact_mod_cast hk₀)).mpr
    linarith only [hFloor]
  have hExp := short_survival_lower.trans_le (Real.exp_le_exp.mpr hTime)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_pow]
  norm_num at hExp hea ⊢
  linarith only [hExp,hea,hlo]

theorem ComplementaryRegime.hk {k : ℕ} (H : ComplementaryRegime k) : 1 < k := by
  have := H.large
  omega

theorem eventual_average_breakpoint_le : ∀ᶠ k : ℕ in atTop,
    averageEarlyBreakpoint k+averageLateBreakpoint k ≤ (2/5:ℚ) := by
  let UE := ((contains_pt (21/16)).mul r_enclosed).mul ((contains_pt 1).sub early_survival_enclosed)
  let UL := r_enclosed.mul (early_survival_enclosed.sub r_enclosed)
  have h := ((contains_pt (2/5)).sub (UE.add UL)).pos (by decide +kernel)
  have hv : earlyFactor = ((21/16:ℚ):ℝ) := by norm_num [earlyFactor,window]
  have hAvg : earlyMassIntegral+lateMassIntegral < ((2/5:ℚ):ℝ) := by
    apply sub_pos.mp
    simpa only [earlyMassIntegral,lateMassIntegral,hv,Rat.cast_one] using h
  have hAv := (averageEarlyBreakpoint_tendsto.add averageLateBreakpoint_tendsto).eventually_lt_const hAvg
  filter_upwards [hAv] with k hk
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add]
  exact hk.le

theorem ComplementaryRegime.r_square {k : ℕ} (H : ComplementaryRegime k) :
    (13527/100000:ℚ) ≤ (SubadditiveProphet.Schedule.r k)^2 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 3678/10000) H.r_lower 2
  norm_num at h ⊢
  linarith only [h]

theorem ComplementaryRegime.breakpoint {k : ℕ} (H : ComplementaryRegime k) (i : Fin k) :
    (135/1000:ℚ) ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 483/1000 := by
  have hw := SubadditiveProphet.Schedule.w_pos H.hk
  have hw' := SubadditiveProphet.Schedule.w_lt_one (show 0 < k by have := H.hk; omega)
  have hU : SubadditiveProphet.Schedule.r k ≤ SubadditiveProphet.Schedule.u i :=
    pow_le_pow_of_le_one hw.le hw'.le i.isLt.le
  have hA := mul_le_mul_of_nonneg_left hU (show 0 ≤ SubadditiveProphet.Schedule.r k by have := H.r_lower; linarith)
  have hA' := SubadditiveProphet.Schedule.a_le_r H.hk i
  have hEarly := Schedule.a_le_breakpoint H.hk i
  constructor
  · have hSquare := H.r_square
    unfold SubadditiveProphet.Schedule.a at hEarly
    rw [pow_two] at hSquare
    linarith only [hSquare,hA,hEarly]
  · unfold Schedule.breakpoint
    split_ifs with he
    · have h := mul_le_mul_of_nonneg_right (hA'.trans H.r_upper) (show (0:ℚ) ≤ 21/16 by norm_num)
      norm_num at h ⊢
      exact h
    · rw [mul_one]
      exact hA'.trans (H.r_upper.trans (by norm_num))

theorem ComplementaryRegime.breakpoint_late {k : ℕ} (H : ComplementaryRegime k) (i : Fin k)
    (hi : ¬Schedule.early i) : Schedule.breakpoint i ≤ 27/100 := by
  have hI : Schedule.earlyCount k ≤ i.val := by
    unfold Schedule.early Schedule.earlyCount at *
    omega
  have hw := SubadditiveProphet.Schedule.w_pos H.hk
  have hw' := SubadditiveProphet.Schedule.w_lt_one (show 0 < k by have := H.hk; omega)
  have hU : SubadditiveProphet.Schedule.u i ≤ Schedule.earlyProduct k := pow_le_pow_of_le_one hw.le hw'.le hI
  rw [Schedule.breakpoint,if_neg hi,mul_one,SubadditiveProphet.Schedule.a]
  exact (mul_le_mul_of_nonneg_left hU (show 0 ≤ SubadditiveProphet.Schedule.r k by have := H.r_lower; linarith)).trans H.early_tail

end
end SubadditiveProphet.Refined
