import SubadditiveProphet.Construction.Schedule
import SubadditiveProphet.Constants
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace SubadditiveProphet.Schedule
open Filter Topology

theorem tendsto_r : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 SubadditiveProphet.r) := by
  simpa [r,w,SubadditiveProphet.r, sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-1)

theorem date_limit : Tendsto (fun n : ℕ => ((91*n/500 : ℕ) : ℝ)/n)
    atTop (𝓝 SubadditiveProphet.T) := by
  have hl : Tendsto (fun n : ℕ => SubadditiveProphet.T-1/(n:ℝ)) atTop (𝓝 SubadditiveProphet.T) := by
    simpa using (tendsto_const_nhds (x := SubadditiveProphet.T)).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk : (0:ℝ) < n := by exact_mod_cast hn
    have hh : (91:ℝ)*n < 500*(((91*n/500 : ℕ):ℝ)+1) := by
      exact_mod_cast (show 91*n < 500*(91*n/500+1) by omega)
    unfold SubadditiveProphet.T
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hk : (0:ℝ) < n := by exact_mod_cast hn
    have hh : 500*(((91*n/500 : ℕ):ℝ)) ≤ 91*(n:ℝ) := by
      exact_mod_cast (show 500*(91*n/500) ≤ 91*n by omega)
    unfold SubadditiveProphet.T
    field_simp
    linarith

theorem tendsto_expT : Tendsto (fun n => (expT n : ℝ)) atTop (𝓝 earlyExp) := by
  have hr : SubadditiveProphet.r ≠ 0 := (Real.exp_pos _).ne'
  have h := tendsto_r.rpow date_limit (Or.inl hr)
  have he : SubadditiveProphet.r ^ SubadditiveProphet.T = earlyExp := by
    rw [SubadditiveProphet.r, ← Real.exp_mul]; simp [earlyExp]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hw : 0 ≤ ((w n : ℚ):ℝ) := by
    simp only [w,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num) hn').trans_eq (by norm_num))
  simp only [r,expT,Rat.cast_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  rw [show (n:ℝ)*(((91*n/500:ℕ):ℝ)/n) = ((91*n/500:ℕ):ℝ) by field_simp, Real.rpow_natCast]

theorem eventually_slice_parameters :
    ∀ᶠ k : ℕ in atTop, 1 < k ∧ r k ≤ 2/5 ∧ 3/4 ≤ expT k := by
  have hr : SubadditiveProphet.r < ((2/5 : ℚ) : ℝ) := by norm_num; linarith [r_coarse.2]
  have he : ((3/4 : ℚ) : ℝ) < earlyExp := by norm_num; linarith [earlyExp_coarse.1]
  filter_upwards [eventually_ge_atTop 2, tendsto_r.eventually_lt_const hr,
    tendsto_expT.eventually_const_lt he] with k hk hk' ht
  exact ⟨hk, Rat.cast_le.mp hk'.le, Rat.cast_le.mp ht.le⟩

theorem tendsto_opening : Tendsto (fun n => (opening n : ℝ)) atTop (𝓝 SubadditiveProphet.opening) := by
  let F (p : ℝ × ℝ) :=
    let a := p.1
    let c := 1-a
    let e := p.2
    let h := a^3*c^3/4 + (7/25*a^3*c*e*(1-e))*(91/500)
    c+a*c^2-(2*a^3*c-a^4*(1-a^2)/2)-3*(a^3*c^2)-4*h-22/10^7+8703/10^8
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hl := hc.continuousAt.tendsto.comp (tendsto_r.prodMk_nhds tendsto_expT)
  have src (n : ℕ) : F ((r n:ℝ),(expT n:ℝ)) = (opening n : ℝ) := by
    simp [F,opening,boost,c]
    ring
  have tgt : F (SubadditiveProphet.r,earlyExp) = SubadditiveProphet.opening := by
    unfold SubadditiveProphet.opening U b Z dbar H SubadditiveProphet.boost SubadditiveProphet.c
      b₂ beta SubadditiveProphet.T
    dsimp [F]
  rw [← tgt]
  exact hl.congr fun n => src n

end SubadditiveProphet.Schedule
