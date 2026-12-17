import SubadditiveProphet.Refined.TwoStageRebate
import SubadditiveProphet.Refined.TwoBinGeometry
import SubadditiveProphet.Construction.SurvivalLimit
import Mathlib.Topology.UniformSpace.HeineCantor

namespace SubadditiveProphet.Refined.TwoBaseline

open Filter Topology
open SubadditiveProphet.Schedule (w u a lam w_pos w_lt_one lam_mul_u_mul_w tendsto_r)

noncomputable section

private def prefactor (k : ℕ) : ℝ := (SubadditiveProphet.Schedule.r k:ℝ)^2 / (w k:ℝ)

private theorem prefactor_limit : Tendsto prefactor atTop (𝓝 (r^2)) := by
  have hw : Tendsto (fun k : ℕ => (w k:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
    simpa [w] using h
  unfold prefactor
  simpa [Pi.div_def] using (tendsto_r.pow 2).div hw one_ne_zero

private theorem scale_identity {k : ℕ} (hk : 1 < k) (i : Fin k) :
    (lam i:ℝ)*(a i:ℝ) = prefactor k := by
  have hh : (lam i:ℝ)*(u i:ℝ)*(w k:ℝ) = (SubadditiveProphet.Schedule.r k:ℝ) := by
    exact_mod_cast lam_mul_u_mul_w i
  have hw : (w k:ℝ) ≠ 0 := by exact_mod_cast (w_pos hk).ne'
  unfold prefactor a
  push_cast
  apply (eq_div_iff hw).mpr
  linear_combination (SubadditiveProphet.Schedule.r k:ℝ)*hh

private def coeff (F : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let b := F*p.2
  (p.1*b*(2-b), F*p.1*b*(2-b), p.1*F*p.2, p.1*F*b*(1-b))

private theorem coeff_continuous (F : ℝ) : Continuous (coeff F) := by
  unfold coeff
  fun_prop

private theorem grid_coeff {k : ℕ} (hk : 1 < k) (i : Fin k) :
    coeff (onGridFactor i) (prefactor k, (a i:ℝ)) =
      (onGridX0 i, onGridX i, onGridSlope i, onGridRoom i) := by
  have h := scale_identity hk i
  have hb := onGridFactor_mul_a i
  unfold coeff onGridX onGridSlope onGridRoom
  dsimp only
  rw [← h, onGridX0_eq]
  conv_rhs => rw [hb]
  ext <;> simp only <;> ring

private theorem ref_coeff (b : Bool) (s : ℝ) :
    coeff (dateFactor b) (r^2, baseMass s) =
      (basicRebate b s, breakpointRebate b s, incrementSlope b s, incrementRoom b s) := by
  unfold coeff breakpointRebate incrementSlope incrementRoom
  simp only [basicRebate,breakpointMass]
  ext
  all_goals try rfl
  all_goals ring

private theorem mass_close :
    ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ i : Fin k, |(a i:ℝ) - baseMass ((i.val:ℝ)/k)| < ε := by
  obtain ⟨d,hd,hSurvival⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 1
  let e (k : ℕ) := |(SubadditiveProphet.Schedule.r k:ℝ)-r| + r*|d k|
  have hr : 0 ≤ r := (Real.exp_pos (-1)).le
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_r.sub_const r).abs.add (hd.abs.const_mul r)
  intro ε hε
  filter_upwards [hSurvival,he.eventually_lt_const hε,eventually_ge_atTop 2] with k hS hE hk i
  let R : ℝ := SubadditiveProphet.Schedule.r k
  let U : ℝ := u i
  let v := Real.exp (-((i.val:ℝ)/k))
  have hu₀ : 0 ≤ U := by
    change 0 ≤ (((w k)^i.val:ℚ):ℝ)
    exact_mod_cast pow_nonneg (w_pos (by omega)).le i.val
  have hu₁ : U ≤ 1 := by
    dsimp [U]
    exact_mod_cast SubadditiveProphet.Schedule.u_le_one (show 1 < k by omega) i
  have h := (hS i.val (by simp [i.isLt.le])).trans (le_abs_self (d k))
  have hv : |U-v| ≤ |d k| := by simpa only [U,u,v,Rat.cast_pow,neg_div] using h
  have hcast : (a i:ℝ) = R*U := by unfold a R U; push_cast; rfl
  rw [hcast]
  change |R*U-r*v| < ε
  calc
    _ = |(R-r)*U+r*(U-v)| := by congr 1; ring
    _ ≤ |(R-r)*U| + |r*(U-v)| := abs_add_le ..
    _ ≤ e k := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu₀,abs_of_nonneg hr]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu₁) (mul_le_mul_of_nonneg_left hv hr)
    _ < ε := hE

/-- At the left endpoint of each finite stage, all four coefficients of the
exact rational rebate schedule converge uniformly to the checker formulas. -/
theorem uniform_grid_coefficients :
    ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ (i : Fin k) (b : Bool), (b = true ↔ Schedule.early i) →
        |onGridX0 i - basicRebate b ((i.val:ℝ)/k)| < ε ∧
        |onGridX i - breakpointRebate b ((i.val:ℝ)/k)| < ε ∧
        |onGridSlope i - incrementSlope b ((i.val:ℝ)/k)| < ε ∧
        |onGridRoom i - incrementRoom b ((i.val:ℝ)/k)| < ε := by
  intro ε hε
  let K := Set.Icc (0:ℝ) 4 ×ˢ Set.Icc (0:ℝ) 1
  have hc (b : Bool) := (isCompact_Icc.prod isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous
    (coeff_continuous (dateFactor b)).continuousOn
  obtain ⟨d₀,hd₀,h₀⟩ := Metric.uniformContinuousOn_iff.mp (hc false) ε hε
  obtain ⟨d₁,hd₁,h₁⟩ := Metric.uniformContinuousOn_iff.mp (hc true) ε hε
  let d := min d₀ d₁
  have hd : 0 < d := lt_min hd₀ hd₁
  have hr : 0 < r ∧ r ≤ 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by norm_num)⟩
  have hr₄ : r^2 < 4 := by nlinarith only [hr.1,hr.2, mul_nonneg hr.1.le (sub_nonneg.mpr hr.2)]
  have hP := prefactor_limit.eventually_lt_const hr₄
  have hClose : ∀ᶠ k : ℕ in atTop, |prefactor k-r^2| < d := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp prefactor_limit d hd)
  filter_upwards [hP,hClose,mass_close d hd,eventually_ge_atTop 2] with k hP hP' hA hk i b hb
  have hgrid : (prefactor k,(a i:ℝ)) ∈ K := by
    have hw : (0:ℝ) ≤ w k := by exact_mod_cast (w_pos (show 1<k by omega)).le
    have ha₀ : (0:ℝ) ≤ a i := by
      change 0 ≤ (((w k)^k*(w k)^i.val:ℚ):ℝ)
      push_cast
      positivity
    have ha₁ : (a i:ℝ) ≤ 1 := by
      have h := SubadditiveProphet.Schedule.a_le_r (show 1 < k by omega) i
      have hw₀ := (w_pos (show 1 < k by omega)).le
      have hw₁ := (w_lt_one (show 0 < k by omega)).le
      exact_mod_cast h.trans (pow_le_one₀ hw₀ hw₁)
    exact ⟨⟨div_nonneg (sq_nonneg _) hw,hP.le⟩,⟨ha₀,ha₁⟩⟩
  have hreference : (r^2,baseMass ((i.val:ℝ)/k)) ∈ K := by
    have hs : Real.exp (-((i.val:ℝ)/k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact ⟨⟨sq_nonneg _,hr₄.le⟩,⟨mul_nonneg hr.1.le (Real.exp_pos _).le,
      (mul_le_of_le_one_right hr.1.le hs).trans hr.2⟩⟩
  have hD : dist (prefactor k,(a i:ℝ)) (r^2,baseMass ((i.val:ℝ)/k)) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    simpa only [Real.dist_eq] using And.intro hP' (hA i)
  have hF : onGridFactor i = dateFactor b := by
    cases b <;> simp [onGridFactor,dateFactor] at hb ⊢ <;> simp [hb]
  have h : dist (coeff (dateFactor b) (prefactor k,(a i:ℝ)))
      (coeff (dateFactor b) (r^2,baseMass ((i.val:ℝ)/k))) < ε := by
    cases b
    · exact h₀ _ hgrid _ hreference (hD.trans_le (min_le_left _ _))
    · exact h₁ _ hgrid _ hreference (hD.trans_le (min_le_right _ _))
  rw [← hF,grid_coeff (show 1 < k by omega),hF,ref_coeff] at h
  simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff] using h

end

end SubadditiveProphet.Refined.TwoBaseline
