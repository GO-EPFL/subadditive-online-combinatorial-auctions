import SubadditiveProphet.Budgets.SelectorGrid
import SubadditiveProphet.Budgets.TwoStepSelector
import SubadditiveProphet.Construction.SliceSchedule
import SubadditiveProphet.Construction.SurvivalLimit

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Filter Topology
noncomputable section

/-- The finite boost evaluated at a survival value rather than a stage. -/
def finiteEarlyY (k : ℕ) (u : ℚ) : ℚ :=
  Schedule.w k*((1-u)/2+(7/25)*Schedule.expT k*(1-Schedule.expT k)/u)

/-- Finite analogue of the target row length on the early window. -/
def finiteEarlyP (k : ℕ) (u : ℚ) : ℚ :=
  let Y := finiteEarlyY k u
  let C := Schedule.c k
  Y/2+Y^2/(8*C)+Y^3/(16*C^2)+5*Y^4/(128*C^3)

theorem finiteEarlyP_stage {k : ℕ} (hk : 1 < k) (i : Fin k) (hi : Schedule.early i) :
    finiteEarlyP k (Schedule.u i) = Schedule.vertexFraction i := by
  unfold Schedule.vertexFraction finiteEarlyP finiteEarlyY
  rw [if_pos hi,Schedule.normalizedBump_eq hk i,if_pos hi]

theorem finiteEarlyY_nonneg {k : ℕ} (hk : 1 < k) {u : ℚ} (hu : 0 < u) (hu' : u ≤ 1) :
    0 ≤ finiteEarlyY k u := by
  have hw := Schedule.w_pos hk
  have hw' : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have hp : 0 ≤ Schedule.expT k := pow_nonneg hw.le _
  have hp' : Schedule.expT k ≤ 1 := pow_le_one₀ hw.le hw'
  unfold finiteEarlyY
  exact mul_nonneg hw.le (add_nonneg (div_nonneg (sub_nonneg.mpr hu') (by norm_num))
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) (sub_nonneg.mpr hp')) hu.le))

theorem finiteEarlyP_nonneg {k : ℕ} (hk : 1 < k) {u : ℚ} (hu : 0 < u) (hu' : u ≤ 1) :
    0 ≤ finiteEarlyP k u := by
  have hY := finiteEarlyY_nonneg hk hu hu'
  have hC := Schedule.c_pos hk
  unfold finiteEarlyP
  positivity

theorem finiteEarlyY_antitone {k : ℕ} (hk : 1 < k) {u v : ℚ} (hu : 0 < u) (h : u ≤ v) :
    finiteEarlyY k v ≤ finiteEarlyY k u := by
  have hw := Schedule.w_pos hk
  have hw' : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have hp : 0 ≤ Schedule.expT k := pow_nonneg hw.le _
  have hp' : Schedule.expT k ≤ 1 := pow_le_one₀ hw.le hw'
  have hc : 0 ≤ (7/25)*Schedule.expT k*(1-Schedule.expT k) :=
    mul_nonneg (mul_nonneg (by norm_num) hp) (sub_nonneg.mpr hp')
  unfold finiteEarlyY
  exact mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (sub_le_sub_left h _) (by norm_num))
    (div_le_div_of_nonneg_left hc hu h)) hw.le

theorem finiteEarlyP_antitone {k : ℕ} (hk : 1 < k) {u v : ℚ} (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1) :
    finiteEarlyP k v ≤ finiteEarlyP k u := by
  have hY := finiteEarlyY_antitone hk hu h
  have hY0 := finiteEarlyY_nonneg hk (hu.trans_le h) hv
  have hC := Schedule.c_pos hk
  unfold finiteEarlyP
  dsimp only
  exact add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right hY (by norm_num))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hY0 hY 2) (by positivity)))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hY0 hY 3) (by positivity)))
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0 hY 4) (by norm_num)) (by positivity))

theorem finiteEarlyY_tendsto {s : ℝ} {u : ℕ → ℚ}
    (hu : Tendsto (fun k => (u k:ℝ)) atTop (𝓝 (Real.exp (-s)))) :
    Tendsto (fun k => (finiteEarlyY k (u k):ℝ)) atTop (𝓝 (earlyY s)) := by
  have hw : Tendsto (fun k => (Schedule.w k:ℝ)) atTop (𝓝 1) := by
    simpa [Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  have hC := ((Schedule.tendsto_expT.const_mul (7/25:ℝ)).mul
    (Schedule.tendsto_expT.const_sub (1:ℝ))).div hu (Real.exp_pos _).ne'
  have h := hw.mul (((hu.const_sub (1:ℝ)).div_const (2:ℝ)).add hC)
  convert h using 1
  · funext k
    unfold finiteEarlyY
    push_cast
    rfl
  · simp [earlyY]
    rfl

theorem finiteEarlyP_tendsto {s : ℝ} {u : ℕ → ℚ}
    (hu : Tendsto (fun k => (u k:ℝ)) atTop (𝓝 (Real.exp (-s)))) :
    Tendsto (fun k => (finiteEarlyP k (u k):ℝ)) atTop (𝓝 (rowLength s)) := by
  have hC : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)
  have hc : 0 < c := by unfold c; linarith [r_coarse.2]
  have hy := finiteEarlyY_tendsto hu
  have h := ((hy.div_const (2:ℝ)).add ((hy.pow 2).div (hC.const_mul (8:ℝ)) (by positivity))).add
    ((hy.pow 3).div ((hC.pow 2).const_mul (16:ℝ)) (by positivity))
  have hp := h.add (((hy.pow 4).const_mul (5:ℝ)).div ((hC.pow 3).const_mul (128:ℝ)) (by positivity))
  convert hp using 1
  · funext k
    unfold finiteEarlyP
    push_cast
    rfl
  · exact rfl

/-- The finite survival profile at any fixed bin endpoint converges to the
continuous survival at that endpoint. -/
theorem bin_survival_tendsto {bins : ℕ} (hb : 0 < bins) (g : ℕ) (hg : g ≤ bins) :
    Tendsto (fun k : ℕ => ((Schedule.w k : ℝ)^(g*earlyBinSize k bins))) atTop
      (𝓝 (Real.exp (-((g:ℝ)*(T/(bins:ℝ)))))) := by
  obtain ⟨e,he,herr⟩ := Schedule.uniform_survival_limit 1
  let f (k : ℕ) := Real.exp (-((g:ℝ)*((earlyBinSize k bins:ℝ)/k)))
  have hF : Tendsto f atTop (𝓝 (Real.exp (-((g:ℝ)*(T/(bins:ℝ)))))) := by
    have h := ((earlyBinSize_tendsto hb).const_mul (g:ℝ)).neg
    simpa [f,T,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp h)
  have heL := hF.sub he
  have heU := hF.add he
  have hbound : ∀ᶠ k : ℕ in atTop, |(Schedule.w k:ℝ)^(g*earlyBinSize k bins)-f k| ≤ e k := by
    filter_upwards [herr] with k h
    have hn : g*earlyBinSize k bins ≤ 1*k := by
      have hge := Nat.mul_le_mul_right (earlyBinSize k bins) hg
      have hcap := Nat.div_mul_le_self (91*k/500) bins
      change earlyBinSize k bins*bins ≤ 91*k/500 at hcap
      rw [Nat.mul_comm] at hcap
      exact hge.trans (hcap.trans (by omega))
    have heq : -((g*earlyBinSize k bins:ℕ):ℝ)/k = -(g:ℝ)*((earlyBinSize k bins:ℝ)/k) := by
      push_cast
      ring
    have hb' := h _ hn
    rw [heq] at hb'
    simpa [f,neg_mul] using hb'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using heL) (by simpa using heU)
  · filter_upwards [hbound] with k h
    have hh := (abs_le.mp h).1
    change f k-e k ≤ _
    linarith only [hh]
  · filter_upwards [hbound] with k h
    have hh := (abs_le.mp h).2
    change _ ≤ f k+e k
    linarith only [hh]

/-- Finite row profiles use the first actual stage of each bin. -/
def finiteBinP (k bins : ℕ) (g : Fin bins) : ℚ :=
  finiteEarlyP k ((Schedule.w k)^(g.val*earlyBinSize k bins))

theorem finiteBinP_tendsto {bins : ℕ} (hb : 0 < bins) (g : Fin bins) :
    Tendsto (fun k => (finiteBinP k bins g:ℝ)) atTop
      (𝓝 (rowLength ((g.val:ℝ)*(T/(bins:ℝ))))) := by
  have h := bin_survival_tendsto hb g.val g.isLt.le
  simpa [finiteBinP] using finiteEarlyP_tendsto (u := fun k => (Schedule.w k)^(g.val*earlyBinSize k bins)) (by simpa using h)

end
end SubadditiveProphet.Budgets.TwoRecords
