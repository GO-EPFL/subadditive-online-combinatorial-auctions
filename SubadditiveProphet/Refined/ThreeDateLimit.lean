import SubadditiveProphet.Refined.ThreeDateFinite

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Filter Topology
open scoped BigOperators

noncomputable section

def gridRatio (k : ℕ) : ℝ := ((bins : ℝ)*(k/bins : ℕ))/(k:ℝ)

theorem gridRatio_bounds {k : ℕ} (hk : 0 < k) :
    1 - (bins:ℝ)/k ≤ gridRatio k ∧ 0 ≤ gridRatio k ∧ gridRatio k ≤ 1 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm : ((k%bins:ℕ):ℝ) + (bins:ℝ)*(k/bins:ℕ) = (k:ℝ) := by
    exact_mod_cast (Nat.mod_add_div k bins)
  have hb : ((k%bins:ℕ):ℝ) ≤ (bins:ℝ) := by
    exact_mod_cast (Nat.mod_lt k (by decide : 0 < bins)).le
  refine ⟨?_,by unfold gridRatio; positivity,?_⟩
  · unfold gridRatio
    apply (le_div_iff₀ hk').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hk'.ne']
    linarith only [hm,hb]
  · unfold gridRatio
    apply (div_le_one hk').mpr
    have h : 0 ≤ ((k%bins:ℕ):ℝ) := Nat.cast_nonneg _
    linarith only [hm,h]

theorem gridRatio_tendsto : Tendsto gridRatio atTop (𝓝 1) := by
  have hinv := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (bins:ℝ)
  have hlo : Tendsto (fun k : ℕ => 1-(bins:ℝ)/k) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using hinv.const_sub (1:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (gridRatio_bounds (show 0 < k by omega)).1
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (gridRatio_bounds (show 0 < k by omega)).2.2

def selectorError (k : ℕ) : ℝ :=
  (1-(gridRatio k)^3)*(boxedGain:ℝ)+9/(k:ℝ)

theorem selectorError_tendsto : Tendsto selectorError atTop (𝓝 0) := by
  have ha := ((gridRatio_tendsto.pow 3).const_sub (1:ℝ)).mul_const (boxedGain:ℝ)
  have hb := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (9:ℝ)
  unfold selectorError
  simpa [selectorError, div_eq_mul_inv] using ha.add hb

set_option maxRecDepth 10000 in
/-- The finite grid loses only the uniform mesh error and at most three
sections for each erased date. The mesh error includes repeated dates. -/
theorem normalized_finite_selector_weight {k : ℕ} (hk : 0 < k) (D : Finset (Fin k)) :
    (boxedGain : ℝ) - 3*(D.card:ℝ)/k*(maximumSectionGain:ℝ) - selectorError k ≤
      ((∑ p ∈ finiteSelector D, weight p : ℕ) : ℝ)/((scale:ℝ)*(k:ℝ)^3) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hb : (bins:ℝ) ≠ 0 := by norm_num [bins]
  have h₀ := finite_selector_weight D
  have hr : ((k/bins:ℕ):ℝ)^3*(totalWeight:ℝ) ≤
      (∑ p ∈ finiteSelector D, (weight p:ℝ)) +
        3*((D.card:ℝ)*((k/bins:ℕ):ℝ)^2*(rowWeight[0]?.getD 0:ℕ)) +
        9*((k:ℝ)^2*(scale:ℝ)) := by exact_mod_cast h₀
  have h := div_le_div_of_nonneg_right hr (show 0 ≤ (scale:ℝ)*(k:ℝ)^3 by positivity)
  push_cast
  rw [add_div,add_div] at h
  have hL : ((k/bins:ℕ):ℝ)^3*(totalWeight:ℝ)/((scale:ℝ)*(k:ℝ)^3) =
      (gridRatio k)^3*(boxedGain:ℝ) := by
    unfold gridRatio boxedGain
    push_cast
    field_simp [hs.ne',hk'.ne',hb]
  have hE : 3*((D.card:ℝ)*((k/bins:ℕ):ℝ)^2*(rowWeight[0]?.getD 0:ℕ))/((scale:ℝ)*(k:ℝ)^3) =
      3*(D.card:ℝ)/k*(maximumSectionGain:ℝ)*(gridRatio k)^2 := by
    unfold maximumSectionGain gridRatio
    push_cast
    field_simp [hs.ne',hk'.ne',hb]
  have h9 : 9*((k:ℝ)^2*(scale:ℝ))/((scale:ℝ)*(k:ℝ)^3) = 9/(k:ℝ) := by
    field_simp [hs.ne',hk'.ne']
  rw [hL,hE,h9] at h
  have hcap : 0 ≤ 3*(D.card:ℝ)/k*(maximumSectionGain:ℝ) := by unfold maximumSectionGain; positivity
  have hq := gridRatio_bounds hk
  have hq' := mul_le_of_le_one_right hcap (pow_le_one₀ (n := 2) hq.2.1 hq.2.2)
  unfold selectorError
  linarith only [h,hq']

end

end SubadditiveProphet.Refined.ThreeDateCertificate
