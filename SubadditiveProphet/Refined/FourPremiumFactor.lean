import SubadditiveProphet.Refined.Constants

namespace SubadditiveProphet.Refined

noncomputable section

def earlyPremiumFactor : ℝ :=
  earlyFactor * (1 + window * (1-earlyFactor*r)/c)

theorem earlyPremiumFactor_ge_one : 1 ≤ earlyPremiumFactor := by
  have h₁ : 1 ≤ earlyFactor := by norm_num [earlyFactor,window]
  have h₂ : earlyFactor*r ≤ 1 := by
    have h := r_coarse.2
    norm_num [earlyFactor,window]
    linarith
  have h₃ : 0 ≤ c := by unfold c; linarith [r_coarse.2]
  have h₄ : 0 ≤ window := by norm_num [window]
  exact le_mul_of_one_le_right (h₁.trans' zero_le_one)
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg h₄ (sub_nonneg.mpr h₂)) h₃)) |>.trans' h₁

end
end SubadditiveProphet.Refined
