import SubadditiveProphet.Constants
import SubadditiveProphet.Market
import Mathlib.Topology.Order.LiminfLimsup

namespace SubadditiveProphet
open Filter Topology
noncomputable section

def welfareRatio (M : Market) : ℝ := (M.onlineValue : ℝ) / M.prophetValue

/-- A sequence of finite markets whose optimal online-to-prophet welfare
ratios have limsup strictly below the given threshold. -/
def HasStrictCompetitiveUpperBound (threshold : ℝ) : Prop :=
  ∃ markets : ℕ → Market, (∀ᶠ k in atTop, 0 < (markets k).prophetValue) ∧
    limsup (fun k => welfareRatio (markets k)) atTop < threshold

/-- Normalized welfare estimates with vanishing errors bound the limiting ratio. -/
theorem sequence_limSup_le_of_normalized_bounds
    (markets : ℕ → Market) {upper lower : ℝ} (hupper : 0 < upper) (hlower : 0 < lower)
    (onlineError offlineError : ℕ → ℝ)
    (h₁ : Tendsto onlineError atTop (𝓝 0)) (h₂ : Tendsto offlineError atTop (𝓝 0))
    (goods_pos : ∀ᶠ k in atTop, 0 < (markets k).goods)
    (online_bound : ∀ᶠ k in atTop,
      ((markets k).onlineValue : ℝ) ≤ (markets k).goods * (upper + onlineError k))
    (prophet_bound : ∀ᶠ k in atTop,
      (markets k).goods * (lower - offlineError k) ≤ ((markets k).prophetValue : ℝ)) :
    (∀ᶠ k in atTop, 0 < (markets k).prophetValue) ∧
      limsup (fun k => welfareRatio (markets k)) atTop ≤ upper / lower := by
  have ha : Tendsto (fun k => upper + onlineError k) atTop (𝓝 upper) := by
    simpa using (tendsto_const_nhds (x := upper)).add h₁
  have hb : Tendsto (fun k => lower - offlineError k) atTop (𝓝 lower) := by
    simpa using (tendsto_const_nhds (x := lower)).sub h₂
  have hpos := hb.eventually_const_lt hlower
  have hratio := ha.div hb hlower.ne'
  have hopt : ∀ᶠ k in atTop, 0 < (markets k).prophetValue := by
    filter_upwards [goods_pos,hpos,prophet_bound] with k hk hp hh
    have hg : 0 < ((markets k).goods : ℝ) := by exact_mod_cast hk
    exact_mod_cast lt_of_lt_of_le (mul_pos hg hp) hh
  refine ⟨hopt,?_⟩
  rw [← hratio.limsup_eq]
  apply limsup_le_limsup _ _ hratio.isBoundedUnder_le
  · filter_upwards [goods_pos, hpos, ha.eventually_const_lt hupper,
      online_bound,prophet_bound,hopt] with k hg hp ha' hon hoff hopt'
    have hd : 0 < ((markets k).prophetValue : ℝ) := by exact_mod_cast hopt'
    apply (div_le_div_iff₀ hd hp).mpr
    calc
      _ ≤ ((markets k).goods * (upper + onlineError k)) * (lower - offlineError k) :=
        mul_le_mul_of_nonneg_right hon hp.le
      _ = (upper + onlineError k) * ((markets k).goods * (lower - offlineError k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hoff ha'.le
  · apply isCoboundedUnder_le_of_le (atTop : Filter ℕ) (x := (0 : ℝ))
    intro k
    exact div_nonneg (by exact_mod_cast online_nonneg (markets k).buyers Finset.univ)
      (by exact_mod_cast prophet_nonneg (markets k).buyers Finset.univ)

theorem sequence_limSup_le_of_welfare_bounds
    (markets : ℕ → Market) (onlineError offlineError : ℕ → ℝ)
    (h₁ : Tendsto onlineError atTop (𝓝 0)) (h₂ : Tendsto offlineError atTop (𝓝 0))
    (goods_pos : ∀ᶠ k in atTop, 0 < (markets k).goods)
    (online_bound : ∀ᶠ k in atTop,
      ((markets k).onlineValue : ℝ) ≤ (markets k).goods * (opening + onlineError k))
    (prophet_bound : ∀ᶠ k in atTop,
      (markets k).goods * (benchmark - offlineError k) ≤ ((markets k).prophetValue : ℝ)) :
    (∀ᶠ k in atTop, 0 < (markets k).prophetValue) ∧
      limsup (fun k => welfareRatio (markets k)) atTop ≤ rho :=
  sequence_limSup_le_of_normalized_bounds markets opening_pos benchmark_pos onlineError offlineError
    h₁ h₂ goods_pos online_bound prophet_bound

theorem competitive_upper_bound_of_welfare_bounds
    (markets : ℕ → Market) (onlineError offlineError : ℕ → ℝ)
    (h₁ : Tendsto onlineError atTop (𝓝 0)) (h₂ : Tendsto offlineError atTop (𝓝 0))
    (goods_pos : ∀ᶠ k in atTop, 0 < (markets k).goods)
    (online_bound : ∀ᶠ k in atTop,
      ((markets k).onlineValue : ℝ) ≤ (markets k).goods * (opening + onlineError k))
    (prophet_bound : ∀ᶠ k in atTop,
      (markets k).goods * (benchmark - offlineError k) ≤ ((markets k).prophetValue : ℝ)) :
    HasStrictCompetitiveUpperBound cutoff := by
  obtain ⟨hpos,h⟩ := sequence_limSup_le_of_welfare_bounds markets onlineError offlineError h₁ h₂
    goods_pos online_bound prophet_bound
  exact ⟨markets,hpos,h.trans_lt rho_interval.2⟩

end
end SubadditiveProphet
