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

/-- The two normalized estimates at the end of the manuscript imply Theorem 1.
The two error sequences may have either sign and may converge at different rates. -/
theorem sequence_limSup_le_of_welfare_bounds
    (markets : ℕ → Market) (onlineError offlineError : ℕ → ℝ)
    (h₁ : Tendsto onlineError atTop (𝓝 0)) (h₂ : Tendsto offlineError atTop (𝓝 0))
    (goods_pos : ∀ᶠ k in atTop, 0 < (markets k).goods)
    (online_bound : ∀ᶠ k in atTop,
      ((markets k).onlineValue : ℝ) ≤ (markets k).goods * (opening + onlineError k))
    (prophet_bound : ∀ᶠ k in atTop,
      (markets k).goods * (benchmark - offlineError k) ≤ ((markets k).prophetValue : ℝ)) :
    (∀ᶠ k in atTop, 0 < (markets k).prophetValue) ∧
      limsup (fun k => welfareRatio (markets k)) atTop ≤ rho := by
  have ha : Tendsto (fun k => opening + onlineError k) atTop (𝓝 opening) := by
    simpa using (tendsto_const_nhds (x := opening)).add h₁
  have hb : Tendsto (fun k => benchmark - offlineError k) atTop (𝓝 benchmark) := by
    simpa using (tendsto_const_nhds (x := benchmark)).sub h₂
  have hpos := hb.eventually_const_lt benchmark_pos
  have hratio := ha.div hb benchmark_pos.ne'
  have hopt : ∀ᶠ k in atTop, 0 < (markets k).prophetValue := by
    filter_upwards [goods_pos,hpos,prophet_bound] with k hk hp hh
    have hg : 0 < ((markets k).goods : ℝ) := by exact_mod_cast hk
    exact_mod_cast lt_of_lt_of_le (mul_pos hg hp) hh
  refine ⟨hopt,?_⟩
  change limsup _ atTop ≤ opening / benchmark
  rw [← hratio.limsup_eq]
  apply limsup_le_limsup _ _ hratio.isBoundedUnder_le
  · filter_upwards [goods_pos, hpos, ha.eventually_const_lt opening_pos,
      online_bound,prophet_bound,hopt] with k hg hp ha' hon hoff hopt'
    have hd : 0 < ((markets k).prophetValue : ℝ) := by exact_mod_cast hopt'
    apply (div_le_div_iff₀ hd hp).mpr
    calc
      _ ≤ ((markets k).goods * (opening + onlineError k)) * (benchmark - offlineError k) :=
        mul_le_mul_of_nonneg_right hon hp.le
      _ = (opening + onlineError k) * ((markets k).goods * (benchmark - offlineError k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hoff ha'.le
  · apply isCoboundedUnder_le_of_le (atTop : Filter ℕ) (x := (0 : ℝ))
    intro k
    exact div_nonneg (by exact_mod_cast online_nonneg (markets k).buyers Finset.univ)
      (by exact_mod_cast prophet_nonneg (markets k).buyers Finset.univ)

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
