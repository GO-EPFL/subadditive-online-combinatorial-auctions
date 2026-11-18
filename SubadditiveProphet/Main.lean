import SubadditiveProphet.Construction.BellmanBound
import SubadditiveProphet.Construction.InventoryProof
import SubadditiveProphet.Construction.ProphetBound
import SubadditiveProphet.Construction.SliceProbability
import SubadditiveProphet.UpperBound

namespace SubadditiveProphet.Construction
open Filter Topology

/-- The normalized prophet lower bound on the constructed market sequence. -/
def ProphetEstimate : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (market n).goods*(benchmark - f n) ≤ ((market n).prophetValue : ℝ))

/-- Finite full-slice and full-inventory cover bounds imply the prophet estimate
when their normalized errors tend to zero. -/
theorem prophet_estimate_of_cover_bounds (sliceError inventoryError : ℕ → ℝ)
    (hslice : Tendsto sliceError atTop (𝓝 0)) (hinventory : Tendsto inventoryError atTop (𝓝 0))
    (slices : ∀ᶠ n in atTop, ∃ lower : Fin (n+2) → ℚ,
      (∀ i (col : CommonPartition.Column (n+2) ((n+2)^12)),
        lower i ≤ (sliceValue i col).value (CommonPartition.slice col i)) ∧
      (market n).goods * (1 - Dstar - 3 * H - sliceError n) ≤ ((∑ i, lower i : ℚ) : ℝ))
    (inventory : ∀ᶠ n in atTop, (market n).goods * (G + 3 * b₂ - inventoryError n) ≤
      ((lastValue (n+2) ((n+2)^12)).value Finset.univ : ℝ)) : ProphetEstimate := by
  let w (n : ℕ) : ℝ := 1 - 1 / ((n+2 : ℕ) : ℝ)
  let low : ℝ := 1 - Dstar - 3 * H
  let high : ℝ := G + 3 * b₂
  let bound (n : ℕ) := w n * (low - sliceError n) + (high - inventoryError n)
  have hinv : Tendsto (fun n : ℕ => 1 / ((n+2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2)
  have hw : Tendsto w atTop (𝓝 1) := by
    unfold w
    simpa using hinv.const_sub (1 : ℝ)
  have hlim : Tendsto bound atTop (𝓝 benchmark) := by
    unfold bound
    have hb : 1 * (low - 0) + (high - 0) = benchmark := by
      unfold low high benchmark
      ring
    exact hb ▸ (hw.mul (hslice.const_sub low)).add (hinventory.const_sub high)
  refine ⟨fun n => benchmark - bound n, ?_, ?_⟩
  · simpa using hlim.const_sub benchmark
  · filter_upwards [slices, inventory] with n hn hhigh
    obtain ⟨lower, hlower, hlow⟩ := hn
    have hwpos : 0 ≤ w n := by
      unfold w
      exact sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast (show 1 ≤ n + 2 by omega)))
    have h := market_prophet_lower n lower hlower
    have h' : w n * ((∑ i, lower i : ℚ) : ℝ) +
        ((lastValue (n+2) ((n+2)^12)).value Finset.univ : ℝ) ≤ ((market n).prophetValue : ℝ) := by
      unfold w
      have hcast := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hcast ⊢
      exact hcast
    rw [sub_sub_cancel]
    unfold bound
    rw [mul_add, ← mul_assoc, mul_comm ((market n).goods : ℝ) (w n), mul_assoc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hlow hwpos) hhigh).trans h'

theorem constructed_market_bound_of_prophet_estimate (h : ProphetEstimate) :
    (∀ᶠ n in atTop, 0 < (market n).prophetValue) ∧
      limsup (fun n => welfareRatio (market n)) atTop ≤ rho := by
  obtain ⟨e,he,hon⟩ := online_welfare_estimate
  obtain ⟨f,hf,hoff⟩ := h
  exact sequence_limSup_le_of_welfare_bounds market e f he hf
    (Eventually.of_forall market_goods_pos) hon hoff

theorem competitive_upper_bound_of_prophet_estimate (h : ProphetEstimate) :
    HasStrictCompetitiveUpperBound cutoff := by
  obtain ⟨hpos,h⟩ := constructed_market_bound_of_prophet_estimate h
  exact ⟨market,hpos,h.trans_lt rho_interval.2⟩

theorem competitive_upper_bound_of_inventory_estimate (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, (market n).goods * (G + 3 * b₂ - e n) ≤
      ((lastValue (n+2) ((n+2)^12)).value Finset.univ : ℝ)) : HasStrictCompetitiveUpperBound cutoff := by
  obtain ⟨sliceError, hslice, hslices⟩ := full_slice_estimate
  exact competitive_upper_bound_of_prophet_estimate (prophet_estimate_of_cover_bounds sliceError e hslice he hslices h)

theorem prophet_estimate : ProphetEstimate := by
  obtain ⟨inventoryError,hinventory,hinv⟩ := full_inventory_estimate
  obtain ⟨sliceError,hslice,hslices⟩ := full_slice_estimate
  exact prophet_estimate_of_cover_bounds sliceError inventoryError hslice hinventory hslices hinv

theorem constructed_market_bound :
    (∀ᶠ n in atTop, 0 < (market n).prophetValue) ∧
      limsup (fun n => welfareRatio (market n)) atTop ≤ rho :=
  constructed_market_bound_of_prophet_estimate prophet_estimate

/-- The fixed-order subadditive auction construction gives the strict
competitive upper bound in the manuscript. -/
theorem competitive_upper_bound : HasStrictCompetitiveUpperBound cutoff :=
  competitive_upper_bound_of_prophet_estimate prophet_estimate

end SubadditiveProphet.Construction
