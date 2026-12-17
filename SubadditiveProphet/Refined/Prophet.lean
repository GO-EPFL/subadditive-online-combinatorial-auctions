import SubadditiveProphet.Construction.ProphetBound
import SubadditiveProphet.Refined.SliceBound
import SubadditiveProphet.Refined.Online
import SubadditiveProphet.UpperBound

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology

theorem market_goods_pos (n : ℕ) : 0 < (market n).goods := by
  change 0 < Fintype.card (Good (n+2) ((n+2)^12))
  exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩

theorem market_prophet_lower (n : ℕ) (lower : Fin (n+2) → ℚ)
    (hLower : ∀ i (col : Column (n+2) ((n+2)^12)),
      lower i ≤ (sliceValue i col).value (slice col i)) :
    (1 - 1 / ((n+2 : ℕ) : ℚ)) * (∑ i, lower i) +
      (lastValue (n+2) ((n+2)^12)).value univ ≤ (market n).prophetValue := by
  classical
  let k := n+2
  let q := k^12
  have hk : 0 < k := by dsimp [k]; omega
  have hq : 0 < q := pow_pos hk _
  let early := List.ofFn fun i : Fin k => earlyBuyer i hq
  let e := Fintype.equivFin (Good k q)
  change _ ≤ prophet ((early ++ [rareBuyer (lastValue k q) k hk]).map (Buyer.relabel e)) univ
  rw [prophet_relabel,map_univ_equiv]
  have hweight : (0:ℚ) ≤ 1-1/(k:ℚ) :=
    sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hk))
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (Construction.common_partition_prophet_lower_for sliceValue hq lower hLower) hweight) le_rfl).trans
    (prophet_rare_lower early (lastValue k q) k hk univ)

theorem full_slice_estimate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ lower : Fin (n+2) → ℚ,
        (∀ i (col : Column (n+2) ((n+2)^12)), lower i ≤ (sliceValue i col).value (slice col i)) ∧
        (market n).goods * (1 - fullSliceLoss - e n) ≤ ((∑ i, lower i : ℚ) : ℝ) := by
  have hs : Tendsto (fun k => (sliceError k : ℝ)) atTop (𝓝 0) := by
    unfold sliceError
    push_cast
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1001*4000^2:ℝ)
  have hLo : (1/3:ℝ) < r := by linarith only [r_coarse.1]
  have hHi : r < (3/8:ℝ) := by linarith only [r_coarse.2]
  have hshift := tendsto_add_atTop_nat 2
  refine ⟨fun n => (Schedule.averageSliceLoss (n+2) : ℝ) - fullSliceLoss + sliceError (n+2), ?_, ?_⟩
  · simpa [Function.comp_def] using
      ((Schedule.averageSliceLoss_tendsto.sub_const fullSliceLoss).add hs).comp hshift
  · have hparams := hshift.eventually
      (eventually_ge_atTop 9000 |>.and (SubadditiveProphet.Schedule.tendsto_r.eventually_const_lt hLo |>.and
        (SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hHi)))
    filter_upwards [hparams] with n hn
    let k := n+2
    let q := k^12
    let m : ℚ := Fintype.card (Good k q)
    have hk : 0 < k := by dsimp [k]; omega
    have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    let lower (i : Fin k) := m/k * (1-Schedule.sliceLoss i-sliceError k)
    refine ⟨lower, ?_, ?_⟩
    · intro i col
      have hsize : m/(k:ℚ) = ((slice col i).card : ℚ) := by
        apply (div_eq_iff hk').2
        rw [mul_comm]
        change (Fintype.card (Good k q) : ℚ) = (k:ℚ)*((slice col i).card : ℚ)
        exact_mod_cast (Construction.equal_slice_size i col)
      unfold lower
      rw [hsize]
      have hparams' : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧
          SubadditiveProphet.Schedule.r k ≤ 3/8 := by
        constructor
        · exact (Rat.cast_le (K := ℝ)).mp (by simpa using hn.2.1.le)
        · exact (Rat.cast_le (K := ℝ)).mp (by simpa using hn.2.2.le)
      exact finite_slice_lower hn.1 hparams' i col
    · have hsum : (∑ i, lower i) = m*(1-Schedule.averageSliceLoss k-sliceError k) := by
        unfold lower
        rw [← mul_sum]
        simp only [Schedule.averageSliceLoss,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one]
        field_simp
      rw [hsum]
      change (Fintype.card (Good k q) : ℝ) *
          (1 - fullSliceLoss - ((Schedule.averageSliceLoss k : ℝ) - fullSliceLoss + sliceError k)) ≤ _
      push_cast
      dsimp [m]
      push_cast
      apply le_of_eq
      ring

set_option maxHeartbeats 1000000 in
/-- A cofinal sequence allows the number of stages to be aligned with the
finite subdivisions used by the cover proofs. -/
theorem upper_bound_of_inventory_estimate_along (index : ℕ → ℕ)
    (hIndex : Tendsto index atTop atTop) (inventoryError : ℕ → ℝ)
    (hi : Tendsto inventoryError atTop (𝓝 0))
    (hInv : ∀ᶠ n in atTop, (market (index n)).goods * (baseCover+3*complementaryCredit-inventoryError n) ≤
      ((lastValue (index n+2) ((index n+2)^12)).value univ : ℝ)) :
    HasStrictCompetitiveUpperBound cutoff := by
  obtain ⟨e,he,hE⟩ := online_welfare_estimate
  obtain ⟨s,hs,hS⟩ := full_slice_estimate
  let p (n : ℕ) := 1 / ((index n+2 : ℕ) : ℝ)
  have he' := he.comp hIndex
  have hs' := hs.comp hIndex
  have hon := hIndex.eventually hE
  have hSlice := hIndex.eventually hS
  let f (n : ℕ) := benchmark - ((1-p n)*(1-fullSliceLoss-s (index n)) +
    (baseCover+3*complementaryCredit-inventoryError n))
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa [p, Function.comp_def] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat 2).comp hIndex)
  have hf : Tendsto f atTop (𝓝 0) := by
    unfold f
    have h := (((hp.const_sub (1:ℝ)).mul (hs'.const_sub (1-fullSliceLoss))).add
      (hi.const_sub (baseCover+3*complementaryCredit))).const_sub benchmark
    simpa [benchmark,add_assoc] using h
  have hProphet : ∀ᶠ n in atTop, (market (index n)).goods * (benchmark - f n) ≤ ((market (index n)).prophetValue : ℝ) := by
    filter_upwards [hSlice,hInv] with n hs' hi'
    obtain ⟨lower,hlower,hsize⟩ := hs'
    have h := (Rat.cast_le (K := ℝ)).mpr (market_prophet_lower (index n) lower hlower)
    push_cast at h
    have hPdef : p n = 1 / ((index n:ℝ)+2) := by unfold p; push_cast; rfl
    have hP : 0 ≤ 1-p n := sub_nonneg.mpr (div_le_self (by norm_num) (by
      exact_mod_cast (show 1 ≤ index n+2 by omega)))
    have hh := add_le_add (mul_le_mul_of_nonneg_left hsize hP) hi'
    dsimp [f]
    rw [sub_sub_cancel,mul_add,← mul_assoc,mul_comm ((market (index n)).goods : ℝ) (1-p n),mul_assoc]
    rw [hPdef] at hh ⊢
    exact hh.trans (by simpa only [Rat.cast_sum] using h)
  obtain ⟨hpos,hratio⟩ := sequence_limSup_le_of_normalized_bounds (market ∘ index)
    opening_pos benchmark_pos (e ∘ index) f he' hf
    (Eventually.of_forall fun n => market_goods_pos (index n)) hon hProphet
  exact ⟨market ∘ index,hpos,hratio.trans_lt ratio_interval.2⟩

theorem upper_bound_of_inventory_estimate (inventoryError : ℕ → ℝ)
    (hi : Tendsto inventoryError atTop (𝓝 0))
    (hInv : ∀ᶠ n in atTop, (market n).goods * (baseCover+3*complementaryCredit-inventoryError n) ≤
      ((lastValue (n+2) ((n+2)^12)).value univ : ℝ)) :
    HasStrictCompetitiveUpperBound cutoff :=
  upper_bound_of_inventory_estimate_along id tendsto_id inventoryError hi hInv

def gridIndex (n : ℕ) : ℕ := 6144*n+6142

theorem gridIndex_tendsto : Tendsto gridIndex atTop atTop := by
  apply tendsto_atTop.2
  intro L
  filter_upwards [eventually_ge_atTop L] with n hn
  unfold gridIndex
  omega

theorem gridIndex_stages (n : ℕ) : gridIndex n+2 = 6144*(n+1) := by
  unfold gridIndex
  omega


end SubadditiveProphet.Refined
