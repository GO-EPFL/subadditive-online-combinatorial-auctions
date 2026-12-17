import SubadditiveProphet.Construction.BellmanBound
import SubadditiveProphet.Refined.Pricing

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology
noncomputable section

private def bellmanInputs {k q : ℕ} (hk : 0 < k)
    (hP : SubadditiveProphet.Schedule.c k ≤ Schedule.openingOnGrid k) :
    Construction.BellmanInputs k q 4 where
  localValue := sliceValue
  value_on_slice i w X := by
    change (baseSliceValue i w).proportionalValue (slice w i) X =
      (baseSliceValue i w).proportionalValue (slice w i) (X ∩ slice w i)
    have he : slice w i \ (X ∩ slice w i) = slice w i \ X := by
      ext x
      simp [Finset.mem_sdiff]
    simp only [Valuation.proportionalValue, inter_assoc, inter_self, he]
  value_le_card i w X := (sliceValue_le_card i w X).trans
    (Nat.cast_le.mpr (card_le_card inter_subset_left))
  finalValue := lastValue k q
  price := openingPrice k q
  final_le_price S := by
    classical
    letI := Fintype.ofFinite (Option (RegularRecord k q))
    have h := (finalMenu k q).value_le_piece (none : Option (RegularRecord k q)) (S := S) (subset_univ S)
    change (lastValue k q).value S ≤ max 0 (openingPrice k q) at h
    have hp : 0 ≤ openingPrice k q :=
      mul_nonneg (Nat.cast_nonneg _) ((SubadditiveProphet.Schedule.c_nonneg hk).trans hP)
    simpa only [max_eq_right hp] using h
  record_cap R hR S hS := by
    simpa only [recordCredit, online_rareBuyer] using regular_online_cap hk hP ⟨R,hR⟩ S hS

private def onlineError (k : ℕ) : ℝ := 1 / (k : ℝ)^10 + 4 / (k : ℝ)^3

private theorem onlineError_tendsto : Tendsto onlineError atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h' := (h.pow 10).add ((h.pow 3).const_mul 4)
  unfold onlineError
  simpa [onlineError, div_eq_mul_inv] using h'

/-- The normalized online welfare is bounded by the new opening price and a
vanishing error from exceptional histories. -/
theorem online_welfare_estimate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ((market n).onlineValue : ℝ) ≤ (market n).goods * (opening + e n) := by
  refine ⟨fun n => (Schedule.openingOnGrid (n+2) : ℝ) - opening + onlineError (n+2), ?_, ?_⟩
  · simpa [Function.comp_def] using ((openingOnGrid_tendsto.sub_const opening).add onlineError_tendsto).comp
      (tendsto_add_atTop_nat 2)
  · have hEventually := (tendsto_add_atTop_nat 2).eventually eventually_price_floor
    filter_upwards [hEventually] with n hn
    let k := n+2
    let q := k^12
    have hk : 0 < k := by dsimp [k]; omega
    have hq : 0 < q := pow_pos hk _
    letI : NeZero k := ⟨hk.ne'⟩
    let equiv := Fintype.equivFin (Good k q)
    let A := bellmanInputs hk hn.2 (q := q)
    have hmarket : (market n).onlineValue = A.game hq (List.finRange k) univ := by
      change online ((List.ofFn (fun i : Fin k => earlyBuyer i hq) ++
        [rareBuyer (lastValue k q) k hk]).map (Buyer.relabel equiv)) univ = _
      rw [online_relabel, map_univ_equiv, List.ofFn_eq_map]
      rfl
    have h := A.game_bound hq
    rw [← hmarket] at h
    have hreal : ((market n).onlineValue : ℝ) ≤
        (Fintype.card (Good k q) : ℝ) * (Schedule.openingOnGrid k + onlineError k) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      calc
        _ ≤ ((openingPrice k q + k * Construction.BellmanInputs.stepError 4 k q : ℚ) : ℝ) := by
          exact_mod_cast h
        _ = _ := by
          unfold openingPrice Construction.BellmanInputs.stepError onlineError q
          push_cast
          field_simp
    change ((market n).onlineValue : ℝ) ≤ (Fintype.card (Good k q) : ℝ) *
      (opening + ((Schedule.openingOnGrid k : ℝ) - opening + onlineError k))
    linarith only [hreal]

end
end SubadditiveProphet.Refined
