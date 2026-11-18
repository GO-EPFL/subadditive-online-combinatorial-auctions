import SubadditiveProphet.Budgets.ManyRecords
import SubadditiveProphet.Budgets.BasicChoices
import SubadditiveProphet.Construction.InventoryCharges

namespace SubadditiveProphet.Construction
open Finset CommonPartition Filter Topology Budgets.Interval
noncomputable section

theorem opening_cover_margin : G + 3*b₂ < opening := by
  have he : (((8703/10^8:ℚ):ℝ)) = b₂ := by norm_num [b₂]
  have hb : (Box.pt (8703/10^8)).Contains b₂ := he ▸ Box.contains_pt (8703/10^8)
  have hc : (Box.pt 3).Contains (3:ℝ) := by simpa only [Rat.cast_ofNat] using Box.contains_pt 3
  have h := (Budgets.u_in.add hb).sub (Budgets.g_in.add (hc.mul hb))
  apply sub_pos.mp
  exact h.pos (by decide +kernel)

private theorem whole_price_normalized {k q : ℕ} (hk : 0 < k) :
    Schedule.opening k ≤ (finalMenu k q).price none / Fintype.card (Good k q) := by
  have hm : (0:ℚ) < (Fintype.card (Good k q) : ℚ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hk⟩⟩)
  apply (le_div_iff₀ hm).mpr
  change _ ≤ max 0 (openingPrice k q)
  rw [mul_comm, ← openingPrice]
  exact le_max_right ..

private theorem singleton_cover_price {k q : ℕ} (hk : 0 < k)
    (J : Finset (RegularRecord k q)) (hJ : J.card < 2)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun p => p.val.leftover)) :
    Schedule.opening k ≤
      ∑ p ∈ J, (finalMenu k q).price (some p) / Fintype.card (Good k q) := by
  classical
  let x : Good k q := fun _ => ⟨0,hk⟩
  obtain ⟨p,hp,_⟩ := mem_biUnion.mp (hcover (mem_univ x))
  have h1 := card_pos.mpr ⟨p,hp⟩
  obtain ⟨p,rfl⟩ := card_eq_one.mp (show J.card = 1 by omega)
  have h : (univ : Finset (Good k q)) ⊆ (finalMenu k q).piece (some p) := by
    change univ ⊆ p.val.leftover
    simpa using hcover
  rw [sum_singleton,full_inventory_single_piece_price (some p) h]
  exact whole_price_normalized hk

/-- The asymptotic inventory estimate follows from uniform budgets for
bounded covers of two or more regular records. -/
theorem inventory_estimate_of_bounded_cover_budgets
    (hbudget : ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (J : Finset (RegularRecord k (k^12))), 2 ≤ J.card → J.card ≤ N →
        ((univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun p => p.val.leftover)) →
        G+3*b₂-e k ≤
          ((∑ p ∈ J, (finalMenu k (k^12)).price (some p) / Fintype.card (Good k (k^12)) : ℚ) : ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (market n).goods * (G+3*b₂-e n) ≤
        ((lastValue (n+2) ((n+2)^12)).value univ : ℝ) := by
  classical
  obtain ⟨N,hN⟩ := eventual_uniform_final_cover_card
  obtain ⟨e,he,hcovers⟩ := hbudget N
  have hP := (Schedule.tendsto_opening.add he).eventually_const_lt
    (show G+3*b₂ < opening+0 by simpa using opening_cover_margin)
  have hshift := tendsto_add_atTop_nat 2
  refine ⟨fun n => e (n+2), he.comp hshift, ?_⟩
  filter_upwards [hshift.eventually hN,hshift.eventually hP,hshift.eventually hcovers] with n hN hP hcov
  let k := n+2
  let q := k^12
  have hk : 0 < k := by dsimp [k]; omega
  let M := Fintype.card (Good k q)
  have hm : (0:ℝ) < (M:ℝ) := by
    exact_mod_cast (show 0 < M from Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hk⟩⟩)
  let L := G+3*b₂-e k
  have hwhole : L ≤ (Schedule.opening k : ℝ) := by dsimp [L,k]; linarith
  have want : L ≤ (((lastValue k q).value univ / M : ℚ) : ℝ) := by
    by_contra! hd
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hd
    have h := lastValue_lower_from_cover_budget (L := a) (hN q)
      ((Rat.cast_le (K := ℝ)).mp
        (ha'.le.trans (hwhole.trans ((Rat.cast_le (K := ℝ)).mpr (whole_price_normalized (q := q) hk)))))
      (by
        intro J hJ hc
        apply (Rat.cast_le (K := ℝ)).mp
        apply ha'.le.trans
        by_cases hh : 2 ≤ J.card
        · exact hcov J hh hJ hc
        · exact hwhole.trans ((Rat.cast_le (K := ℝ)).mpr (singleton_cover_price hk J (lt_of_not_ge hh) hc)))
    exact (not_lt_of_ge ((Rat.cast_le (K := ℝ)).mpr h)) ha
  change (M:ℝ) * L ≤ ((lastValue k q).value univ : ℝ)
  rw [mul_comm]
  apply (le_div_iff₀ hm).mp
  push_cast at want
  exact want

theorem cover_price_from_basic_lower {ι : Type} [DecidableEq ι] {k q N : ℕ} (hk : 1 < k)
    (J : Finset ι) (R : ι → RegularRecord k q) (hN : J.card ≤ N) (hcard : 3 ≤ J.card)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover))
    {e : ℝ} (hLower : G-e ≤ (Budgets.basicBudget (show 0 < k by omega) J R J : ℝ)) :
    G+3*b₂-(e+(N:ℝ)*(18/(k:ℝ)+2/(k:ℝ)^2)) ≤
      ((∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) : ℚ):ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Budgets.cover_price_ge_basicBudget hk J R hcover)
  have hb : (((8703/10^8:ℚ):ℝ)) = b₂ := by norm_num [b₂]
  rw [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,hb] at h
  push_cast at h ⊢
  have hc : (3:ℝ) ≤ (J.card:ℝ) := by exact_mod_cast hcard
  have hP := mul_le_mul_of_nonneg_right hc (show 0 ≤ b₂ by norm_num [b₂])
  have hE := mul_le_mul_of_nonneg_right (show (J.card:ℝ) ≤ N by exact_mod_cast hN)
    (show 0 ≤ (18/(k:ℝ)+2/(k:ℝ)^2) by positivity)
  linarith only [h,hP,hE,hLower]

end
end SubadditiveProphet.Construction
