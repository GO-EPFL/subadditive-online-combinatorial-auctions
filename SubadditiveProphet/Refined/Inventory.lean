import SubadditiveProphet.Construction.InventoryCharges
import SubadditiveProphet.Refined.Pricing

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology

theorem full_inventory_single_piece_price {k q : ℕ} (p : Option (RegularRecord k q))
    (h : univ ⊆ (finalMenu k q).piece p) :
    (finalMenu k q).price p = max 0 (openingPrice k q) := by
  cases p with
  | none => rfl
  | some R =>
    have hempty (i : Fin k) : R.val.sold i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hin : x ∈ R.val.leftover := h (mem_univ x)
      exact (mem_sdiff.mp hin).2 (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
    simp [finalMenu, recordCredit, hempty, fun i => (sliceValue i (R.val.witness i)).normalized]

theorem optimal_final_cover_card {k q : ℕ} (hk : 0 < k) {δ : ℚ} (hδ : 0 < δ)
    (hfloor : δ ≤ Schedule.openingOnGrid k - SubadditiveProphet.Schedule.c k) :
    ∃ J : Finset (Option (RegularRecord k q)),
      (finalMenu k q).covers J univ ∧ (lastValue k q).value univ = (finalMenu k q).cost J ∧
        (J.card : ℚ)*δ ≤ Schedule.openingOnGrid k := by
  classical
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  let C := finalMenu k q
  let m : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (Construction.inventoryGoods_pos (q := q) hk)
  have hc := SubadditiveProphet.Schedule.c_nonneg hk
  have hp : 0 ≤ Schedule.openingOnGrid k := by linarith
  obtain ⟨J,hJ,hcost⟩ := C.optimal_cover univ
  refine ⟨J,hJ,hcost,?_⟩
  have floor_per_piece (p : Option (RegularRecord k q)) : m*δ ≤ C.price p := by
    have hbase := mul_le_mul_of_nonneg_left hfloor hm.le
    cases p with
    | none =>
      change m*δ ≤ max 0 (m*Schedule.openingOnGrid k)
      exact (mul_le_mul_of_nonneg_left (by linarith) hm.le).trans (le_max_right ..)
    | some R =>
      have hcredit := recordCredit_le_capacity R.val hk
      change m*δ ≤ max 0 (m*Schedule.openingOnGrid k-recordCredit R.val)
      change recordCredit R.val ≤ m*SubadditiveProphet.Schedule.c k at hcredit
      exact (show m*δ ≤ m*Schedule.openingOnGrid k-recordCredit R.val by linarith).trans (le_max_right ..)
  have hmin := sum_le_sum (s := J) fun p _ => floor_per_piece p
  rw [sum_const,nsmul_eq_mul] at hmin
  have hmax := C.value_le_piece (none : Option (RegularRecord k q)) (S := univ) Subset.rfl
  change C.value univ ≤ max 0 (m*Schedule.openingOnGrid k) at hmax
  rw [hcost,max_eq_right (mul_nonneg hm.le hp)] at hmax
  change (J.card : ℚ)*(m*δ) ≤ C.cost J at hmin
  have htotal := hmin.trans hmax
  apply le_of_mul_le_mul_left _ hm
  linarith only [htotal,show m*((J.card:ℚ)*δ) = (J.card:ℚ)*(m*δ) by ring]

theorem eventual_uniform_final_cover_card :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ q : ℕ,
      ∃ J : Finset (Option (RegularRecord k q)),
        (finalMenu k q).covers J univ ∧ (lastValue k q).value univ = (finalMenu k q).cost J ∧
          J.card ≤ B := by
  classical
  obtain ⟨δ,hδ,hgap⟩ := exists_rat_btwn (sub_pos.mpr opening_gt_capacity)
  obtain ⟨B,hB⟩ := exists_nat_gt ((opening+1)/(δ:ℝ))
  have hc : Tendsto (fun k => (SubadditiveProphet.Schedule.c k : ℝ)) atTop (𝓝 c) := by
    simpa [SubadditiveProphet.Schedule.c,c] using SubadditiveProphet.Schedule.tendsto_r.const_sub (1:ℝ)
  have hlim := (openingOnGrid_tendsto.sub hc).eventually_const_lt hgap
  have hupper := openingOnGrid_tendsto.eventually_lt_const (lt_add_one opening)
  refine ⟨B,?_⟩
  filter_upwards [hlim,hupper,eventually_ge_atTop 1] with k hk hupper hkpos q
  have hfloor : δ ≤ Schedule.openingOnGrid k - SubadditiveProphet.Schedule.c k := by exact_mod_cast hk.le
  obtain ⟨J,hJ,hcost,hcard⟩ := optimal_final_cover_card (q := q) hkpos (by exact_mod_cast hδ) hfloor
  refine ⟨J,hJ,hcost,?_⟩
  have hcard' : (J.card:ℝ)*(δ:ℝ) ≤ (Schedule.openingOnGrid k:ℝ) := by exact_mod_cast hcard
  have hlt : (J.card:ℝ) < (opening+1)/(δ:ℝ) := (lt_div_iff₀ hδ).mpr (hcard'.trans_lt hupper)
  exact_mod_cast (hlt.trans hB).le

private theorem whole_price_normalized {k q : ℕ} (hk : 0 < k) :
    Schedule.openingOnGrid k ≤ (finalMenu k q).price none / Fintype.card (Good k q) := by
  have hm : (0:ℚ) < (Fintype.card (Good k q) : ℚ) := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk)
  apply (le_div_iff₀ hm).mpr
  change _ ≤ max 0 (openingPrice k q)
  rw [mul_comm, ← openingPrice]
  exact le_max_right ..

private theorem singleton_cover_price {k q : ℕ} (hk : 0 < k)
    (J : Finset (RegularRecord k q)) (hJ : J.card < 2)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun p => p.val.leftover)) :
    Schedule.openingOnGrid k ≤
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

theorem inventory_estimate_of_bounded_cover_budgets
    (hbudget : ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (J : Finset (RegularRecord k (k^12))), 2 ≤ J.card → J.card ≤ N →
        ((univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun p => p.val.leftover)) →
        baseCover+3*complementaryCredit-e k ≤
          ((∑ p ∈ J, (finalMenu k (k^12)).price (some p) / Fintype.card (Good k (k^12)) : ℚ) : ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (market n).goods * (baseCover+3*complementaryCredit-e n) ≤
        ((lastValue (n+2) ((n+2)^12)).value univ : ℝ) := by
  classical
  obtain ⟨N,hN⟩ := eventual_uniform_final_cover_card
  obtain ⟨e,he,hcovers⟩ := hbudget N
  have hP := (openingOnGrid_tendsto.add he).eventually_const_lt
    (show baseCover+3*complementaryCredit < opening+0 by simpa using opening_gt_single_cover)
  have hshift := tendsto_add_atTop_nat 2
  refine ⟨fun n => e (n+2), he.comp hshift, ?_⟩
  filter_upwards [hshift.eventually hN,hshift.eventually hP,hshift.eventually hcovers] with n hN hP hcov
  let k := n+2
  let q := k^12
  have hk : 0 < k := by dsimp [k]; omega
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  let M := Fintype.card (Good k q)
  have hm : (0:ℝ) < (M:ℝ) := by
    exact_mod_cast (show 0 < M from Construction.inventoryGoods_pos hk)
  let L := baseCover+3*complementaryCredit-e k
  have hwhole : L ≤ (Schedule.openingOnGrid k : ℝ) := by dsimp [L,k]; linarith
  have want : L ≤ (((lastValue k q).value univ / M : ℚ) : ℝ) := by
    by_contra! hd
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hd
    have h := Construction.cover_value_lower_from_record_budget (finalMenu k q) N (L := a) (hN q)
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
  change (M:ℝ)*L ≤ ((lastValue k q).value univ : ℝ)
  rw [mul_comm]
  apply (le_div_iff₀ hm).mp
  push_cast at want
  exact want

theorem inventory_estimate_of_bounded_cover_budgets_along
    (index : ℕ → ℕ) (hIndex : Tendsto index atTop atTop)
    (hbudget : ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, let k := index n+2
      ∀ (J : Finset (RegularRecord k (k^12))), 2 ≤ J.card → J.card ≤ N →
        ((univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun p => p.val.leftover)) →
        baseCover+3*complementaryCredit-e n ≤
          ((∑ p ∈ J, (finalMenu k (k^12)).price (some p) / Fintype.card (Good k (k^12)) : ℚ) : ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (market (index n)).goods * (baseCover+3*complementaryCredit-e n) ≤
        ((lastValue (index n+2) ((index n+2)^12)).value univ : ℝ) := by
  classical
  obtain ⟨N,hN⟩ := eventual_uniform_final_cover_card
  obtain ⟨e,he,hcovers⟩ := hbudget N
  have hshift := (tendsto_add_atTop_nat 2).comp hIndex
  have hP := ((openingOnGrid_tendsto.comp hshift).add he).eventually_const_lt
    (show baseCover+3*complementaryCredit < opening+0 by simpa using opening_gt_single_cover)
  refine ⟨e, he, ?_⟩
  filter_upwards [hshift.eventually hN,hP,hcovers] with n hN hP hcov
  let k := index n+2
  let q := k^12
  have hk : 0 < k := by dsimp [k]; omega
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  let M := Fintype.card (Good k q)
  have hm : (0:ℝ) < (M:ℝ) := by
    exact_mod_cast (show 0 < M from Construction.inventoryGoods_pos hk)
  let L := baseCover+3*complementaryCredit-e n
  have hwhole : L ≤ (Schedule.openingOnGrid k : ℝ) := by
    change baseCover+3*complementaryCredit < (Schedule.openingOnGrid k:ℝ)+e n at hP
    dsimp [L]
    linarith only [hP]
  have want : L ≤ (((lastValue k q).value univ / M : ℚ) : ℝ) := by
    by_contra! hd
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hd
    have h := Construction.cover_value_lower_from_record_budget (finalMenu k q) N (L := a) (hN q)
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
  change (M:ℝ)*L ≤ ((lastValue k q).value univ : ℝ)
  rw [mul_comm]
  apply (le_div_iff₀ hm).mp
  push_cast at want
  exact want

end SubadditiveProphet.Refined
