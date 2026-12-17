import SubadditiveProphet.Construction.Capacity
import SubadditiveProphet.Prophet
import SubadditiveProphet.Rebates
import SubadditiveProphet.Relabel
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

namespace SubadditiveProphet.Construction
open Finset CommonPartition Filter Topology
noncomputable section

/-- Purchasing an offered piece and singletons outside it gives the local
rebate bound. On a coarse grid the effective rebate is clipped at the full
price of the piece, as in the definition of `localMenu`. -/
theorem sliceValue_le_offered_rebate {k q : ℕ} (i : Fin k) (col : Column k q)
    {B T : Finset (Good k q)} (hB : offered i col B) (hT : T ⊆ slice col i)
    (hDiscount : 0 < Schedule.lam i) :
    let m : ℚ := (slice col i).card
    let v : ℚ := B.card / m
    let d := min (Schedule.rebate i v) (Schedule.lam i * v)
    (sliceValue i col).value T ≤ (T.card : ℚ) - m * d + Schedule.lam i * (B \ T).card := by
  classical
  dsimp only
  let m : ℚ := (slice col i).card
  let v : ℚ := B.card / m
  let discount := Schedule.lam i
  let rebate := Schedule.rebate i v
  let d := min rebate (discount * v)
  let C := localMenu i col
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i, mem_slice.mpr rfl⟩)
  have hprice : max 0 (v - rebate / discount) = v - d / discount := by
    rcases le_total rebate (discount * v) with h | h
    · have hn : 0 ≤ v - rebate / discount := by
        apply sub_nonneg.mpr ((div_le_iff₀ hDiscount).mpr _)
        simpa only [mul_comm] using h
      simp only [d, min_eq_left h, max_eq_right hn]
    · have hn : v - rebate / discount ≤ 0 := by
        apply sub_nonpos.mpr ((le_div_iff₀ hDiscount).mpr _)
        simpa only [mul_comm] using h
      rw [max_eq_left hn]
      dsimp only [d]
      rw [min_eq_right h]
      rw [mul_comm discount v, mul_div_cancel_right₀ _ hDiscount.ne', sub_self]
  have hcoverB := C.value_le_piece (Sum.inr ⟨B,hB⟩) (S := T ∩ B) inter_subset_right
  change C.value (T ∩ B) ≤ max 0 (v - rebate / discount) at hcoverB
  rw [hprice] at hcoverB
  have hrest : C.value (T \ B) ≤ ((T \ B).card : ℚ) / m := by
    rw [div_eq_mul_inv, ← one_div]
    apply singleton_bound C.valuation
    intro x _
    exact C.value_le_piece (Sum.inl x) Subset.rfl
  have hcover := C.value_subadditive (T ∩ B) (T \ B)
  rw [show (T ∩ B) ∪ (T \ B) = T by ext x; simp; tauto] at hcover
  have hBT : (B.card : ℚ) + (T \ B).card = T.card + (B \ T).card := by
    exact_mod_cast (show B.card + (T \ B).card = T.card + (B \ T).card by
      have h1 := card_sdiff_add_card_inter B T
      have h2 := card_sdiff_add_card_inter T B
      rw [inter_comm T B] at h2
      omega)
  have hmass : v + (T \ B).card / m = T.card / m + (B \ T).card / m := by
    dsimp only [v]
    rw [← add_div, ← add_div, hBT]
  have h := sliceWelfare_le_rebate hDiscount (hcover.trans (add_le_add hcoverB hrest)) hmass
  change m * (((1 - discount) / m) * (T ∩ slice col i).card + discount * C.value (T ∩ slice col i)) ≤
    T.card - m * d + discount * (B \ T).card
  rw [inter_eq_left.mpr hT]
  unfold sliceWelfare at h
  calc
    _ = m * ((1 - discount) * (T.card / m) + discount * C.value T) := by ring
    _ ≤ m * (T.card / m - d + discount * ((B \ T).card / m)) :=
      mul_le_mul_of_nonneg_left h hm.le
    _ = _ := by field_simp

/-- If every full slice has the indicated value, the early prophet can earn
the sum by choosing the common usable column of the realized type profile. -/
theorem common_partition_prophet_lower_for {k q : ℕ}
    (v : Fin k → Column k q → Valuation (Good k q)) (hq : 0 < q) (lower : Fin k → ℚ)
    (hLower : ∀ i (col : Column k q), lower i ≤ (v i col).value (slice col i)) :
    ∑ i, lower i ≤ prophet (List.ofFn fun i : Fin k => sliceBuyer v i hq) univ := by
  classical
  let bs := List.ofFn fun i : Fin k => sliceBuyer v i hq
  apply le_profileExpectation_of_profiles bs
  intro vs hvs
  have hlen : vs.length = k := by simpa [bs] using hvs.length_eq.symm
  have htypes (i : Fin k) : ∃ t : Fin q,
      (sliceBuyer v i hq).valuation t = vs[i.val]'(by simp [hlen]) := by
    have hb : i.val < bs.length := by simp [bs]
    have he : bs[i.val] = sliceBuyer v i hq := by simp [bs, List.getElem_ofFn]
    have hi := hvs.get (i := i.val) hb (by simp [hlen])
    simp only [List.get_eq_getElem] at hi
    rwa [he] at hi
  choose types ht using htypes
  let allocation := List.ofFn fun i : Fin k => ((sliceBuyer v i hq).valuation (types i), slice types i)
  have hval : allocation.map Prod.fst = vs := by
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj _
      have hj' : j < k := by simpa using hj
      simpa using ht ⟨j,hj'⟩
  have hdisjoint : allocation.Pairwise fun p q => Disjoint p.2 q.2 := by
    rw [List.pairwise_ofFn]
    exact fun _ _ hij => slices_disjoint types hij.ne
  have h := allocation_le_hindsight allocation univ (fun _ _ => subset_univ _) hdisjoint
  rw [hval] at h
  apply le_trans _ h
  simp only [allocation, List.map_ofFn, Function.comp_apply, List.sum_ofFn]
  apply sum_le_sum
  intro i _
  have husable : usable i (types i) types := rfl
  haveI : Nonempty {col : Column k q // usable i (types i) col} := ⟨⟨types, husable⟩⟩
  have hs := le_sup' (fun col : {col : Column k q // usable i (types i) col} =>
    (v i col.val).value (slice types i)) (mem_univ ⟨types, husable⟩)
  exact (hLower i types).trans hs

theorem common_partition_prophet_lower {k q : ℕ} (hq : 0 < q) (lower : Fin k → ℚ)
    (hLower : ∀ i (col : Column k q), lower i ≤ (sliceValue i col).value (slice col i)) :
    ∑ i, lower i ≤ prophet (List.ofFn fun i : Fin k => earlyBuyer i hq) univ :=
  common_partition_prophet_lower_for sliceValue hq lower hLower

/-- The common partition in the low state and the full-inventory cover value
in the high state give additive contributions to expected prophet welfare. -/
theorem market_prophet_lower (n : ℕ) (lower : Fin (n+2) → ℚ)
    (hLower : ∀ i (col : Column (n+2) ((n+2)^12)), lower i ≤ (sliceValue i col).value (slice col i)) :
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
  rw [prophet_relabel, map_univ_equiv]
  have hweight : (0 : ℚ) ≤ 1 - 1 / (k : ℚ) := by
    apply sub_nonneg.mpr
    exact div_le_self (by norm_num) (by exact_mod_cast hk)
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (common_partition_prophet_lower hq lower hLower) hweight) le_rfl).trans
    (prophet_rare_lower early (lastValue k q) k hk univ)

/-- A lower bound on the price of each final-menu piece bounds the size of a
minimum full-inventory cover, using the explicit piece that covers all goods. -/
theorem optimal_final_cover_card {k q : ℕ} (hk : 0 < k) {δ : ℚ} (hδ : 0 < δ)
    (hfloor : δ ≤ Schedule.opening k - Schedule.c k) :
    ∃ J : Finset (Option (RegularRecord k q)),
      (finalMenu k q).covers J univ ∧ (lastValue k q).value univ = (finalMenu k q).cost J ∧
        (J.card : ℚ) * δ ≤ Schedule.opening k := by
  classical
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  let C := finalMenu k q
  let m : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := by
    apply Nat.cast_pos.mpr
    exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hk⟩⟩
  have hc := Schedule.c_nonneg hk
  have hp : 0 ≤ Schedule.opening k := by linarith
  obtain ⟨J,hJ,hcost⟩ := C.optimal_cover univ
  refine ⟨J,hJ,hcost,?_⟩
  have floor_per_piece (p : Option (RegularRecord k q)) : m * δ ≤ C.price p := by
    have base := mul_le_mul_of_nonneg_left hfloor hm.le
    cases p with
    | none =>
      change m * δ ≤ max 0 (m * Schedule.opening k)
      exact (mul_le_mul_of_nonneg_left (by linarith) hm.le).trans (le_max_right ..)
    | some R =>
      have hcredit := recordCredit_le_capacity R.val hk
      change m * δ ≤ max 0 (m * Schedule.opening k - recordCredit R.val)
      change recordCredit R.val ≤ m * Schedule.c k at hcredit
      calc
        m * δ ≤ m * Schedule.opening k - recordCredit R.val := by linarith
        _ ≤ _ := le_max_right ..
  have hmin := sum_le_sum (s := J) fun p _ => floor_per_piece p
  rw [sum_const, nsmul_eq_mul] at hmin
  have hmax := C.value_le_piece (none : Option (RegularRecord k q)) (S := univ) Subset.rfl
  change C.value univ ≤ max 0 (m * Schedule.opening k) at hmax
  rw [hcost, max_eq_right (mul_nonneg hm.le hp)] at hmax
  change (J.card : ℚ) * (m * δ) ≤ C.cost J at hmin
  have htotal := hmin.trans hmax
  apply le_of_mul_le_mul_left _ hm
  linarith only [htotal, show m * ((J.card : ℚ) * δ) = (J.card : ℚ) * (m * δ) by ring]

/-- The size bound for minimum covers is uniform in the number of types and
in the number of stages once the stages are sufficiently numerous. -/
theorem eventual_uniform_final_cover_card :
    ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ q : ℕ,
      ∃ J : Finset (Option (RegularRecord k q)),
        (finalMenu k q).covers J univ ∧ (lastValue k q).value univ = (finalMenu k q).cost J ∧
          J.card ≤ B := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := exists_rat_btwn (sub_pos.mpr opening_gt_c)
  obtain ⟨B, hB⟩ := exists_nat_gt ((opening + 1) / (δ : ℝ))
  have hc : Tendsto (fun k => (Schedule.c k : ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c, c] using Schedule.tendsto_r.const_sub (1 : ℝ)
  have hlim := (Schedule.tendsto_opening.sub hc).eventually_const_lt hgap
  have hupper := Schedule.tendsto_opening.eventually_lt_const (lt_add_one opening)
  refine ⟨B, ?_⟩
  filter_upwards [hlim, hupper, eventually_ge_atTop 1] with k hk hupper hkpos q
  have hfloor : δ ≤ Schedule.opening k - Schedule.c k := by exact_mod_cast hk.le
  obtain ⟨J, hJ, hcost, hcard⟩ := optimal_final_cover_card (q := q) hkpos (by exact_mod_cast hδ) hfloor
  refine ⟨J, hJ, hcost, ?_⟩
  have hcard' : (J.card : ℝ) * (δ : ℝ) ≤ (Schedule.opening k : ℝ) := by exact_mod_cast hcard
  have hlt : (J.card : ℝ) < (opening + 1) / (δ : ℝ) :=
    (lt_div_iff₀ hδ).mpr (hcard'.trans_lt hupper)
  exact_mod_cast (hlt.trans hB).le

/-- A single piece covering every item must have zero recorded sales. Its
price therefore equals that of the explicit full-inventory piece. -/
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
      exact (mem_sdiff.mp hin).2 (mem_biUnion.mpr ⟨i, mem_univ i, hx⟩)
    change max 0 (openingPrice k q - recordCredit R.val) = _
    simp [recordCredit, hempty, Valuation.normalized]

end
end SubadditiveProphet.Construction
