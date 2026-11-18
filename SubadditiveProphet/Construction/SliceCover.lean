import SubadditiveProphet.Construction.Online
import SubadditiveProphet.Construction.SliceSchedule
import SubadditiveProphet.Construction.SliceSum
import Mathlib.Data.Rat.BigOperators

namespace SubadditiveProphet.Construction
open Finset CommonPartition Filter Topology
noncomputable section

/-- Counting mass relative to the slice used by the buyer. -/
def sliceMass {k q : ℕ} (i : Fin k) (col : Column k q) (B : Finset (Good k q)) : ℚ :=
  (B.card : ℚ) / (slice col i).card

private theorem slice_card_pos {k q : ℕ} (i : Fin k) (col : Column k q) :
    0 < (slice col i).card :=
  card_pos.mpr ⟨fun _ => i, mem_slice.mpr rfl⟩

theorem offered_subset_slice {k q : ℕ} {i : Fin k} {col : Column k q} {B : Finset (Good k q)}
    (h : offered i col B) : B ⊆ slice col i := by
  obtain ⟨s, p, _, _, hB⟩ := h
  exact fun _ hx => mem_slice.mpr ((hB _).mp hx).1

private theorem offered_mass_bounds {k q : ℕ} {i : Fin k} {col : Column k q}
    {B : Finset (Good k q)} (h : offered i col B) :
    0 ≤ sliceMass i col B ∧ sliceMass i col B ≤ 1 := by
  have hm : (0:ℚ) < (slice col i).card := by exact_mod_cast slice_card_pos i col
  unfold sliceMass
  exact ⟨by positivity, (div_le_one hm).mpr (by exact_mod_cast card_le_card (offered_subset_slice h))⟩

private theorem slice_product_cost {k q : ℕ} (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (i : Fin k) (col : Column k q)
    (J : Finset {B : Finset (Good k q) // offered i col B}) :
    1 - Schedule.sliceLoss i / Schedule.lam i ≤
      (∑ B ∈ J, (sliceMass i col B.val - Schedule.rebate i (sliceMass i col B.val) / Schedule.lam i)) +
        ∏ B ∈ J, (1 - sliceMass i col B.val) := by
  let mass (B : {B : Finset (Good k q) // offered i col B}) : ℚ := sliceMass i col B.val
  have h := Schedule.rebate_product_bound hk hr hT i (J.toList.map mass) (by
    intro m hm
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hm
    exact offered_mass_bounds B.property)
  simp only [SliceProduct.saving, SliceProduct.miss, List.map_map, Function.comp_def,
    sum_map_toList, prod_map_toList] at h
  change 1 - Schedule.sliceLoss i / Schedule.lam i ≤
    (∑ B ∈ J, (mass B - Schedule.rebate i (mass B) / Schedule.lam i)) + ∏ B ∈ J, (1 - mass B)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [sum_sub_distrib]
  linarith only [h]

/-- A mass floor for the offered bulk pieces bounds the number in an optimal
cover. On the rest of the slice the cover pays the singleton rate. -/
theorem full_slice_value_lower_of_overlap {k q N : ℕ} {δ E : ℚ}
    (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (hδ : 0 < δ) (hN : 1 ≤ (N:ℚ) * (δ/10)) (hE : 0 ≤ E) (i : Fin k) (col : Column k q)
    (hpieces : ∀ B, offered i col B → δ ≤ sliceMass i col B)
    (hoverlap : ∀ J : Finset {B : Finset (Good k q) // offered i col B}, J.card ≤ N →
      (∏ B ∈ J, (1 - sliceMass i col B.val)) - E ≤
        sliceMass i col ((slice col i) \ J.biUnion Subtype.val)) :
    ((slice col i).card : ℚ) * (1 - Schedule.sliceLoss i - E) ≤
      (sliceValue i col).value (slice col i) := by
  classical
  let H := slice col i
  let C := localMenu i col
  let m : ℚ := H.card
  let discount := Schedule.lam i
  have hm : 0 < m := Nat.cast_pos.mpr (slice_card_pos i col)
  have hdiscount : 0 < discount := Schedule.lam_pos hk i
  have hOne : C.value H ≤ 1 := by
    calc
      _ ≤ (H.card : ℚ) * (1/m) := singleton_bound C.valuation H (1/m)
        (fun x _ => C.value_le_piece (Sum.inl x) Subset.rfl)
      _ = 1 := by change m * (1/m) = 1; field_simp [hm.ne']
  obtain ⟨J, hJ, hcost⟩ := C.optimal_cover H
  let L := J.toLeft
  let R := J.toRight
  have hsplit : C.value H = (L.card : ℚ) / m + ∑ B ∈ R, C.price (Sum.inr B) := by
    rw [hcost, CoverMenu.cost, sum_sum_eq_sum_toLeft_add_sum_toRight]
    change (∑ _ ∈ L, (1/m)) + _ = _
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  have hfloor (B : {B : Finset (Good k q) // offered i col B}) : δ/10 ≤ C.price (Sum.inr B) := by
    have h := offered_mass_bounds B.property
    calc
      _ ≤ sliceMass i col B.val / 10 := by gcongr; exact hpieces B.val B.property
      _ ≤ sliceMass i col B.val - Schedule.rebate i (sliceMass i col B.val) / discount :=
        Schedule.rebate_price_floor hk hr hT i h.1 h.2
      _ ≤ _ := le_max_right _ _
  have hsum := sum_le_sum (s := R) (fun B _ => hfloor B)
  rw [sum_const, nsmul_eq_mul] at hsum
  have hsingle : 0 ≤ (L.card : ℚ) / m := by positivity
  have hR : R.card ≤ N := by
    have hR' : (R.card : ℚ) ≤ N :=
      le_of_mul_le_mul_right (hsum.trans ((by linarith only [hOne, hsplit, hsingle] :
        (∑ B ∈ R, C.price (Sum.inr B)) ≤ 1).trans hN)) (by positivity)
    exact_mod_cast hR'
  have hmissing : H \ R.biUnion Subtype.val ⊆ L := by
    intro x hx
    obtain ⟨hxH, hxR⟩ := mem_sdiff.mp hx
    obtain ⟨entry, he, hxe⟩ := mem_biUnion.mp (hJ hxH)
    cases entry with
    | inl y =>
      change x ∈ {y} at hxe
      rw [mem_singleton.mp hxe]
      exact mem_toLeft.mpr he
    | inr B =>
      exact (hxR (mem_biUnion.mpr ⟨B, mem_toRight.mpr he, hxe⟩)).elim
  have hsingleLower : sliceMass i col (H \ R.biUnion Subtype.val) ≤ (L.card : ℚ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hmissing) hm.le
  have hbulk : (∑ B ∈ R, (sliceMass i col B.val - Schedule.rebate i (sliceMass i col B.val) / discount)) ≤
      ∑ B ∈ R, C.price (Sum.inr B) := sum_le_sum fun _ _ => le_max_right _ _
  have hvalue : 1 - Schedule.sliceLoss i / discount - E ≤ C.value H := by
    have hproduct := slice_product_cost hk hr hT i col R
    have hmiss := (hoverlap R hR).trans hsingleLower
    linarith only [hproduct, hmiss, hbulk, hsplit]
  have hscaled := mul_le_mul_of_nonneg_left hvalue hdiscount.le
  have hscaledEq : discount * (1 - Schedule.sliceLoss i / discount - E) =
      discount - Schedule.sliceLoss i - discount*E := by
    field_simp [hdiscount.ne']
  rw [hscaledEq] at hscaled
  have herr : discount * E ≤ E := mul_le_of_le_one_left hE (Schedule.lam_mem i).2
  have hunit : 1 - Schedule.sliceLoss i - E ≤ (1-discount)/m*m + discount*C.value H := by
    rw [div_mul_cancel₀ _ hm.ne']
    linarith only [hscaled,herr]
  change m * (1-Schedule.sliceLoss i-E) ≤
    m * ((1-discount)/m * ((H ∩ H).card : ℚ) + discount*C.value (H ∩ H))
  rw [inter_self]
  exact mul_le_mul_of_nonneg_left hunit hm.le

/-- The mass floor of one percent limits an optimal cover of the slice to at
most one thousand bulk pieces. -/
theorem full_slice_value_lower {k q : ℕ} {E : ℚ}
    (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (hE : 0 ≤ E) (i : Fin k) (col : Column k q)
    (hpieces : ∀ B, offered i col B → 1/100 ≤ sliceMass i col B)
    (hoverlap : ∀ J : Finset {B : Finset (Good k q) // offered i col B}, J.card ≤ 1000 →
      (∏ B ∈ J, (1 - sliceMass i col B.val)) - E ≤
        sliceMass i col ((slice col i) \ J.biUnion Subtype.val)) :
    ((slice col i).card : ℚ) * (1 - Schedule.sliceLoss i - E) ≤
      (sliceValue i col).value (slice col i) :=
  full_slice_value_lower_of_overlap hk hr hT (by norm_num) (by norm_num) hE i col hpieces hoverlap

private theorem equal_slice_size {k q : ℕ} (i : Fin k) (col : Column k q) :
    Fintype.card (Good k q) = k * (slice col i).card := by
  have hdisjoint : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (slice col) :=
    fun _ _ _ _ hij => slices_disjoint col hij
  have h := card_biUnion hdisjoint
  rw [slices_cover, card_univ] at h
  calc
    _ = ∑ j : Fin k, (slice col j).card := h
    _ = ∑ _j : Fin k, (slice col i).card := by simp only [slice_card]
    _ = _ := by simp

/-- Summing the pointwise lower bounds over any common column gives the
aggregate with the average of the finite date-wise losses. -/
theorem full_slice_lower_sum {k q : ℕ} {E : ℚ} (hk : 1 < k)
    (lowerBound : ∀ (i : Fin k) (col : Column k q),
      ((slice col i).card : ℚ) * (1 - Schedule.sliceLoss i - E) ≤ (sliceValue i col).value (slice col i)) :
    ∃ lower : Fin k → ℚ,
      (∀ i (col : Column k q), lower i ≤ (sliceValue i col).value (slice col i)) ∧
      (∑ i, lower i) = (Fintype.card (Good k q) : ℚ) * (1 - Schedule.averageSliceLoss k - E) := by
  let M : ℚ := Fintype.card (Good k q)
  have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨fun i => (M/(k:ℚ))*(1 - Schedule.sliceLoss i - E), ?_, ?_⟩
  · intro i col
    have hsize : M/(k:ℚ) = ((slice col i).card : ℚ) := by
      apply (div_eq_iff hk').mpr
      rw [mul_comm]
      change (Fintype.card (Good k q) : ℚ) = (k:ℚ)*((slice col i).card : ℚ)
      exact_mod_cast equal_slice_size i col
    rw [hsize]
    exact lowerBound i col
  · rw [← mul_sum]
    simp only [Schedule.averageSliceLoss, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    change M / (k:ℚ) * _ = M * _
    field_simp [hk']

/-- The probability estimates on a finite slice supply the complete
full-slice premise of the asymptotic prophet bound. -/
theorem eventual_full_slice_lower {E : ℕ → ℚ}
    (hE : Tendsto (fun k => (E k : ℝ)) atTop (𝓝 0))
    (hfinite : ∀ᶠ k in atTop, 0 ≤ E k ∧ ∀ (i : Fin k) (col : Column k (k^12)),
      (∀ B, offered i col B → 1/100 ≤ sliceMass i col B) ∧
      (∀ J : Finset {B : Finset (Good k (k^12)) // offered i col B}, J.card ≤ 1000 →
        (∏ B ∈ J, (1 - sliceMass i col B.val)) - E k ≤
          sliceMass i col ((slice col i) \ J.biUnion Subtype.val))) :
    ∃ sliceError : ℕ → ℝ, Tendsto sliceError atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ lower : Fin (n+2) → ℚ,
        (∀ i (col : Column (n+2) ((n+2)^12)), lower i ≤ (sliceValue i col).value (slice col i)) ∧
        (market n).goods * (1 - Dstar - 3*H - sliceError n) ≤ ((∑ i, lower i : ℚ) : ℝ) := by
  let error (k : ℕ) : ℝ := (Schedule.averageSliceLoss k : ℝ) - (Dstar+3*H) + (E k : ℝ)
  have herror : Tendsto error atTop (𝓝 0) := by
    exact (by simpa [error] using (Schedule.tendsto_averageSliceLoss.sub_const (Dstar+3*H)).add hE)
  let hshift := tendsto_add_atTop_nat 2
  refine ⟨fun n => error (n+2), herror.comp hshift, ?_⟩
  filter_upwards [hshift.eventually Schedule.eventually_slice_parameters, hshift.eventually hfinite] with n hparams hf
  obtain ⟨lower, hlower, heq⟩ := full_slice_lower_sum hparams.1 (fun i col =>
    full_slice_value_lower hparams.1 hparams.2.1 hparams.2.2 hf.1 i col (hf.2 i col).1 (hf.2 i col).2)
  refine ⟨lower, hlower, le_of_eq ?_⟩
  have heq' := congrArg (fun x : ℚ => (x : ℝ)) heq
  change (Fintype.card (Good (n+2) ((n+2)^12)) : ℝ) * (1 - Dstar - 3*H - error (n+2)) = _
  push_cast at heq' ⊢
  rw [heq']
  dsimp only [error]
  ring

end
end SubadditiveProphet.Construction
