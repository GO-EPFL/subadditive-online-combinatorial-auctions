import SubadditiveProphet.Construction.SliceCoverCore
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
  let m : ℚ := H.card
  let discount := Schedule.lam i
  have hm : 0 < m := Nat.cast_pos.mpr (slice_card_pos i col)
  have hcost := covered_slice_lower H (slice_card_pos i col) (localMenu i col)
    (sliceMass i col) (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl)
    (div_pos hδ (by norm_num)) hN hE (Schedule.lam_pos hk i) (Schedule.lam_mem i).2
    (fun B => (div_le_div_of_nonneg_right (hpieces B.val B.property) (by norm_num)).trans
      ((Schedule.rebate_price_floor hk hr hT i (offered_mass_bounds B.property).1
        (offered_mass_bounds B.property).2).trans (le_max_right ..)))
    (fun mass => Schedule.rebate i mass / discount) (fun _ => le_max_right ..)
    (slice_product_cost hk hr hT i col) hoverlap
  change m * (1 - Schedule.sliceLoss i - E) ≤
    m * ((1-discount)/m * ((H ∩ H).card : ℚ) + discount*(localMenu i col).value (H ∩ H))
  rw [inter_self]
  change _ ≤ m * ((1-discount)/m * m + discount*(localMenu i col).value H)
  rw [div_mul_cancel₀ _ hm.ne']
  exact mul_le_mul_of_nonneg_left hcost hm.le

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

theorem equal_slice_size {k q : ℕ} (i : Fin k) (col : Column k q) :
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
