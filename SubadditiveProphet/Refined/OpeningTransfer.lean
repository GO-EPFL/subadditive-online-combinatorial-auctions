import SubadditiveProphet.Refined.Inventory
import SubadditiveProphet.Refined.Prophet
import SubadditiveProphet.Refined.LargeInventory

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology
noncomputable section

def finiteCredit : ℚ := 31/100000

theorem cast_finiteCredit : (finiteCredit : ℝ) = complementaryCredit := by
  norm_num [finiteCredit,complementaryCredit]

def baseOpeningOnGrid (k : ℕ) : ℚ := Schedule.openingOnGrid k-finiteCredit

def baseRecordCredit {k q : ℕ} (R : SalesRecord k q) : ℚ :=
  ∑ i, (baseSliceValue i (R.witness i)).value (R.sold i)

def baseRecordPrice {k q : ℕ} (R : SalesRecord k q) : ℚ :=
  max 0 (Fintype.card (Good k q) * baseOpeningOnGrid k - baseRecordCredit R)

def proportionalRecordPrice {k q : ℕ} (R : SalesRecord k q) : ℚ :=
  max 0 (Fintype.card (Good k q) * baseOpeningOnGrid k - recordCredit R)

theorem recordCredit_le_base {k q : ℕ} (R : SalesRecord k q) :
    recordCredit R ≤ baseRecordCredit R := by
  classical
  apply sum_le_sum
  intro i _
  change (baseSliceValue i (R.witness i)).proportionalValue (slice (R.witness i) i) (R.sold i) ≤ _
  simpa only [inter_eq_left.mpr (R.inSlice i)] using
    (baseSliceValue i (R.witness i)).proportionalValue_le (slice (R.witness i) i) (R.sold i)

private theorem baseRecordCredit_le_capacity {k q : ℕ} (R : SalesRecord k q) (hk : 0 < k) :
    baseRecordCredit R ≤ Fintype.card (Good k q) * SubadditiveProphet.Schedule.c k := by
  calc
    _ ≤ ∑ i, ((R.sold i).card : ℚ) := by
      apply sum_le_sum
      intro i _
      simpa only [inter_eq_left.mpr (R.inSlice i)] using baseSliceValue_le_card i (R.witness i) (R.sold i)
    _ ≤ ((Construction.opportunities R).card : ℚ) := by
      exact_mod_cast (Construction.sales_le_opportunities R)
    _ = _ := Construction.opportunities_card_eq R hk

theorem eventually_base_price_floor :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ SubadditiveProphet.Schedule.c k ≤ baseOpeningOnGrid k := by
  have ho : Tendsto (fun k => (baseOpeningOnGrid k : ℝ)) atTop (𝓝 baseOpening) := by
    simpa [baseOpeningOnGrid, opening, cast_finiteCredit] using openingOnGrid_tendsto.sub_const complementaryCredit
  have hc : Tendsto (fun k => (SubadditiveProphet.Schedule.c k : ℝ)) atTop (𝓝 c) := by
    simpa [SubadditiveProphet.Schedule.c, c] using
      (tendsto_const_nhds (x := (1:ℝ))).sub SubadditiveProphet.Schedule.tendsto_r
  filter_upwards [(ho.sub hc).eventually_const_lt (sub_pos.mpr base_opening_gt_capacity), eventually_ge_atTop 1]
    with k h hk
  exact ⟨by omega, Rat.cast_le.mp (sub_pos.mp h).le⟩

/-- Raising the opening price adds one copy of the credit to each piece in
a cover, even after all early values have been reduced. -/
theorem final_price_eq_proportional_add {k q : ℕ} (hk : 0 < k)
    (hP : SubadditiveProphet.Schedule.c k ≤ baseOpeningOnGrid k) (R : RegularRecord k q) :
    (finalMenu k q).price (some R) =
      proportionalRecordPrice R.val + (Fintype.card (Good k q) : ℚ)*finiteCredit := by
  have hp : 0 ≤ (Fintype.card (Good k q) : ℚ)*baseOpeningOnGrid k-recordCredit R.val := by
    apply sub_nonneg.mpr
    exact (recordCredit_le_capacity R.val hk).trans (mul_le_mul_of_nonneg_left hP (by positivity))
  have hδ : 0 ≤ (Fintype.card (Good k q) : ℚ)*finiteCredit := mul_nonneg (by positivity) (by norm_num [finiteCredit])
  have hOpening : openingPrice k q - recordCredit R.val =
      ((Fintype.card (Good k q):ℚ)*baseOpeningOnGrid k-recordCredit R.val) +
        (Fintype.card (Good k q):ℚ)*finiteCredit := by
    unfold openingPrice baseOpeningOnGrid
    ring
  change max 0 (openingPrice k q-recordCredit R.val) = _
  rw [hOpening, max_eq_right (add_nonneg hp hδ), proportionalRecordPrice, max_eq_right hp]

theorem base_price_le_proportional {k q : ℕ} (R : SalesRecord k q) :
    baseRecordPrice R ≤ proportionalRecordPrice R := by
  unfold baseRecordPrice proportionalRecordPrice
  exact max_le_max_left _ (sub_le_sub_left (recordCredit_le_base R) _)

private theorem normalized_final_cover_transfer {k q : ℕ} (hk : 0 < k)
    (hP : SubadditiveProphet.Schedule.c k ≤ baseOpeningOnGrid k) (J : Finset (RegularRecord k q)) :
    ((∑ R ∈ J, (finalMenu k q).price (some R) / Fintype.card (Good k q) : ℚ) : ℝ) =
      ((∑ R ∈ J, proportionalRecordPrice R.val / Fintype.card (Good k q) : ℚ):ℝ) +
        (J.card:ℝ)*complementaryCredit := by
  let M : ℚ := Fintype.card (Good k q)
  have hM : 0 < M := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk)
  have hEq : (∑ R ∈ J, (finalMenu k q).price (some R) / Fintype.card (Good k q)) =
      (∑ R ∈ J, proportionalRecordPrice R.val / Fintype.card (Good k q)) +
        (J.card:ℚ)*finiteCredit := by
    simp only [final_price_eq_proportional_add hk hP,add_div,sum_add_distrib]
    change _ + ∑ R ∈ J, M*finiteCredit/M = _
    rw [mul_comm M, mul_div_cancel_right₀ _ hM.ne', sum_const, nsmul_eq_mul]
  have h := congrArg (fun x : ℚ => (x : ℝ)) hEq
  push_cast at h ⊢
  rwa [cast_finiteCredit] at h

theorem uniform_cover_budget_of_base_cases
    (two : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ J : Finset (RegularRecord k (k^12)), J.card = 2 →
        (univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun R => R.val.leftover) →
        baseCover+complementaryCredit-e k ≤
        ((∑ R ∈ J, proportionalRecordPrice R.val / Fintype.card (Good k (k^12)) : ℚ):ℝ))
    (middle : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ J : Finset (RegularRecord k (k^12)), 3 ≤ J.card → J.card ≤ 7 →
        (univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun R => R.val.leftover) →
        baseCover-e k ≤
        ((∑ R ∈ J, baseRecordPrice R.val / Fintype.card (Good k (k^12)) : ℚ):ℝ)) :
    ∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ J : Finset (RegularRecord k (k^12)), 2 ≤ J.card → J.card ≤ N →
        (univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun R => R.val.leftover) →
        baseCover+3*complementaryCredit-e k ≤
        ((∑ R ∈ J, (finalMenu k (k^12)).price (some R) / Fintype.card (Good k (k^12)) : ℚ):ℝ) := by
  intro N
  obtain ⟨a,ha,hA⟩ := two
  obtain ⟨b,hb,hB⟩ := middle
  obtain ⟨c,hc,hC⟩ := uniform_large_cover_budget N
  let e (k : ℕ) := max (a k) (max (b k) (c k))
  refine ⟨e,by simpa [e] using ha.max (hb.max hc),?_⟩
  filter_upwards [hA,hB,hC,eventually_base_price_floor] with k hA hB hC hk J hj hn hcover
  by_cases h2 : J.card = 2
  · have h := hA J h2 hcover
    rw [normalized_final_cover_transfer hk.1 hk.2 J,h2]
    have ha' : a k ≤ e k := le_max_left _ _
    push_cast at h ⊢
    linarith only [h,ha']
  by_cases h7 : J.card ≤ 7
  · have h := hB J (by omega) h7 hcover
    have hb' : b k ≤ e k := (le_max_left _ _).trans (le_max_right _ _)
    have hδ : 3*complementaryCredit ≤ (J.card:ℝ)*complementaryCredit := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ J.card by omega)) (by norm_num [complementaryCredit])
    have hp : (∑ R ∈ J, baseRecordPrice R.val / Fintype.card (Good k (k^12))) ≤
        ∑ R ∈ J, proportionalRecordPrice R.val / Fintype.card (Good k (k^12)) :=
      sum_le_sum fun _ _ => div_le_div_of_nonneg_right (base_price_le_proportional _) (Nat.cast_nonneg _)
    have hp' := (Rat.cast_le (K := ℝ)).mpr hp
    rw [normalized_final_cover_transfer hk.1 hk.2 J]
    linarith only [h,hb',hδ,hp']
  · have hc' : c k ≤ e k := (le_max_right _ _).trans (le_max_right _ _)
    exact (sub_le_sub_left hc' _).trans
      (hC (k^12) (RegularRecord k (k^12)) J id (by omega) hn hcover)

end
end SubadditiveProphet.Refined
