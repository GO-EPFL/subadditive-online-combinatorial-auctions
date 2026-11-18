import SubadditiveProphet.Construction.Market

/-! A successful sales record pays the opening price, including the expected
welfare of the independent rare buyer on the actual remaining inventory. -/
namespace SubadditiveProphet.Construction
open Finset CommonPartition
noncomputable section

theorem singleton_bound {α : Type} [DecidableEq α] (v : Valuation α) (S : Finset α)
    (unitPrice : ℚ) (h : ∀ x ∈ S, v.value {x} ≤ unitPrice) :
    v.value S ≤ S.card*unitPrice := by
  induction S using Finset.induction_on with
  | empty => simp [v.normalized]
  | @insert x S hx ih =>
    have hu := v.subadditive {x} S
    simp only [singleton_union] at hu
    have hv := ih fun a ha => h a (mem_insert_of_mem ha)
    have hw := h x (mem_insert_self x S)
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem sliceValue_le_card {k q} (i : Fin k) (col : Column k q) (S : Finset (Good k q)) :
    (sliceValue i col).value S ≤ ((S ∩ slice col i).card : ℚ) := by
  classical
  let H := slice col i
  let m : ℚ := H.card
  let n : ℚ := (S ∩ H).card
  have hm : 0 < m := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩
  have hc : (localMenu i col).value (S ∩ H) ≤ n*(1/m) := by
    apply singleton_bound (localMenu i col).valuation
    intro x _
    exact (localMenu i col).value_le_piece (Sum.inl x) Subset.rfl
  change m*(((1-Schedule.lam i)/m)*n + Schedule.lam i*(localMenu i col).value (S ∩ H)) ≤ n
  calc
    _ ≤ m*(((1-Schedule.lam i)/m)*n + Schedule.lam i*(n*(1/m))) := by
      gcongr
      exact (Schedule.lam_mem i).1
    _ = n := by field_simp; ring

theorem recordCredit_le_sales {k q} (R : SalesRecord k q) :
    recordCredit R ≤ ∑ i, ((R.sold i).card : ℚ) := by
  apply sum_le_sum
  intro i _
  simpa [inter_eq_left.mpr (R.inSlice i)] using sliceValue_le_card i (R.witness i) (R.sold i)

theorem regular_inventory_bound {k q} (R : RegularRecord k q)
    (S : Finset (Good k q)) (hS : S ⊆ R.val.leftover) :
    (lastValue k q).value S ≤ max 0 (openingPrice k q-recordCredit R.val) := by
  classical
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  exact (finalMenu k q).value_le_piece (some R) hS

theorem regular_online_cap {k q} (hk : 0 < k) (R : RegularRecord k q)
    (S : Finset (Good k q)) (hS : S ⊆ R.val.leftover)
    (floor : recordCredit R.val ≤ openingPrice k q) :
    recordCredit R.val + online [rareBuyer (lastValue k q) k hk] S ≤ openingPrice k q := by
  rw [online_rareBuyer]
  have h := regular_inventory_bound R S hS
  rw [max_eq_right (sub_nonneg.mpr floor)] at h
  linarith

theorem market_goods_pos (n : ℕ) : 0 < (market n).goods := by
  change 0 < Fintype.card (Good (n+2) ((n+2)^12))
  exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,by omega⟩⟩

end
end SubadditiveProphet.Construction
