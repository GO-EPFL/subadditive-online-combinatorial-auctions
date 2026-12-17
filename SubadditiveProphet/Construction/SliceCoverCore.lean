import SubadditiveProphet.Construction.Online
import Mathlib.Data.Rat.BigOperators

namespace SubadditiveProphet.Construction

open Finset

/-- Transfer a product bound on normalized piece costs to the value of the
full part. A price floor bounds the number of bulk pieces to which the
overlap estimate must apply. -/
theorem covered_slice_lower {α : Type} [Fintype α] [DecidableEq α]
    (H : Finset α) (hH : 0 < H.card) {offeredPiece : Finset α → Prop}
    [Fintype (α ⊕ {B : Finset α // offeredPiece B})]
    (C : CoverMenu α (α ⊕ {B : Finset α // offeredPiece B}))
    (mass : Finset α → ℚ) (hMass : ∀ S, mass S = (S.card : ℚ) / H.card)
    (hSingle : ∀ x, C.piece (.inl x) = {x} ∧ C.price (.inl x) = 1 / (H.card : ℚ))
    (hBulk : ∀ B, C.piece (.inr B) = B.val)
    {floor loss discount E : ℚ} {N : ℕ} (hfloorPos : 0 < floor)
    (hN : 1 ≤ (N : ℚ)*floor) (hE : 0 ≤ E) (hdiscount : 0 < discount) (hdiscountUpper : discount ≤ 1)
    (hfloor : ∀ B, floor ≤ C.price (.inr B)) (rebate : ℚ → ℚ)
    (hRebate : ∀ B, mass B.val - rebate (mass B.val) ≤ C.price (.inr B))
    (hProduct : ∀ J : Finset {B : Finset α // offeredPiece B},
      1 - loss/discount ≤ (∑ B ∈ J, (mass B.val - rebate (mass B.val))) +
        ∏ B ∈ J, (1 - mass B.val))
    (hoverlap : ∀ J : Finset {B : Finset α // offeredPiece B}, J.card ≤ N →
      (∏ B ∈ J, (1 - mass B.val)) - E ≤ mass (H \ J.biUnion Subtype.val)) :
    1 - loss - E ≤ 1 - discount + discount*C.value H := by
  classical
  let m : ℚ := H.card
  have hm : 0 < m := Nat.cast_pos.mpr hH
  have hOne : C.value H ≤ 1 := by
    calc
      _ ≤ (H.card : ℚ) * (1/m) := singleton_bound C.valuation H (1/m)
        (fun x _ => by
          have h := C.value_le_piece (Sum.inl x) (S := {x}) (by rw [(hSingle x).1])
          rwa [(hSingle x).2] at h)
      _ = 1 := by change m * (1/m) = 1; field_simp [hm.ne']
  obtain ⟨J, hJ, hcost⟩ := C.optimal_cover H
  let L := J.toLeft
  let R := J.toRight
  have hsplit : C.value H = (L.card : ℚ) / m + ∑ B ∈ R, C.price (Sum.inr B) := by
    rw [hcost, CoverMenu.cost, sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [(hSingle _).2]
    change (∑ _ ∈ L, (1/m)) + _ = _
    rw [sum_const, nsmul_eq_mul, mul_one_div]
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
      rw [(hSingle y).1] at hxe
      rw [mem_singleton.mp hxe]
      exact mem_toLeft.mpr he
    | inr B =>
      rw [hBulk B] at hxe
      exact (hxR (mem_biUnion.mpr ⟨B, mem_toRight.mpr he, hxe⟩)).elim
  have hsingleLower : mass (H \ R.biUnion Subtype.val) ≤ (L.card : ℚ) / m := by
    rw [hMass]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hmissing) hm.le
  have hbulkLower : (∑ B ∈ R, (mass B.val - rebate (mass B.val))) ≤
      ∑ B ∈ R, C.price (Sum.inr B) := sum_le_sum fun _ _ => hRebate _
  have hvalue : 1 - loss / discount - E ≤ C.value H := by
    have hproduct := hProduct R
    have hmiss := (hoverlap R hR).trans hsingleLower
    linarith only [hproduct, hmiss, hbulkLower, hsplit]
  have hscaled := mul_le_mul_of_nonneg_left hvalue hdiscount.le
  have hscaledEq : discount * (1 - loss / discount - E) =
      discount - loss - discount*E := by
    field_simp [hdiscount.ne']
  rw [hscaledEq] at hscaled
  have herr : discount * E ≤ E := mul_le_of_le_one_left hE hdiscountUpper
  linarith only [hscaled,herr]

end SubadditiveProphet.Construction
