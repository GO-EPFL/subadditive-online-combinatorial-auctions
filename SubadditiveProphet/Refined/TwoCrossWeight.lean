import SubadditiveProphet.Refined.OutsidePairAccounting
import SubadditiveProphet.Refined.ComplementaryGrid

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset
noncomputable section
variable {k q : ℕ}

def goodComplementaryDates (W : Fin 2 → Construction.Path k q) : Finset (Fin k × Fin k) :=
  complementaryDates W \ crossColumnPairs W

private theorem clean_pair_weights (W : Fin 2 → Construction.Path k q) (b : Fin k → ℝ) :
    let H := synchronousDates W
    let E := (univ : Finset (Fin k)).filter Schedule.early
    let L := univ \ E
    let e' := ∑ i ∈ E \ H, b i
    let l' := ∑ i ∈ L \ H, b i
    (∑ p ∈ complementaryDates W, b p.1*b p.2) = l'^2+2*e'*l' := by
  classical
  dsimp only
  let H := synchronousDates W
  let E := (univ : Finset (Fin k)).filter Schedule.early
  let L := univ \ E
  let X := E \ H
  let Y := L \ H
  have hEq : complementaryDates W = (Y ×ˢ Y) ∪ (X ×ˢ Y) ∪ (Y ×ˢ X) := by
    ext p
    rcases p with ⟨s,t⟩
    simp only [complementaryDates,H,X,Y,L,E,mem_filter,mem_univ,true_and,mem_union,mem_product,mem_sdiff]
    tauto
  have hDis : Disjoint X Y := disjoint_left.mpr fun i hx hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_sdiff.mp hx).1
  have h₁ : Disjoint (Y ×ˢ Y) (X ×ˢ Y) := disjoint_left.mpr fun p hp hq => disjoint_left.mp hDis (mem_product.mp hq).1 (mem_product.mp hp).1
  have h₂ : Disjoint (Y ×ˢ Y) (Y ×ˢ X) := disjoint_left.mpr fun p hp hq => disjoint_left.mp hDis (mem_product.mp hq).2 (mem_product.mp hp).2
  have h₃ : Disjoint (X ×ˢ Y) (Y ×ˢ X) := disjoint_left.mpr fun p hp hq => disjoint_left.mp hDis (mem_product.mp hp).1 (mem_product.mp hq).1
  change _ = (∑ i ∈ Y, b i)^2 + 2*(∑ i ∈ X, b i)*(∑ i ∈ Y, b i)
  rw [hEq,sum_union (disjoint_union_left.mpr ⟨h₂,h₃⟩),sum_union h₁]
  simp only [sum_product,← mul_sum,← sum_mul]
  ring

/-- The omitted pairs come from the shared dates in either coordinate
and from at most one cross-column collision per date. -/
theorem goodComplementaryDates_weight_lower (W : Fin 2 → Construction.Path k q) (b : Fin k → ℝ)
    (cap : ℝ) (hb : ∀ i, b i ∈ Set.Icc 0 cap) (hcap : 0 ≤ cap) :
    let E := (univ : Finset (Fin k)).filter Schedule.early
    let L := univ \ E
    let e := ∑ i ∈ E, b i
    let l := ∑ i ∈ L, b i
    l^2+2*e*l-2*(e+l)*cap*(synchronousDates W).card-cap^2*k ≤
      ∑ p ∈ goodComplementaryDates W, b p.1*b p.2 := by
  classical
  dsimp only
  let H := synchronousDates W
  let E := (univ : Finset (Fin k)).filter Schedule.early
  let L := univ \ E
  let e := ∑ i ∈ E, b i
  let l := ∑ i ∈ L, b i
  let e' := ∑ i ∈ E \ H, b i
  let l' := ∑ i ∈ L \ H, b i
  have he : 0 ≤ e' ∧ e' ≤ e := ⟨sum_nonneg (fun i _ => (hb i).1),
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => (hb i).1)⟩
  have hl : 0 ≤ l' ∧ l' ≤ l := ⟨sum_nonneg (fun i _ => (hb i).1),
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => (hb i).1)⟩
  have hDrop : (e-e')+(l-l') ≤ cap*H.card := by
    have he₀ : e' + ∑ i ∈ E ∩ H, b i = e := by
      rw [← sum_union (disjoint_sdiff_inter E H),sdiff_union_inter]
    have hl₀ : l' + ∑ i ∈ L ∩ H, b i = l := by
      rw [← sum_union (disjoint_sdiff_inter L H),sdiff_union_inter]
    have hDis : Disjoint (E ∩ H) (L ∩ H) := disjoint_left.mpr fun i he hl =>
      (mem_sdiff.mp (mem_inter.mp hl).1).2 (mem_inter.mp he).1
    have hu : (E ∩ H) ∪ (L ∩ H) = H := by ext i; simp [L]; tauto
    have h := sum_le_sum (s := H) (fun i _ => (hb i).2)
    rw [sum_const,nsmul_eq_mul,mul_comm (H.card:ℝ)] at h
    conv at h => lhs; rw [← hu,sum_union hDis]
    linarith only [h,he₀,hl₀]
  have hLoss := (outside_square_weight_loss he hl).trans (by
    have hn : 0 ≤ 2*(e+l) := by linarith only [he.1,he.2,hl.1,hl.2]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hDrop hn)
  have hColl : (∑ p ∈ complementaryDates W ∩ crossColumnPairs W, b p.1*b p.2) ≤ cap^2*k := by
    have hw := sum_le_sum (s := complementaryDates W ∩ crossColumnPairs W)
      (fun p _ => mul_le_mul (hb p.1).2 (hb p.2).2 (hb p.2).1 hcap)
    rw [sum_const,nsmul_eq_mul,← pow_two] at hw
    have hC := (card_le_card (inter_subset_right : complementaryDates W ∩ crossColumnPairs W ⊆ crossColumnPairs W)).trans
      (crossColumnPairs_card W)
    exact hw.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (sq_nonneg cap)).trans_eq (mul_comm ..))
  have hPart : (∑ p ∈ goodComplementaryDates W, b p.1*b p.2) +
      (∑ p ∈ complementaryDates W ∩ crossColumnPairs W, b p.1*b p.2) =
      ∑ p ∈ complementaryDates W, b p.1*b p.2 := by
    unfold goodComplementaryDates
    rw [← sum_union (disjoint_sdiff_inter (complementaryDates W) (crossColumnPairs W)),sdiff_union_inter]
  rw [clean_pair_weights W b] at hPart
  change l^2+2*e*l-2*(e+l)*cap*H.card-cap^2*k ≤ _
  linarith only [hLoss,hPart,hColl]

end
end SubadditiveProphet.Refined.TwoBaseline
