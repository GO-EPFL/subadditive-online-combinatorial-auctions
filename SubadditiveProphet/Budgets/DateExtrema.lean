import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! On a finite ordered grid, a decreasing weight is maximized by the first
dates and minimized by the last dates of a prescribed count. -/
namespace SubadditiveProphet.Budgets
open Finset

def lateDates (k m : ℕ) : Finset (Fin k) := univ.filter fun i => m ≤ i.val

@[simp] theorem mem_lateDates {k m : ℕ} {i : Fin k} :
    i ∈ lateDates k m ↔ m ≤ i.val := by simp [lateDates]

theorem lateDates_map_val (k m : ℕ) :
    (lateDates k m).map Fin.valEmbedding = Finset.Ico m k := by
  by_cases hm : m < k
  · have he : lateDates k m = Ici (⟨m,hm⟩ : Fin k) := by
      ext i
      simp only [mem_lateDates,mem_Ici]
      rfl
    rw [he,Fin.map_valEmbedding_Ici]
  · have he : lateDates k m = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      intro i hi
      have hv := mem_lateDates.mp hi
      omega
    rw [he,map_empty,Finset.Ico_eq_empty (by omega)]

@[simp] theorem card_lateDates (k m : ℕ) : (lateDates k m).card = k-m := by
  rw [← card_map Fin.valEmbedding,lateDates_map_val,Nat.card_Ico]

theorem lateDates_min_sum {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℝ) (hf : Antitone f) :
    (∑ i ∈ lateDates k (k-S.card), f i) ≤ ∑ i ∈ S, f i := by
  classical
  let m := k-S.card
  let L := lateDates k m
  have hs : S.card ≤ k := by simpa using card_le_univ S
  have hEq : L.card = S.card := by simp [L,m]; omega
  change (∑ i ∈ L, f i) ≤ ∑ i ∈ S, f i
  by_cases hm : m < k
  · let boundary : Fin k := ⟨m,hm⟩
    have hn : (∑ i ∈ L \ S, f i) ≤ ((L \ S).card : ℝ)*f boundary := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      have he := mem_lateDates.mp (mem_sdiff.mp hi).1
      exact hf (show boundary ≤ i from he)
    have hp : ((S \ L).card : ℝ)*f boundary ≤ ∑ i ∈ S \ L, f i := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      have he : ¬ m ≤ i.val := fun h => (mem_sdiff.mp hi).2 (mem_lateDates.mpr h)
      exact hf (show i ≤ boundary by change i.val ≤ m; omega)
    have hCard : (L \ S).card = (S \ L).card := by
      have h₁ := card_sdiff_add_card_inter L S
      have h₂ := card_sdiff_add_card_inter S L
      rw [inter_comm S L] at h₂
      omega
    have hL := sum_sdiff (f := f) (inter_subset_left : L ∩ S ⊆ L)
    have hS := sum_sdiff (f := f) (inter_subset_right : L ∩ S ⊆ S)
    rw [sdiff_inter_self_left] at hL
    rw [sdiff_inter_self_right] at hS
    rw [hCard] at hn
    linarith only [hn,hp,hL,hS]
  · have hzero : L.card = 0 := by simp [L]; omega
    have hsz : S.card = 0 := hEq.symm.trans hzero
    simp [card_eq_zero.mp hzero,card_eq_zero.mp hsz]

theorem earlyDates_max_sum {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℝ) (hf : Antitone f) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ univ \ lateDates k S.card, f i := by
  have h := lateDates_min_sum (univ \ S) f hf
  have hs : (univ \ S).card = k-S.card := by simp [card_sdiff_of_subset (subset_univ S)]
  have hle : S.card ≤ k := by simpa using card_le_univ S
  rw [hs, show k-(k-S.card)=S.card by omega] at h
  have h₁ := sum_sdiff (f := f) (subset_univ S)
  have h₂ := sum_sdiff (f := f) (subset_univ (lateDates k S.card))
  linarith only [h,h₁,h₂]

end SubadditiveProphet.Budgets
