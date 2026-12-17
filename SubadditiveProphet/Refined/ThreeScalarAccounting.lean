import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

open scoped BigOperators
open Finset

namespace SubadditiveProphet.Refined.ThreeRecords

variable {ι : Type*} [LinearOrder ι]

/-- The count of the dates strictly preceding this slice. -/
def earlierCount (D : Finset ι) (i : ι) : ℕ := (D.filter (· < i)).card

/-- Exact finite Fubini for prefix credits and suffix rebates. -/
theorem sum_earlier_mul_eq_sum_later (D E : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ D, (earlierCount E i:ℝ)*f i) =
      ∑ j ∈ E, ∑ i ∈ D.filter (j < ·), f i := by
  calc
    _ = ∑ i ∈ D, ∑ j ∈ E.filter (· < i), f i := by
      simp only [earlierCount, sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ D, ∑ j ∈ E, if j < i then f i else 0 := by
      simp only [sum_filter]
    _ = ∑ j ∈ E, ∑ i ∈ D.filter (j < ·), f i := by rw [sum_comm]; simp only [sum_filter]

private theorem cast_earlierCount (D : Finset ι) (i : ι) :
    (earlierCount D i:ℝ) = ∑ j ∈ D, if j < i then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [earlierCount]

/-- Two disjoint sets of dates contribute their cross term exactly once,
regardless of which occurrence comes first. -/
theorem cross_earlier_count (D E : Finset ι) (hDE : Disjoint D E) :
    (∑ i ∈ D, (earlierCount E i:ℝ))+(∑ j ∈ E, (earlierCount D j:ℝ)) =
      (D.card:ℝ)*E.card := by
  classical
  have h : (∑ j ∈ E, (earlierCount D j:ℝ)) =
      ∑ i ∈ D, ∑ j ∈ E, if i < j then (1:ℝ) else 0 := by
    simp only [cast_earlierCount]
    rw [sum_comm]
  rw [h]
  simp only [cast_earlierCount]
  rw [← sum_add_distrib]
  have hc (i : ι) (hi : i ∈ D) :
      (∑ j ∈ E, if j < i then (1:ℝ) else 0)+(∑ j ∈ E, if i < j then (1:ℝ) else 0) =
        E.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ j ∈ E, (1:ℝ) := sum_congr rfl (by
        intro j hj
        have hij : i ≠ j := by rintro rfl; exact disjoint_left.mp hDE hi hj
        rcases lt_or_gt_of_ne hij with hij | hji
        · simp [hij,not_lt_of_gt hij]
        · simp [hji,not_lt_of_gt hji])
      _ = _ := by simp
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]

/-- Within one set the strict prefix counts cover half of the unequal
ordered pairs. This holds even for empty sets. -/
theorem self_earlier_count (D : Finset ι) :
    2*(∑ i ∈ D, (earlierCount D i:ℝ)) = (D.card:ℝ)*((D.card:ℝ)-1) := by
  classical
  have h : (∑ i ∈ D, (earlierCount D i:ℝ)) =
      ∑ i ∈ D, ∑ j ∈ D, if i < j then (1:ℝ) else 0 := by
    simp only [cast_earlierCount]
    exact sum_comm
  rw [two_mul]
  nth_rw 2 [h]
  simp only [cast_earlierCount]
  rw [← sum_add_distrib]
  have hc (i : ι) (hi : i ∈ D) :
      (∑ j ∈ D, if j < i then (1:ℝ) else 0)+(∑ j ∈ D, if i < j then (1:ℝ) else 0) =
        (D.card:ℝ)-1 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ j ∈ D, if j ≠ i then (1:ℝ) else 0 := sum_congr rfl (by
        intro j hj
        rcases lt_trichotomy j i with hj | rfl | hj
        · simp [hj,not_lt_of_gt hj,hj.ne]
        · simp
        · simp [hj,not_lt_of_gt hj,hj.ne'])
      _ = (D.card:ℝ)-1 := by
        rw [← sum_filter]
        have he : D.filter (· ≠ i) = D.erase i := by ext j; simp [and_comm]
        rw [he,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi, Nat.cast_sub]
        · norm_num
        · exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨i,hi⟩)
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]

/-- An upper bound for the common-date slope needs an upper bound on the
coefficient only. In particular the coefficient itself may be negative. -/
theorem earlier_weight_bound (D E : Finset ι) (f : ι → ℝ) (w : ℝ)
    (h : ∀ i ∈ D, f i ≤ w) :
    (∑ i ∈ D, (earlierCount E i:ℝ)*f i) ≤ w*(∑ i ∈ D, (earlierCount E i:ℝ)) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm w]
  exact mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)


/-- The within-slice diagonal costs at most a vanishing mesh error. This
also handles the negative signed common-date coefficient. -/
theorem normalized_self_earlier_bound (D : Finset ι) (f : ι → ℝ) (w mesh : ℝ)
    (hk : 0 < mesh) (h : ∀ i ∈ D, f i ≤ w) :
    (∑ i ∈ D, (earlierCount D i:ℝ)*f i)/mesh^2 ≤
      w*((D.card:ℝ)/mesh)^2/2 + |w| *((D.card:ℝ)/mesh)/(2*mesh) := by
  have hDiv := div_le_div_of_nonneg_right (earlier_weight_bound D D f w h) (sq_nonneg mesh)
  have hCard : (∑ i ∈ D, (earlierCount D i:ℝ)) =
      ((D.card:ℝ)^2-D.card)/2 := by nlinarith only [self_earlier_count D]
  rw [hCard] at hDiv
  refine hDiv.trans ?_
  have hScale : 0 ≤ (D.card:ℝ)/mesh/(2*mesh) :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) hk.le) (by positivity)
  calc
    _ = w*((D.card:ℝ)/mesh)^2/2 + (-w)*((D.card:ℝ)/mesh/(2*mesh)) := by
      field_simp [hk.ne']
      ring
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_right (neg_le_abs w) hScale
      linarith only [h', show |w| *((D.card:ℝ)/mesh/(2*mesh)) =
        |w| *((D.card:ℝ)/mesh)/(2*mesh) by ring]


/-- The two common/pair-only prefix penalties together spend exactly one
cross term. The bound uses the shared upper slope for either orientation. -/
theorem normalized_cross_earlier_bound (E P : Finset ι) (f : ι → ℝ) (w mesh : ℝ)
    (hEP : Disjoint E P) (hk : 0 < mesh)
    (hE : ∀ i ∈ E, f i ≤ w) (hP : ∀ i ∈ P, f i ≤ w) :
    ((∑ i ∈ E, (earlierCount P i:ℝ)*f i)+(∑ i ∈ P, (earlierCount E i:ℝ)*f i))/mesh^2 ≤
      w*((E.card:ℝ)/mesh)*((P.card:ℝ)/mesh) := by
  have h := add_le_add (earlier_weight_bound E P f w hE) (earlier_weight_bound P E f w hP)
  rw [← mul_add,cross_earlier_count E P hEP] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg mesh)).trans_eq ?_
  field_simp [hk.ne']

/-- At a pair-only date only the past dates of the same pair are lost.
The diagonal correction can be dropped when the common slope bound is
nonnegative. -/
theorem normalized_pair_earlier_bound (P : Finset ι) (f : ι → ℝ) (w mesh : ℝ)
    (hw : 0 ≤ w) (hk : 0 < mesh) (hP : ∀ i ∈ P, f i ≤ w) :
    (∑ i ∈ P, (earlierCount P i:ℝ)*f i)/mesh^2 ≤ w*((P.card:ℝ)/mesh)^2/2 := by
  have h := earlier_weight_bound P P f w hP
  have hCount : (∑ i ∈ P, (earlierCount P i:ℝ)) ≤ (P.card:ℝ)^2/2 := by
    nlinarith only [self_earlier_count P,(Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  have hh := h.trans (mul_le_mul_of_nonneg_left hCount hw)
  refine (div_le_div_of_nonneg_right hh (sq_nonneg mesh)).trans_eq ?_
  field_simp [hk.ne']

/-- Sum the own-pair second moments about their common mean. -/
theorem pair_second_moment (a b c : ℝ) :
    a^2+b^2+c^2 =
      (a+b+c)^2/3+(a-(a+b+c)/3)^2+(b-(a+b+c)/3)^2+(c-(a+b+c)/3)^2 := by ring

end SubadditiveProphet.Refined.ThreeRecords
