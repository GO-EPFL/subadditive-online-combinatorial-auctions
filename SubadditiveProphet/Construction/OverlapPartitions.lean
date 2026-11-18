import SubadditiveProphet.Construction.OverlapProfile

namespace SubadditiveProphet.Construction
open Finset CommonPartition
open scoped BigOperators
noncomputable section

/-- The fifteen restricted-growth strings in lexicographic order. This is
the order of the partition vertices used by the four-record certificates. -/
def fourPartition : Fin 15 → Fin 4 → Fin 4 :=
  ![![0,0,0,0], ![0,0,0,1], ![0,0,1,0], ![0,0,1,1], ![0,0,1,2],
    ![0,1,0,0], ![0,1,0,1], ![0,1,0,2], ![0,1,1,0], ![0,1,1,1],
    ![0,1,1,2], ![0,1,2,0], ![0,1,2,1], ![0,1,2,2], ![0,1,2,3]]

/-- Pairs in the same order as the first six overlap coordinates. -/
def fourPairs : Fin 6 → Finset (Fin 4) :=
  ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]

def fourPairEndpoints : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

theorem fourPairs_eq_endpoints (j : Fin 6) :
    fourPairs j = {(fourPairEndpoints j).1,(fourPairEndpoints j).2} := by
  revert j
  decide

/-- Overlap coordinates ordered by subset cardinality and then lexicographically. -/
def fourSubsets : Fin 11 → Finset (Fin 4) :=
  ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}, {0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}, {0,1,2,3}]

theorem fourSubsets_pair (j : Fin 6) : fourSubsets (Fin.castLE (by decide) j) = fourPairs j := by
  revert j
  decide

def fourFeature (s : Fin 11) (p : Fin 15) : ℕ :=
  (fourSubsets s).card - ((fourSubsets s).image (fourPartition p)).card

def fourUnanimous (p : Fin 15) : ℕ :=
  if ((univ : Finset (Fin 4)).image (fourPartition p)).card = 1 then 1 else 0

def fourEligible (p : Fin 15) (i : Fin 4) : Finset (Fin 6) :=
  univ.filter fun j => i ∉ fourPairs j ∧ ∀ b ∈ fourPairs j, fourPartition p b ≠ fourPartition p i

/-- Classify an equality pattern by scanning the four labels in order. -/
def fourPartitionIndex {α : Type} [DecidableEq α] (f : Fin 4 → α) : Fin 15 :=
  if f 0 = f 1 then
    if f 0 = f 2 then
      if f 0 = f 3 then 0 else 1
    else
      if f 0 = f 3 then 2 else if f 2 = f 3 then 3 else 4
  else
    if f 0 = f 2 then
      if f 0 = f 3 then 5 else if f 1 = f 3 then 6 else 7
    else if f 1 = f 2 then
      if f 0 = f 3 then 8 else if f 1 = f 3 then 9 else 10
    else
      if f 0 = f 3 then 11 else if f 1 = f 3 then 12 else if f 2 = f 3 then 13 else 14

set_option maxHeartbeats 12000000 in
theorem fourPartitionIndex_spec {α : Type} [DecidableEq α] (f : Fin 4 → α) (a b : Fin 4) :
    fourPartition (fourPartitionIndex f) a = fourPartition (fourPartitionIndex f) b ↔ f a = f b := by
  unfold fourPartitionIndex
  split_ifs <;> fin_cases a <;> fin_cases b <;> simp_all [fourPartition] <;> grind

theorem card_image_eq_of_test_eq {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (f : α → β) (g : α → γ)
    (hEq : ∀ a b, f a = f b ↔ g a = g b) : (S.image f).card = (S.image g).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S _ ih =>
    simp only [image_insert]
    have he : f a ∈ S.image f ↔ g a ∈ S.image g := by
      simp only [mem_image,hEq]
    by_cases h : f a ∈ S.image f
    · rw [insert_eq_of_mem h,insert_eq_of_mem (he.mp h),ih]
    · rw [card_insert_of_notMem h,card_insert_of_notMem (mt he.mpr h),ih]

variable {k q : ℕ}

def fourPartitionAt (W : Fin 4 → Path k q) (date : Fin k) : Fin 15 :=
  fourPartitionIndex (fun j => W j date)

theorem fourPartitionAt_card_image (W : Fin 4 → Path k q) (date : Fin k) (S : Finset (Fin 4)) :
    (S.image (fourPartition (fourPartitionAt W date))).card =
      (S.image (fun j => W j date)).card :=
  card_image_eq_of_test_eq S _ _ (fourPartitionIndex_spec (fun j => W j date))

theorem fourEligible_at (W : Fin 4 → Path k q) (date : Fin k) (i : Fin 4) (j : Fin 6) :
    j ∈ fourEligible (fourPartitionAt W date) i ↔
      i ∉ fourPairs j ∧ ∀ b ∈ fourPairs j, W b date ≠ W i date := by
  simp [fourEligible,fourPartitionAt,fourPartitionIndex_spec]

theorem fourUnanimous_at (W : Fin 4 → Path k q) (date : Fin k) :
    fourUnanimous (fourPartitionAt W date) =
      if ∀ j, W j date = W 0 date then 1 else 0 := by
  have h : (((univ : Finset (Fin 4)).image (fun j => W j date)).card = 1) ↔
      ∀ j, W j date = W 0 date := by
    constructor
    · intro h j
      obtain ⟨col,hcol⟩ := card_eq_one.mp h
      have hw (j : Fin 4) : W j date = col := by
        have hw' : W j date ∈ (univ : Finset (Fin 4)).image (fun j => W j date) :=
          mem_image.mpr ⟨j,mem_univ _,rfl⟩
        exact mem_singleton.mp (hcol ▸ hw')
      exact (hw j).trans (hw 0).symm
    · intro h
      apply card_eq_one.mpr
      refine ⟨W 0 date,?_⟩
      ext col
      simp only [mem_image,mem_univ,true_and,mem_singleton]
      exact ⟨fun ⟨j,hj⟩ => hj.symm.trans (h j),fun e => ⟨0,e.symm⟩⟩
  unfold fourUnanimous
  rw [fourPartitionAt_card_image]
  exact if_congr h rfl rfl

/-- Empirical probability of a partition vertex in the four-record family. -/
def fourPartitionFrequency (W : Fin 4 → Path k q) (p : Fin 15) : ℝ :=
  ((univ.filter fun h : Fin k => fourPartitionAt W h = p).card : ℝ)/k

theorem fourPartitionFrequency_nonneg (W : Fin 4 → Path k q) (p : Fin 15) :
    0 ≤ fourPartitionFrequency W p := by
  unfold fourPartitionFrequency
  positivity

theorem fourPartitionFrequency_mean (W : Fin 4 → Path k q) (f : Fin 15 → ℝ) :
    (∑ p, fourPartitionFrequency W p * f p) = (∑ h, f (fourPartitionAt W h))/(k:ℝ) := by
  classical
  have h (p : Fin 15) : ((univ.filter fun h : Fin k => fourPartitionAt W h = p).card : ℝ)*f p =
      ∑ h : Fin k, if fourPartitionAt W h = p then f p else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [fourPartitionFrequency, div_mul_eq_mul_div, ← sum_div]
  simp_rw [h]
  rw [sum_comm]
  simp

theorem fourPartitionFrequency_sum (hk : 0 < k) (W : Fin 4 → Path k q) :
    ∑ p, fourPartitionFrequency W p = 1 := by
  have h := fourPartitionFrequency_mean W (fun _ => 1)
  simp [nsmul_eq_mul, show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne'] at h
  exact h

theorem fourFeature_mean (hk : 0 < k) (W : Fin 4 → Path k q) (s : Fin 11) :
    (∑ p, fourPartitionFrequency W p * (fourFeature s p : ℝ)) =
      overlapFrequency (fourSubsets s) W := by
  rw [fourPartitionFrequency_mean]
  have h (date : Fin k) : (fourFeature s (fourPartitionAt W date) : ℝ) =
      ((fourSubsets s).card : ℝ) - (((fourSubsets s).image (fun j => W j date)).card : ℝ) := by
    unfold fourFeature
    rw [fourPartitionAt_card_image,Nat.cast_sub card_image_le]
  simp_rw [h]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,overlapFrequency,overlapTestCount,Nat.cast_sum]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem fourUnanimous_mean (W : Fin 4 → Path k q) :
    (∑ p, fourPartitionFrequency W p * (fourUnanimous p : ℝ)) =
      ((univ.filter fun h : Fin k => ∀ j, W j h = W 0 h).card : ℝ)/k := by
  rw [fourPartitionFrequency_mean]
  simp_rw [fourUnanimous_at]
  push_cast
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]


theorem fourEligible_mean (W : Fin 4 → Path k q) (i : Fin 4) (j : Fin 6) :
    (∑ p, fourPartitionFrequency W p * (if j ∈ fourEligible p i then (1:ℝ) else 0)) =
      ((univ.filter fun h : Fin k =>
        i ∉ fourPairs j ∧ ∀ b ∈ fourPairs j, W b h ≠ W i h).card : ℝ)/k := by
  rw [fourPartitionFrequency_mean]
  simp_rw [fourEligible_at]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem fourFeature_le (s : Fin 11) (p : Fin 15) : fourFeature s p ≤ (fourSubsets s).card-1 := by
  revert s p
  decide

theorem fourFeature_mean_bounds (hk : 0 < k) (W : Fin 4 → Path k q) (s : Fin 11) :
    0 ≤ overlapFrequency (fourSubsets s) W ∧
      overlapFrequency (fourSubsets s) W ≤ (((fourSubsets s).card-1:ℕ):ℝ) := by
  rw [← fourFeature_mean hk W s]
  refine ⟨sum_nonneg (fun p _ => mul_nonneg (fourPartitionFrequency_nonneg W p) (Nat.cast_nonneg _)),?_⟩
  calc
    _ ≤ ∑ p, fourPartitionFrequency W p * (((fourSubsets s).card-1:ℕ):ℝ) := by
      apply sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fourFeature_le s p))
        (fourPartitionFrequency_nonneg W p)
    _ = _ := by rw [← sum_mul,fourPartitionFrequency_sum hk,one_mul]


-- The certificate indices for FEATURE, UNAN and ELIG are checked here with
-- exact finite arithmetic by the kernel.
private def expectedFeature : Fin 11 → Fin 15 → ℕ :=
  ![![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
    ![2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
    ![2, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0],
    ![2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 1, 0, 1, 0],
    ![2, 1, 1, 1, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0],
    ![3, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 0]]

private def expectedUnanimous : Fin 15 → ℕ :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def expectedEligible : Fin 15 → Fin 4 → Finset (Fin 6) :=
  ![![∅, ∅, ∅, ∅],
    ![∅, ∅, ∅, {0, 1, 3}],
    ![∅, ∅, {0, 2, 4}, ∅],
    ![{5}, {5}, {0}, {0}],
    ![{5}, {5}, {0, 2, 4}, {0, 1, 3}],
    ![∅, {1, 2, 5}, ∅, ∅],
    ![{4}, {1}, {4}, {1}],
    ![{4}, {1, 2, 5}, {4}, {0, 1, 3}],
    ![{3}, {2}, {2}, {3}],
    ![{3, 4, 5}, ∅, ∅, ∅],
    ![{3, 4, 5}, {2}, {2}, {0, 1, 3}],
    ![{3}, {1, 2, 5}, {0, 2, 4}, {3}],
    ![{3, 4, 5}, {1}, {0, 2, 4}, {1}],
    ![{3, 4, 5}, {1, 2, 5}, {0}, {0}],
    ![{3, 4, 5}, {1, 2, 5}, {0, 2, 4}, {0, 1, 3}]]

example : ∀ s p, fourFeature s p = expectedFeature s p := by decide
example : ∀ p, fourUnanimous p = expectedUnanimous p := by decide
example : ∀ p i, fourEligible p i = expectedEligible p i := by decide

end
end SubadditiveProphet.Construction
