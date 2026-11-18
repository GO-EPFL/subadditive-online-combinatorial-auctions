import SubadditiveProphet.Budgets.FourDateWeights
import SubadditiveProphet.Budgets.FourRowChecks
import SubadditiveProphet.Construction.OverlapEvents
import SubadditiveProphet.Construction.OverlapRelabel
import SubadditiveProphet.Construction.MaskedCounts

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction
noncomputable section

variable {k q : ℕ}

theorem empirical_duplicateRate (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (j : Fin 11) :
    (empiricalProfile hk W).duplicateRate j = overlapFrequency (fourSubsets j) W :=
  fourFeature_mean hk W j

theorem empirical_miss (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (j : Fin 11) :
    (empiricalProfile hk W).missProbability j = exponentialMiss (fourSubsets j) W := by
  unfold Profile.missProbability exponentialMiss r
  rw [← Real.exp_nat_mul, ← Real.exp_add, empirical_duplicateRate]
  congr 1
  ring

private def pairAndLarger : Finset (Finset (Fin 4)) := univ.image fourSubsets
private def singletons : Finset (Finset (Fin 4)) := univ.image singleton

private theorem sum_four_subsets (f : Finset (Fin 4) → ℝ) :
    ∑ s ∈ (univ : Finset (Fin 4)).powerset, f s =
      f ∅ + (∑ i : Fin 4, f {i}) + ∑ s : Fin 11, f (fourSubsets s) := by
  have hs : (univ : Finset (Fin 4)).powerset = insert ∅ (singletons ∪ pairAndLarger) := by decide
  have hn : (∅ : Finset (Fin 4)) ∉ singletons ∪ pairAndLarger := by decide
  have hd : Disjoint singletons pairAndLarger := by decide
  have he : Function.Injective fourSubsets := by decide
  rw [hs,sum_insert hn,sum_union hd]
  unfold singletons pairAndLarger
  rw [sum_image (Function.Injective.injOn (singleton_injective)),sum_image he.injOn]
  ring

private theorem empty_miss (W : Fin 4 → Construction.Path k q) :
    exponentialMiss ∅ W = 1 := by
  simp [exponentialMiss,overlapFrequency,overlapTestCount]

private theorem single_miss (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (i : Fin 4) :
    exponentialMiss {i} W = r := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [exponentialMiss,overlapFrequency,overlapTestCount,hk']

theorem empirical_allHit (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    (empiricalProfile hk W).allHit = exponentialJointHit univ W := by
  unfold Profile.allHit exponentialJointHit
  rw [sum_four_subsets]
  simp only [card_empty,pow_zero,one_mul,empty_miss,card_singleton,pow_one,single_miss hk,
    neg_one_mul, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul, empirical_miss]
  ring

theorem empirical_nearHit (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    (empiricalProfile hk W).nearHit = exponentialNearJointHit univ W := by
  unfold Profile.nearHit exponentialNearJointHit
  rw [sum_four_subsets]
  simp only [card_empty, Nat.cast_zero,sub_zero,pow_zero,one_mul,empty_miss,card_singleton,
    Nat.cast_one,sub_self,mul_zero,zero_mul,sum_const_zero,add_zero,empirical_miss]

theorem empirical_pair (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (j : Fin 6) :
    (empiricalProfile hk W).pairOverlap j = overlapFrequency (fourPairs j) W := by
  unfold Profile.pairOverlap
  rw [empirical_duplicateRate,fourSubsets_pair]

theorem empirical_pair_frequency (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (j : Fin 6) :
    (empiricalProfile hk W).pairOverlap j =
      ((pairCoincidenceCount (W (fourPairEndpoints j).1) (W (fourPairEndpoints j).2) univ:ℕ):ℝ)/k := by
  let a := (fourPairEndpoints j).1
  let b := (fourPairEndpoints j).2
  have distinct : ∀ j : Fin 6, (fourPairEndpoints j).1 ≠ (fourPairEndpoints j).2 := by decide
  have hd : a ≠ b := distinct j
  have hex : (fourPairs j).card = 2 := by rw [fourPairs_eq_endpoints j,card_pair hd]
  rw [empirical_pair,overlapFrequency,hex,Nat.cast_ofNat]
  have hcount : (overlapTestCount (fourPairs j) W:ℝ) =
      2*k-(pairCoincidenceCount (W a) (W b) univ:ℝ) := by
    unfold overlapTestCount pairCoincidenceCount
    push_cast
    have ht (i : Fin k) : (((fourPairs j).image (fun x => W x i)).card:ℝ) =
        (2:ℝ)-(if W a i=W b i then 1 else 0) := by
      rw [fourPairs_eq_endpoints j]
      simp only [image_insert,image_singleton]
      by_cases he : W a i = W b i
      · simp [a,b] at he
        norm_num [he,a,b]
      · change (({W a i,W b i}:Finset _).card:ℝ) = _
        simp [he,card_pair he]
    simp_rw [ht]
    rw [sum_sub_distrib, ← sum_filter]
    simp [nsmul_eq_mul,mul_comm]
  rw [hcount]
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hK]
  ring

theorem empirical_ordered_relabel (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    ∃ e : Equiv.Perm (Fin 4), Ordered (empiricalProfile hk (W ∘ e)) := by
  obtain ⟨e,hm,hc⟩ := four_overlap_relabel W
  refine ⟨e,?_,?_⟩
  · intro j
    rw [empirical_pair,empirical_pair]
    rw [fourPairs_eq_endpoints j]
    have he : ∀ j : Fin 6, (fourPairEndpoints j).1 ≠ (fourPairEndpoints j).2 := by decide
    exact hm _ _ (he j)
  · intro j hj
    rw [empirical_pair,empirical_pair]
    rw [fourPairs_eq_endpoints j]
    rcases hj with rfl | rfl | rfl
    · exact hc 0 3 (Or.inl rfl) (Or.inr rfl)
    · exact hc 1 2 (Or.inr rfl) (Or.inl rfl)
    · exact hc 1 3 (Or.inr rfl) (Or.inr rfl)

end
end SubadditiveProphet.Budgets.FourRecords
