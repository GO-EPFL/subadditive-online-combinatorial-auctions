import SubadditiveProphet.Budgets.FourPremium
import SubadditiveProphet.Budgets.ManyRecords

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Interval
noncomputable section

def positiveSign (j : Fin 11) : Bool := decide (((fourSubsets j).card % 2) = 0)

private theorem signed_eq (j : Fin 11) :
    (if positiveSign j then (1:ℝ) else -1) = (-1:ℝ)^(fourSubsets j).card := by
  have h : ∀ s : Fin 11, 2 ≤ (fourSubsets s).card ∧ (fourSubsets s).card ≤ 4 := by decide
  obtain ⟨hl,hh⟩ := h j
  unfold positiveSign
  interval_cases (fourSubsets j).card <;> norm_num

def weightedExpVertex (B : Fin 11 → Box) (t : Fin 11 → ℝ) (j : Fin 11) (z : Fin 15) : ℝ :=
  let n : ℝ := (fourSubsets j).card
  let v : ℝ := fourFeature j z
  let lo : ℝ := (B j).lo
  let hi : ℝ := (B j).hi
  if positiveSign j then Real.exp (t j-n)*(1+v-t j)
  else if lo = hi then -(Real.exp (lo-n))
  else -(Real.exp (lo-n)+(Real.exp (hi-n)-Real.exp (lo-n))/(hi-lo)*(v-lo))

theorem Profile.weightedExpVertex_lower (P : Profile) (B : Fin 11 → Box) (t : Fin 11 → ℝ)
    (hB : ∀ j, (B j).Contains (P.duplicateRate j)) (j : Fin 11) :
    P.mean (weightedExpVertex B t j) ≤ (-1:ℝ)^(fourSubsets j).card * P.missProbability j := by
  have hlo := (hB j).1
  have hhi := (hB j).2
  rw [← signed_eq j]
  unfold Profile.missProbability weightedExpVertex
  by_cases hs : positiveSign j = true
  · simp only [hs,if_true,one_mul]
    exact P.tangent_mean (fun z => fourFeature j z) _ _
  · have hs' : positiveSign j = false := by cases h : positiveSign j <;> simp_all
    simp [hs']
    by_cases he : ((B j).lo:ℝ) = ((B j).hi:ℝ)
    · have heq : P.duplicateRate j = ((B j).lo:ℝ) := le_antisymm (hhi.trans_eq he.symm) hlo
      simp [he,heq,P.mean_const]
    · have hlt := lt_of_le_of_ne (hlo.trans hhi) he
      have hn : (B j).lo ≠ (B j).hi := fun h => he (congrArg (fun q : ℚ => (q:ℝ)) h)
      simp only [if_neg hn]
      have h := P.chord_mean (fun z => fourFeature j z) ((fourSubsets j).card:ℝ) hlo hhi hlt
      have hm := P.mean_mul (fun z => Real.exp ((B j).lo-((fourSubsets j).card:ℝ))+
          (Real.exp ((B j).hi-((fourSubsets j).card:ℝ))-Real.exp ((B j).lo-((fourSubsets j).card:ℝ))) /
          (((B j).hi:ℝ)-(B j).lo)*((fourFeature j z:ℝ)-(B j).lo)) (-1)
      simp only [neg_one_mul,neg_add_rev] at hm
      rw [hm]
      exact neg_le_neg h

def baseVertex (B : Fin 11 → Box) (t : Fin 11 → ℝ) (a : ℝ) (z : Fin 15) : ℝ :=
  4 * (U-c+Z+H-(rebatePrefix a+rebateDensity a*((fourUnanimous z:ℝ)-a))-jMax*fourUnanimous z) +
    (1-4*r-G) + ∑ j, weightedExpVertex B t j z

def Profile.baseFour (P : Profile) : ℝ :=
  4*(U-c+Z+H-rebatePrefix P.unanimous-jMax*P.unanimous)+P.allHit-G

theorem Profile.baseVertex_lower (P : Profile) (B : Fin 11 → Box) (t : Fin 11 → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (hB : ∀ j, (B j).Contains (P.duplicateRate j)) :
    P.mean (baseVertex B t a) ≤ P.baseFour := by
  have hu : 0 ≤ P.unanimous := by
    unfold Profile.unanimous
    rw [← P.mean_const 0]
    exact P.mean_mono (fun _ => Nat.cast_nonneg _)
  have hprefix := P.prefix_tangent_mean (fun z => (fourUnanimous z:ℝ)) ha hu
  have hsum := sum_le_sum (s := (univ : Finset (Fin 11)))
    (fun j _ => P.weightedExpVertex_lower B t hB j)
  unfold baseVertex Profile.baseFour Profile.allHit
  rw [P.mean_add,P.mean_add,P.mean_const,P.mean_sum,P.mean_mul,P.mean_sub,P.mean_sub,P.mean_const,P.mean_mul]
  unfold Profile.unanimous
  linarith only [hprefix,hsum]

def nearHitVertex (B : Fin 11 → Box) (t : Fin 11 → ℝ) (z : Fin 15) : ℝ :=
  G-4*(27/10000+beta)-1+∑ j, (((fourSubsets j).card:ℝ)-1)*weightedExpVertex B t j z

theorem Profile.nearHitVertex_lower (P : Profile) (B : Fin 11 → Box) (t : Fin 11 → ℝ)
    (hB : ∀ j, (B j).Contains (P.duplicateRate j)) :
    P.mean (nearHitVertex B t) ≤ G-4*(27/10000+beta)-P.nearHit := by
  have hnonneg : ∀ j : Fin 11, 1 ≤ (fourSubsets j).card := by decide
  have hsum := sum_le_sum (s := (univ : Finset (Fin 11))) (fun j _ =>
    mul_le_mul_of_nonneg_left (P.weightedExpVertex_lower B t hB j)
      (sub_nonneg.mpr (show (1:ℝ) ≤ ((fourSubsets j).card:ℝ) by exact_mod_cast hnonneg j)))
  unfold nearHitVertex Profile.nearHit
  rw [P.mean_add,P.mean_const,P.mean_sum]
  simp only [P.mean_mul]
  have he :
      (∑ j, (((fourSubsets j).card:ℝ)-1)*((-1:ℝ)^(fourSubsets j).card*P.missProbability j)) =
        -∑ j, (-1:ℝ)^(fourSubsets j).card*(1-((fourSubsets j).card:ℝ))*P.missProbability j := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he] at hsum
  linarith only [hsum]

end
end SubadditiveProphet.Budgets.FourRecords
