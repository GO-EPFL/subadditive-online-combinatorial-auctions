import SubadditiveProphet.Construction.MaskedOverlap

namespace SubadditiveProphet.Construction
open Finset CommonPartition
open scoped BigOperators
noncomputable section

variable {k q : ℕ}

/-- Dates on which two same-symbol tests are the same coordinate test. -/
def pairCoincidenceCount (r s : Path k q) (dates : Finset (Fin k)) : ℕ :=
  (dates.filter fun h => r h = s h).card

/-- Dates on which three same-symbol tests are the same coordinate test. -/
def tripleCoincidenceCount (r s t : Path k q) (dates : Finset (Fin k)) : ℕ :=
  (dates.filter fun h => r h = s h ∧ r h = t h).card

private theorem univ_three : (univ : Finset (Fin 3)) = {0,1,2} := by decide

set_option maxHeartbeats 4000000 in
private theorem date_three_masked_counts (r s t : Path k q) (U V Z : Finset (Fin k)) (h : Fin k) :
    (((univ : Finset (Fin 3)).filter (fun j => h ∈ (![U,V,Z] : Fin 3 → Finset (Fin k)) j)).image
        (fun j => (![r,s,t] : Fin 3 → Path k q) j h)).card +
      (if h ∈ U ∩ V ∧ r h = s h then 1 else 0) +
      (if h ∈ U ∩ Z ∧ r h = t h then 1 else 0) +
      (if h ∈ V ∩ Z ∧ s h = t h then 1 else 0) =
      (if h ∈ U then 1 else 0)+(if h ∈ V then 1 else 0)+(if h ∈ Z then 1 else 0) +
        (if h ∈ U ∩ V ∩ Z ∧ r h = s h ∧ r h = t h then 1 else 0) := by
  classical
  by_cases hU : h ∈ U <;> by_cases hV : h ∈ V <;> by_cases hZ : h ∈ Z <;>
    by_cases hrs : r h = s h <;> by_cases hrt : r h = t h <;> by_cases hst : s h = t h <;>
    simp_all [univ_three,filter_insert,filter_singleton,image_insert,eq_comm]

private theorem sum_date_indicator (S : Finset (Fin k)) (P : Fin k → Prop)
    [DecidablePred P] :
    (∑ h : Fin k, if h ∈ S ∧ P h then (1:ℕ) else 0) = (S.filter P).card := by
  rw [← sum_filter,sum_const]
  have h : (univ : Finset (Fin k)).filter (fun h => h∈S ∧ P h) = S.filter P := by
    ext h
    simp
  rw [h]
  simp

/-- Test-count inclusion–exclusion for three paths with arbitrary date masks.
Only coincidences at the same date merge tests. -/
theorem maskedTestCount_three (r s t : Path k q) (U V Z : Finset (Fin k)) :
    maskedTestCount (univ : Finset (Fin 3)) ![r,s,t] ![U,V,Z] +
      pairCoincidenceCount r s (U ∩ V) +
      pairCoincidenceCount r t (U ∩ Z) +
      pairCoincidenceCount s t (V ∩ Z) =
    U.card+V.card+Z.card+tripleCoincidenceCount r s t (U ∩ V ∩ Z) := by
  classical
  have h := sum_congr (rfl : (univ : Finset (Fin k)) = univ)
    (fun h _ => date_three_masked_counts r s t U V Z h)
  simp only [sum_add_distrib,sum_date_indicator] at h
  have hsimple (S : Finset (Fin k)) : (∑ h : Fin k, if h∈S then (1:ℕ) else 0) = S.card := by
    rw [sum_ite_mem,univ_inter]
    simp
  simp only [hsimple] at h
  exact h

def prefixOneRivalCount (own r : Path k q) (i : Fin k) : ℕ :=
  maskedTestCount (univ : Finset (Fin 3)) ![own,r,r] ![Iio i,univ,∅]

def prefixTwoRivalCount (own r s : Path k q) (i : Fin k) : ℕ :=
  maskedTestCount (univ : Finset (Fin 3)) ![own,r,s] ![Iio i,univ,univ]

def synchronousRivalsCount (own r s : Path k q) (i : Fin k) : ℕ :=
  maskedTestCount (univ : Finset (Fin 3)) ![own,r,s] ![Iio i,univ.erase i,univ.erase i]

theorem prefixOneRivalCount_eq (own r : Path k q) (i : Fin k) :
    prefixOneRivalCount own r i = k+i.val-pairCoincidenceCount own r (Iio i) := by
  have h := maskedTestCount_three own r r (Iio i) univ ∅
  change prefixOneRivalCount own r i + _ + _ + _ = _ at h
  simp [Fin.card_Iio,pairCoincidenceCount,tripleCoincidenceCount] at h ⊢
  omega

/-- Prefix overlap corrections for the intersection of two rival misses.
The three pair overlaps enter with a positive sign on the left, and the
prior unanimous overlap is the inclusion–exclusion correction on the right. -/
theorem prefixTwoRivalCount_eq (own r s : Path k q) (i : Fin k) :
    prefixTwoRivalCount own r s i + pairCoincidenceCount own r (Iio i) +
      pairCoincidenceCount own s (Iio i) + pairCoincidenceCount r s univ =
    (i.val+2*k)+tripleCoincidenceCount own r s (Iio i) := by
  have h := maskedTestCount_three own r s (Iio i) univ univ
  change prefixTwoRivalCount own r s i + _ + _ + _ = _ at h
  simp [Fin.card_Iio] at h
  linarith

theorem synchronousRivalsCount_eq (own r s : Path k q) (i : Fin k) (hi : r i = s i) :
    synchronousRivalsCount own r s i + 1 = prefixTwoRivalCount own r s i := by
  have hI : Iio i ∩ (univ.erase i) = Iio i := by
    apply inter_eq_left.mpr
    intro j hj
    exact mem_erase.mpr ⟨(mem_Iio.mp hj).ne,mem_univ _⟩
  have hc : pairCoincidenceCount r s (univ.erase i) + 1 = pairCoincidenceCount r s univ := by
    unfold pairCoincidenceCount
    have he : ((univ.erase i).filter fun j => r j = s j) =
        (univ.filter fun j => r j = s j).erase i := by
      ext j
      simp [and_comm]
    have hmem : i ∈ (univ : Finset (Fin k)).filter (fun j => r j = s j) :=
      mem_filter.mpr ⟨mem_univ _,hi⟩
    rw [he,card_erase_of_mem hmem]
    have hpos := card_pos.mpr ⟨i,hmem⟩
    omega
  have ha := maskedTestCount_three own r s (Iio i) (univ.erase i) (univ.erase i)
  change synchronousRivalsCount own r s i + _ + _ + _ = _ at ha
  simp [hI,Fin.card_Iio,card_erase_of_mem (mem_univ i)] at ha
  have hb := prefixTwoRivalCount_eq own r s i
  have hk := Nat.zero_lt_of_lt i.isLt
  omega


theorem priorTriple_le_leftPair (own r s : Path k q) (i : Fin k) :
    tripleCoincidenceCount own r s (Iio i) ≤ pairCoincidenceCount own r (Iio i) := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩

theorem priorTriple_le_rightPair (own r s : Path k q) (i : Fin k) :
    tripleCoincidenceCount own r s (Iio i) ≤ pairCoincidenceCount own s (Iio i) := by
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.2⟩

/-- The rival–rival coincidence dates and an own–rival prefix overlap
intersect precisely in the prior unanimous dates. -/
theorem totalRival_and_prefixPair_le (own r s : Path k q) (i : Fin k) :
    pairCoincidenceCount r s univ + pairCoincidenceCount own s (Iio i) ≤
      k + tripleCoincidenceCount own r s (Iio i) := by
  let E : Finset (Fin k) := univ.filter fun j => r j=s j
  let F := (Iio i).filter fun j => own j=s j
  have hI : E ∩ F = (Iio i).filter (fun j => own j=r j ∧ own j=s j) := by
    ext j
    simp only [E,F,mem_inter,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨h,hl,he⟩ => ⟨hl,he.trans h.symm,he⟩,
      fun ⟨hl,h,he⟩ => ⟨h.symm.trans he,hl,he⟩⟩
  have h := card_union_add_card_inter E F
  rw [hI] at h
  have hc : (E∪F).card ≤ k := by simpa using card_le_univ (E∪F)
  change E.card+F.card ≤ k+_
  unfold tripleCoincidenceCount
  omega

theorem totalRival_and_other_prefixPair_le (own r s : Path k q) (i : Fin k) :
    pairCoincidenceCount r s univ + pairCoincidenceCount own r (Iio i) ≤
      k + tripleCoincidenceCount own r s (Iio i) := by
  have h := totalRival_and_prefixPair_le own s r i
  have h₁ : pairCoincidenceCount s r univ = pairCoincidenceCount r s univ := by
    unfold pairCoincidenceCount
    congr 1
    ext j
    simp [eq_comm]
  have h₂ : tripleCoincidenceCount own s r (Iio i) = tripleCoincidenceCount own r s (Iio i) := by
    unfold tripleCoincidenceCount
    congr 1
    ext j
    simp [and_comm]
  rwa [h₁,h₂] at h

end
end SubadditiveProphet.Construction
