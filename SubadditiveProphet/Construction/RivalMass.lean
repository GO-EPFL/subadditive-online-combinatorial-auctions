import SubadditiveProphet.Construction.MaskedCounts

namespace SubadditiveProphet.Construction
open Finset CommonPartition
open scoped BigOperators
noncomputable section

variable {k q : ℕ}

private theorem maskedMiss_three_mem (r s t : Path k q) (U V Z : Finset (Fin k)) (col : Column k q)
    (i : Fin k) (x : Good k q) :
    x ∈ maskedMissOnSlice (univ : Finset (Fin 3)) ![r,s,t] ![U,V,Z] col i ↔
      x col = i ∧ (∀ h ∈ U, x (r h) ≠ h) ∧ (∀ h ∈ V, x (s h) ≠ h) ∧ ∀ h ∈ Z, x (t h) ≠ h := by
  simp only [maskedMissOnSlice,mem_filter,mem_slice]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨h 0 (mem_univ _),h 1 (mem_univ _),h 2 (mem_univ _)⟩
  · rintro ⟨h₀,h₁,h₂⟩ j _
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂

private def prefixOneMiss (own r : Path k q) (i : Fin k) : Finset (Good k q) :=
  maskedMissOnSlice (univ : Finset (Fin 3)) ![own,r,r] ![Iio i,univ,∅] (own i) i

private def prefixTwoMiss (own r s : Path k q) (i : Fin k) : Finset (Good k q) :=
  maskedMissOnSlice (univ : Finset (Fin 3)) ![own,r,s] ![Iio i,univ,univ] (own i) i

private def synchronousMiss (own r s : Path k q) (i : Fin k) : Finset (Good k q) :=
  maskedMissOnSlice (univ : Finset (Fin 3)) ![own,r,s] ![Iio i,univ.erase i,univ.erase i] (own i) i

private theorem prefixOneMiss_mem (own r : Path k q) (i : Fin k) (x : Good k q) :
    x ∈ prefixOneMiss own r i ↔
      x (own i) = i ∧ predecessors own i x ∧ misses r x := by
  simp [prefixOneMiss,maskedMiss_three_mem,predecessors,misses]

private theorem prefixTwoMiss_mem (own r s : Path k q) (i : Fin k) (x : Good k q) :
    x ∈ prefixTwoMiss own r s i ↔
      x (own i) = i ∧ predecessors own i x ∧ misses r x ∧ misses s x := by
  simp [prefixTwoMiss,maskedMiss_three_mem,predecessors,misses]

private theorem synchronousMiss_mem (own r s : Path k q) (i : Fin k) (x : Good k q) :
    x ∈ synchronousMiss own r s i ↔
      x (own i) = i ∧ predecessors own i x ∧ (RivalPiece.synchronous r s).accepts i x := by
  simp only [synchronousMiss,maskedMiss_three_mem,predecessors,mem_Iio,mem_erase,mem_univ,and_true,
    RivalPiece.accepts]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  exact ⟨fun ⟨hr,hs⟩ h hh => ⟨hr h hh,hs h hh⟩,fun h =>
    ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩⟩

private theorem prefixOneMiss_mass (own r : Path k q) (i : Fin k) (hr : r i ≠ own i) :
    |sliceMass i (own i) (prefixOneMiss own r i) -
      (Schedule.w k)^(prefixOneRivalCount own r i)| ≤ 12/(k:ℚ) := by
  have h := maskedMissOnSlice_approx (univ : Finset (Fin 3)) ![own,r,r] ![Iio i,univ,∅]
    (own i) i (by
      intro j _
      fin_cases j <;> simp [hr])
  norm_num [prefixOneMiss,prefixOneRivalCount] at h ⊢
  exact h

private theorem prefixTwoMiss_mass (own r s : Path k q) (i : Fin k) (hr : r i ≠ own i)
    (hs : s i ≠ own i) :
    |sliceMass i (own i) (prefixTwoMiss own r s i) -
      (Schedule.w k)^(prefixTwoRivalCount own r s i)| ≤ 12/(k:ℚ) := by
  have h := maskedMissOnSlice_approx (univ : Finset (Fin 3)) ![own,r,s] ![Iio i,univ,univ]
    (own i) i (by
      intro j _
      fin_cases j <;> simp [hr,hs])
  norm_num [prefixTwoMiss,prefixTwoRivalCount] at h ⊢
  exact h

/-- A one-rival bulk piece pays the survival probability with the exact
same-date prefix overlaps removed from the number of tests. -/
theorem oneRival_mass_approx (R : SalesRecord k q) (r : Path k q) (i : Fin k)
    (hr : r i ≠ R.witness i) (B : Finset (Good k q))
    (hB : RealizesInventoryPiece R i (.one r) B) :
    |sliceMass i (R.witness i) B -
      (Schedule.w k)^(k+i.val-pairCoincidenceCount R.witness r (Iio i))| ≤ 12/(k:ℚ) := by
  have h : B = prefixOneMiss R.witness r i := by
    ext x
    exact (hB x).trans (prefixOneMiss_mem R.witness r i x).symm
  rw [h,← prefixOneRivalCount_eq]
  exact prefixOneMiss_mass R.witness r i hr

private theorem sliceMass_union_eq (col : Column k q) (i : Fin k) (A B : Finset (Good k q)) :
    sliceMass i col (A ∪ B) = sliceMass i col A + sliceMass i col B - sliceMass i col (A ∩ B) := by
  have h : ((A ∪ B).card : ℚ) + ((A ∩ B).card : ℚ) = (A.card : ℚ) + (B.card : ℚ) := by
    exact_mod_cast card_union_add_card_inter A B
  unfold sliceMass
  rw [← add_div,← sub_div]
  congr 1
  linarith

/-- The two-rival formula retains each one-rival prefix exponent and
subtracts the exact joint-miss exponent, including the unanimous correction. -/
theorem twoRival_mass_approx (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (hr : r i ≠ R.witness i) (hs : s i ≠ R.witness i) (B : Finset (Good k q))
    (hB : RealizesInventoryPiece R i (.two r s) B) :
    |sliceMass i (R.witness i) B -
      ((Schedule.w k)^(prefixOneRivalCount R.witness r i) +
        (Schedule.w k)^(prefixOneRivalCount R.witness s i) -
        (Schedule.w k)^(prefixTwoRivalCount R.witness r s i))| ≤ 36/(k:ℚ) := by
  have he : B = prefixOneMiss R.witness r i ∪ prefixOneMiss R.witness s i := by
    ext x
    rw [hB x,mem_union,prefixOneMiss_mem,prefixOneMiss_mem]
    simp only [RivalPiece.accepts]
    tauto
  have he' : prefixOneMiss R.witness r i ∩ prefixOneMiss R.witness s i = prefixTwoMiss R.witness r s i := by
    ext x
    simp only [mem_inter,prefixOneMiss_mem,prefixTwoMiss_mem]
    tauto
  rw [he,sliceMass_union_eq,he']
  have h₁ := abs_le.mp (prefixOneMiss_mass R.witness r i hr)
  have h₂ := abs_le.mp (prefixOneMiss_mass R.witness s i hs)
  have h₃ := abs_le.mp (prefixTwoMiss_mass R.witness r s i hr hs)
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.2],by linarith only [h₁.2,h₂.2,h₃.1]⟩

/-- At a stage where the three columns coincide, the synchronous piece
drops the single shared current test from the joint-miss exponent. -/
theorem synchronous_mass_approx (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.synchronous r s) B) :
    |sliceMass i (R.witness i) B -
      (Schedule.w k)^(synchronousRivalsCount R.witness r s i)| ≤ 12/(k:ℚ) := by
  have he : B = synchronousMiss R.witness r s i := by
    ext x
    exact (hB x).trans (synchronousMiss_mem R.witness r s i x).symm
  rw [he]
  have h := maskedMissOnSlice_approx (univ : Finset (Fin 3)) ![R.witness,r,s]
    ![Iio i,univ.erase i,univ.erase i] (R.witness i) i (by
      intro j _
      fin_cases j <;> simp)
  norm_num [synchronousMiss,synchronousRivalsCount] at h ⊢
  exact h

end
end SubadditiveProphet.Construction
