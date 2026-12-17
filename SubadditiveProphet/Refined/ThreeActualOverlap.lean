import SubadditiveProphet.Refined.ThreeOverlapProfile
import SubadditiveProphet.Refined.ThreeUniformStageMass
import SubadditiveProphet.Refined.ThreeFiniteLossLedger

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (rivals commonDates pairDates)

variable {k q : ℕ}

/-- The continuum overlap parameters, evaluated on the actual finite
records rather than on an independent profile. -/
noncomputable def recordPairLength (W : Fin 3 → Construction.Path k q) (s : Fin 3) : ℝ :=
  dateLength (singletonDates W s)

noncomputable def recordPairPrefix (W : Fin 3 → Construction.Path k q) (s : Fin 3) (i : Fin k) : ℝ :=
  normalizedPrefix (singletonDates W s) i

private theorem prefix_filter_eq_inter (D : Finset (Fin k)) (i : Fin k) :
    D.filter (· < i) = Iio i ∩ D := by
  ext j
  simp [and_comm]

theorem prefix_as_length (D : Finset (Fin k)) (i : Fin k) :
    normalizedPrefix D i = dateLength (Iio i ∩ D) := by
  unfold normalizedPrefix earlierCount dateLength
  rw [prefix_filter_eq_inter]

private theorem pair_count_symm (a b : Construction.Path k q) (D : Finset (Fin k)) :
    pairCoincidenceCount a b D = pairCoincidenceCount b a D := by
  unfold pairCoincidenceCount
  congr 1
  ext i
  simp [eq_comm]

theorem common_length_eq_prefix (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    commonLength (W j) (W (rivals j).1) (W (rivals j).2) (Iio i) =
      normalizedPrefix (commonDates W) i := by
  unfold commonLength normalizedPrefix earlierCount
  rw [← SubadditiveProphet.Budgets.ThreeInventory.prior_common_count_eq_triple W j i]
  unfold SubadditiveProphet.Budgets.ThreeInventory.priorCommon
  rw [prefix_filter_eq_inter,inter_comm]

theorem pair_length_eq_partition (W : Fin 3 → Construction.Path k q) (s : Fin 3) :
    overlapLength (W (rivals s).1) (W (rivals s).2) univ =
      dateLength (commonDates W)+recordPairLength W s := by
  unfold overlapLength recordPairLength dateLength
  rw [coincidence_count_partition,univ_inter,univ_inter,Nat.cast_add,add_div]

theorem pair_prefix_eq_partition (W : Fin 3 → Construction.Path k q) (s : Fin 3) (i : Fin k) :
    overlapLength (W (rivals s).1) (W (rivals s).2) (Iio i) =
      normalizedPrefix (commonDates W) i+recordPairPrefix W s i := by
  rw [recordPairPrefix,prefix_as_length,prefix_as_length,overlapLength,coincidence_count_partition]
  simp [dateLength,add_div]

theorem own_pair_prefix_partition (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    overlapLength (W j) (W (rivals j).1) (Iio i) =
      normalizedPrefix (commonDates W) i+recordPairPrefix W (rivals j).2 i ∧
    overlapLength (W j) (W (rivals j).2) (Iio i) =
      normalizedPrefix (commonDates W) i+recordPairPrefix W (rivals j).1 i := by
  fin_cases j
  · exact ⟨pair_prefix_eq_partition W 2 i,pair_prefix_eq_partition W 1 i⟩
  · constructor
    · unfold overlapLength
      rw [pair_count_symm]
      exact pair_prefix_eq_partition W 2 i
    · exact pair_prefix_eq_partition W 0 i
  · constructor <;> unfold overlapLength <;> rw [pair_count_symm]
    · exact pair_prefix_eq_partition W 1 i
    · exact pair_prefix_eq_partition W 0 i

theorem sum_record_pair_length (W : Fin 3 → Construction.Path k q) :
    (∑ s, recordPairLength W s)=dateLength (pairDates W) := by
  unfold recordPairLength dateLength
  rw [← sum_div,← Nat.cast_sum, ← univ_inter (pairDates W),← singleton_count_partition]
  simp only [univ_inter]

theorem sum_record_pair_prefix (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    (∑ s, recordPairPrefix W s i)=normalizedPrefix (pairDates W) i := by
  unfold recordPairPrefix
  simp_rw [prefix_as_length,dateLength,← sum_div,← Nat.cast_sum,singleton_count_partition]

theorem recordPair_prefix_le_total (W : Fin 3 → Construction.Path k q) (s : Fin 3) (i : Fin k) :
    recordPairPrefix W s i ≤ recordPairLength W s := by
  rw [recordPairPrefix,prefix_as_length,recordPairLength,dateLength,dateLength]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (inter_subset_right :
    Iio i ∩ singletonDates W s ⊆ singletonDates W s)) (Nat.cast_nonneg k)

theorem shared_future_profile (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    let x := dateLength (commonDates W)
    let y := dateLength (pairDates W)
    let xs := normalizedPrefix (commonDates W) i
    let ys := normalizedPrefix (pairDates W) i
    let L (j : Fin 3) := x-xs + (y-recordPairLength W j) - (ys-recordPairPrefix W j i)
    (∀ j, 0 ≤ L j) ∧ (∑ j, L j) = 3*(x-xs)+2*(y-ys) := by
  let x := dateLength (commonDates W)
  let y := dateLength (pairDates W)
  let xs := normalizedPrefix (commonDates W) i
  let ys := normalizedPrefix (pairDates W) i
  let L (j : Fin 3) := x-xs + (y-recordPairLength W j) - (ys-recordPairPrefix W j i)
  have hSX : xs ≤ x := by
    unfold xs x
    rw [prefix_as_length,dateLength,dateLength]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (inter_subset_right :
      Iio i ∩ commonDates W ⊆ commonDates W)) (Nat.cast_nonneg k)
  have hY : recordPairLength W 0+recordPairLength W 1+recordPairLength W 2=y := by
    simpa only [Fin.sum_univ_three] using sum_record_pair_length W
  have hYs : recordPairPrefix W 0 i+recordPairPrefix W 1 i+recordPairPrefix W 2 i=ys := by
    simpa only [Fin.sum_univ_three] using sum_record_pair_prefix W i
  change (∀ j, 0 ≤ L j) ∧ (∑ j, L j) = _
  constructor
  · intro j
    unfold L
    fin_cases j
    · change 0 ≤ x-xs+(y-recordPairLength W 0)-(ys-recordPairPrefix W 0 i)
      linarith only [hSX,hY,hYs,recordPair_prefix_le_total W 1 i,recordPair_prefix_le_total W 2 i]
    · change 0 ≤ x-xs+(y-recordPairLength W 1)-(ys-recordPairPrefix W 1 i)
      linarith only [hSX,hY,hYs,recordPair_prefix_le_total W 0 i,recordPair_prefix_le_total W 2 i]
    · change 0 ≤ x-xs+(y-recordPairLength W 2)-(ys-recordPairPrefix W 2 i)
      linarith only [hSX,hY,hYs,recordPair_prefix_le_total W 0 i,recordPair_prefix_le_total W 1 i]
  · simp only [Fin.sum_univ_three,L]
    linarith only [hY,hYs]


noncomputable def futureSharedLength (W : Fin 3 → Construction.Path k q) (i : Fin k) (j : Fin 3) : ℝ :=
  dateLength (commonDates W)-normalizedPrefix (commonDates W) i+
    (dateLength (pairDates W)-recordPairLength W j)-
    (normalizedPrefix (pairDates W) i-recordPairPrefix W j i)

theorem shared_nominal_mass_eq (W : Fin 3 → Construction.Path k q) (i : Fin k) (j : Fin 3) :
    let ρ := r*Real.exp ((i.val:ℝ)/k)
    let x := dateLength (commonDates W)
    let y := dateLength (pairDates W)
    let f := r^3*Real.exp (2*x+y)
    ρ*nominalSharedMass (W j) (W (rivals j).1) (W (rivals j).2) i =
      f*Real.exp (-futureSharedLength W i j) := by
  have hPast : recordPairPrefix W (rivals j).1 i+recordPairPrefix W (rivals j).2 i+
      recordPairPrefix W j i = normalizedPrefix (pairDates W) i := by
    have h := sum_record_pair_prefix W i
    simp only [Fin.sum_univ_three] at h
    fin_cases j
    · change recordPairPrefix W 1 i+recordPairPrefix W 2 i+recordPairPrefix W 0 i=_
      linarith only [h]
    · change recordPairPrefix W 0 i+recordPairPrefix W 2 i+recordPairPrefix W 1 i=_
      linarith only [h]
    · exact h
  dsimp only
  unfold nominalSharedMass
  rw [pair_length_eq_partition,common_length_eq_prefix,(own_pair_prefix_partition W j i).1,
    (own_pair_prefix_partition W j i).2]
  have hCancel : Real.exp ((i.val:ℝ)/k)*Real.exp (-((i.val:ℝ)/k))=1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have he : (r^2*Real.exp (-((i.val:ℝ)/k)))*r*Real.exp ((i.val:ℝ)/k) = r^3 := by
    calc
      _ = r^3*(Real.exp ((i.val:ℝ)/k)*Real.exp (-((i.val:ℝ)/k))) := by ring
      _ = _ := by rw [hCancel,mul_one]
  have hArg :
      dateLength (commonDates W) + recordPairLength W j +
        (normalizedPrefix (commonDates W) i + recordPairPrefix W (rivals j).2 i) +
        (normalizedPrefix (commonDates W) i + recordPairPrefix W (rivals j).1 i) -
        normalizedPrefix (commonDates W) i =
      2*dateLength (commonDates W)+dateLength (pairDates W)-futureSharedLength W i j := by
    unfold futureSharedLength
    linarith only [hPast]
  dsimp only
  rw [hArg,Real.exp_sub]
  -- Cancel the two stage survival factors, then collect the common return rate.
  have hExp : Real.exp (2*dateLength (commonDates W)+dateLength (pairDates W)) /
      Real.exp (futureSharedLength W i j) =
      Real.exp (2*dateLength (commonDates W)+dateLength (pairDates W)) *
        Real.exp (-futureSharedLength W i j) := by
    rw [Real.exp_neg,div_eq_mul_inv]
  rw [hExp]
  calc
    _ = ((r^2*Real.exp (-((i.val:ℝ)/k)))*r*Real.exp ((i.val:ℝ)/k))*
      (Real.exp (2*dateLength (commonDates W)+dateLength (pairDates W))*Real.exp (-futureSharedLength W i j)) := by ring
    _ = _ := by rw [he]; ring


/-- Repeating one shared rival in the offered piece is exactly the single
shared-column mass rather than a two-rival union. -/
theorem nominalSharedMass_duplicate (hk : 0 < k) (own rival : Construction.Path k q) (i : Fin k) :
    nominalSharedMass own rival rival i =
      r*Real.exp (-((i.val:ℝ)/k))*Real.exp (overlapLength own rival (Iio i)) := by
  classical
  have hCount : overlapLength rival rival univ=1 := by
    have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [overlapLength,pairCoincidenceCount,hkR]
  have hTriple : commonLength own rival rival (Iio i) = overlapLength own rival (Iio i) := by
    unfold commonLength overlapLength tripleCoincidenceCount pairCoincidenceCount
    simp only [and_self]
  unfold nominalSharedMass
  rw [hCount,hTriple]
  have hh : 1+overlapLength own rival (Iio i)+overlapLength own rival (Iio i)-
      overlapLength own rival (Iio i) = 1+overlapLength own rival (Iio i) := by ring
  dsimp only
  rw [hh,Real.exp_add]
  have hR : r^2*Real.exp 1=r := by
    unfold r
    rw [pow_two,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  calc
    _ = (r^2*Real.exp 1)*Real.exp (-((i.val:ℝ)/k))*Real.exp (overlapLength own rival (Iio i)) := by ring
    _ = _ := by rw [hR]


/-- Exact finite profile constraints for the two-rival stage. -/
theorem actual_two_rival_profile (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    let x := dateLength (commonDates W)
    let y := dateLength (pairDates W)
    let xs := normalizedPrefix (commonDates W) i
    let ys := normalizedPrefix (pairDates W) i
    let l₁ := overlapLength (W j) (W (rivals j).1) (Iio i)
    let l₂ := overlapLength (W j) (W (rivals j).2) (Iio i)
    let σ := overlapLength (W (rivals j).1) (W (rivals j).2) univ
    0 ≤ xs ∧ xs ≤ x ∧ x ≤ σ ∧ σ ≤ x+y ∧ σ+l₂-xs ≤ x+y ∧
      l₁+l₂-2*xs = ys-recordPairPrefix W j i ∧ ys-recordPairPrefix W j i ≤ y := by
  let x := dateLength (commonDates W)
  let y := dateLength (pairDates W)
  let xs := normalizedPrefix (commonDates W) i
  let ys := normalizedPrefix (pairDates W) i
  have hTotal (s : Fin 3) : 0 ≤ recordPairLength W s := by unfold recordPairLength dateLength; positivity
  have hPast (s : Fin 3) : 0 ≤ recordPairPrefix W s i := by unfold recordPairPrefix normalizedPrefix; positivity
  have hXS : 0 ≤ xs ∧ xs ≤ x := by
    refine ⟨by unfold xs normalizedPrefix; positivity,?_⟩
    change normalizedPrefix (commonDates W) i ≤ x
    rw [prefix_as_length]
    unfold x dateLength
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (inter_subset_right :
      Iio i ∩ commonDates W ⊆ commonDates W)) (Nat.cast_nonneg k)
  have hYS : ys ≤ y := by
    change normalizedPrefix (pairDates W) i ≤ y
    rw [prefix_as_length]
    unfold y dateLength
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (inter_subset_right :
      Iio i ∩ pairDates W ⊆ pairDates W)) (Nat.cast_nonneg k)
  have hT : recordPairLength W 0+recordPairLength W 1+recordPairLength W 2=y := by
    simpa only [Fin.sum_univ_three] using sum_record_pair_length W
  have hP : recordPairPrefix W 0 i+recordPairPrefix W 1 i+recordPairPrefix W 2 i=ys := by
    simpa only [Fin.sum_univ_three] using sum_record_pair_prefix W i
  dsimp only
  rw [pair_length_eq_partition,(own_pair_prefix_partition W j i).1,(own_pair_prefix_partition W j i).2]
  change 0≤xs ∧ xs≤x ∧ x≤x+recordPairLength W j ∧ x+recordPairLength W j≤x+y ∧
    x+recordPairLength W j+(xs+recordPairPrefix W (rivals j).1 i)-xs ≤ x+y ∧
    xs+recordPairPrefix W (rivals j).2 i+(xs+recordPairPrefix W (rivals j).1 i)-2*xs =
      ys-recordPairPrefix W j i ∧ ys-recordPairPrefix W j i≤y
  refine ⟨hXS.1,hXS.2,by linarith only [hTotal j],?_,?_,?_,by linarith only [hYS,hPast j]⟩
  · fin_cases j
    · change x+recordPairLength W 0≤x+y
      linarith only [hT,hTotal 1,hTotal 2]
    · change x+recordPairLength W 1≤x+y
      linarith only [hT,hTotal 0,hTotal 2]
    · change x+recordPairLength W 2≤x+y
      linarith only [hT,hTotal 0,hTotal 1]
  · fin_cases j
    · change x+recordPairLength W 0+(xs+recordPairPrefix W 1 i)-xs≤x+y
      linarith only [hT,hTotal 2,recordPair_prefix_le_total W 1 i]
    · change x+recordPairLength W 1+(xs+recordPairPrefix W 0 i)-xs≤x+y
      linarith only [hT,hTotal 2,recordPair_prefix_le_total W 0 i]
    · change x+recordPairLength W 2+(xs+recordPairPrefix W 0 i)-xs≤x+y
      linarith only [hT,hTotal 1,recordPair_prefix_le_total W 0 i]
  · fin_cases j
    · change xs+recordPairPrefix W 2 i+(xs+recordPairPrefix W 1 i)-2*xs = ys-recordPairPrefix W 0 i
      linarith only [hP]
    · change xs+recordPairPrefix W 2 i+(xs+recordPairPrefix W 0 i)-2*xs = ys-recordPairPrefix W 1 i
      linarith only [hP]
    · change xs+recordPairPrefix W 1 i+(xs+recordPairPrefix W 0 i)-2*xs = ys-recordPairPrefix W 2 i
      linarith only [hP]

end SubadditiveProphet.Refined.ThreeRecords
