import SubadditiveProphet.Refined.ThreeSharedReturns
import SubadditiveProphet.Refined.ThreeUniformStageMass

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (rivals commonFraction pairOnlyFraction pairFraction
  commonDates pairDates all_test_count)
open scoped BigOperators

variable {k q : ℕ}

namespace CoverPlan

theorem rotated_overlap_count (W : Fin 3 → Construction.Path k q) (s : Fin 3) :
    overlapTestCount univ (rotatedPaths W s) = overlapTestCount univ W := by
  classical
  have hI (i : Fin k) : (univ : Finset (Fin 3)).image (fun j => rotatedPaths W s j i) =
      univ.image (fun j => W j i) := by
    have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    fin_cases s <;> simp [hu,rotatedPaths,rivals]
    all_goals
      ext d
      simp only [mem_insert,mem_singleton]
      tauto
  unfold overlapTestCount
  simp only [hI]

theorem chosen_pair_overlap_count (W : Fin 3 → Construction.Path k q) (s : Fin 3) :
    overlapTestCount univ (chosenPairPaths W s) +
      pairCoincidenceCount (W (rivals s).1) (W (rivals s).2) univ = 2*k := by
  classical
  let a := W (rivals s).1
  let b := W (rivals s).2
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  have hAt (i : Fin k) :
      ((univ : Finset (Fin 2)).image (fun j => chosenPairPaths W s j i)).card +
        (if a i = b i then 1 else 0) = 2 := by
    rw [hu,image_insert,image_singleton]
    by_cases he : a i = b i <;> simp [chosenPairPaths,a,b,he,card_insert_of_notMem]
  have hSum := sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun i _ => hAt i)
  simp only [sum_add_distrib,← sum_filter, sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] at hSum
  exact hSum.trans (Nat.mul_comm _ _)

theorem all_exp_rate (W : Fin 3 → Construction.Path k q) (hk : 0 < k) :
    Real.exp (-(overlapTestCount univ W:ℝ)/k) =
      r^3*Real.exp (2*commonFraction W+pairOnlyFraction W) := by
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := all_test_count W
  unfold r commonFraction pairOnlyFraction
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  field_simp [hkR]
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

private theorem pair_exp_rate (W : Fin 3 → Construction.Path k q) (hk : 0 < k) (s : Fin 3) :
    Real.exp (-(overlapTestCount univ (chosenPairPaths W s):ℝ)/k) =
      r^2*Real.exp (pairFraction W s) := by
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : (overlapTestCount univ (chosenPairPaths W s):ℝ) +
      pairCoincidenceCount (W (rivals s).1) (W (rivals s).2) univ=2*k := by
    exact_mod_cast chosen_pair_overlap_count W s
  unfold r pairFraction
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  field_simp [hkR]
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

noncomputable def smoothGroupFee (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) : SharedKind → ℝ
  | .all => r^3*Real.exp (2*commonFraction W+pairOnlyFraction W)
  | .unanimousPair s => r^2*Real.exp (pairFraction W s)
  | .mixedPair _ => (plan.eligible.card:ℝ)/k*r^3*Real.exp (2*commonFraction W+pairOnlyFraction W)

noncomputable def smoothFeeAt (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) (i : Fin k) : ℝ :=
  match plan.sharedKind (dateShape W i) with
  | none => 0
  | some g => plan.smoothGroupFee W g

/-- The finite grouped return fees converge uniformly to the expressions
used by the three-record scalar loss ledger. -/
theorem uniform_group_fees :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) (g : SharedKind),
        |(plan.groupFee W g:ℝ)-plan.smoothGroupFee W g| ≤ e k := by
  obtain ⟨e,he,hE⟩ := uniform_survival_with_removed_tests
  refine ⟨e,he,?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨hE'.1,?_⟩
  intro q plan W g
  have hAll : overlapTestCount univ W ≤ 3*k := by
    have h := all_test_count W
    exact_mod_cast (show (overlapTestCount univ W:ℝ) ≤ 3*k from by
      linarith only [h, (Nat.cast_nonneg (commonDates W).card : (0:ℝ) ≤ _),
        (Nat.cast_nonneg (pairDates W).card : (0:ℝ) ≤ _)])
  have hPair (s : Fin 3) : overlapTestCount univ (chosenPairPaths W s) ≤ 3*k := by
    have h := chosen_pair_overlap_count W s
    omega
  cases g with
  | all =>
    have h := hE'.2 _ hAll 1 (by decide)
    rw [all_exp_rate W hk] at h
    simpa [groupFee,smoothGroupFee] using h
  | unanimousPair s =>
    have h := hE'.2 _ (hPair s) 1 (by decide)
    rw [pair_exp_rate W hk] at h
    simpa [groupFee,smoothGroupFee] using h
  | mixedPair s =>
    have h := hE'.2 _ hAll 2 (by decide)
    rw [all_exp_rate W hk] at h
    have hD : ((plan.eligible.card:ℝ)/k) ≤ 1 := by
      have h' := card_le_univ plan.eligible
      rw [Fintype.card_fin] at h'
      exact (div_le_one hkR).mpr (by exact_mod_cast h')
    unfold groupFee smoothGroupFee
    push_cast
    rw [rotated_overlap_count, mul_one_div, mul_assoc, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (plan.eligible.card:ℝ)/k)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hD).trans h

end CoverPlan
end SubadditiveProphet.Refined.ThreeRecords
