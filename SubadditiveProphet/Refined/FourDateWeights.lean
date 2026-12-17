import SubadditiveProphet.Refined.FourSingleton
import SubadditiveProphet.Refined.FourPremiumFactor

namespace SubadditiveProphet.Refined
open Finset Construction Budgets Budgets.FourRecords

noncomputable section

def premiumIntegral : ℝ := c + (earlyPremiumFactor-1)*(1-earlySurvival)

/-- Least eligible-date weight for a subset of a prescribed length. -/
def latePremium (p : ℝ) : ℝ :=
  r*(Real.exp p-1) + (earlyPremiumFactor-1)*max 0 (r*Real.exp p-earlySurvival)

structure RefinedWeightedDates (P : Profile) where
  weight : Fin 15 → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  total : ∑ p, weight p = premiumIntegral
  subset_lower : ∀ S : Finset (Fin 15), latePremium (P.mean (indicator S)) ≤ ∑ p ∈ S, weight p

def weightedPrefix (s : ℝ) : ℝ :=
  1 - Real.exp (-s) + (earlyPremiumFactor-1)*(1-Real.exp (-(min s window)))

def weightedCell (k i : ℕ) : ℝ :=
  weightedPrefix ((i+1 : ℝ)/(k:ℝ))-weightedPrefix (i/(k:ℝ))

private theorem weightedPrefix_mono : Monotone weightedPrefix := by
  intro a b hab
  unfold weightedPrefix
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg hab)
  have h₂ := Real.exp_le_exp.mpr (neg_le_neg (min_le_min_right window hab))
  have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ (1:ℝ)) (sub_nonneg.mpr earlyPremiumFactor_ge_one)
  linarith only [h₁,h₃]

theorem weightedCell_nonneg (k i : ℕ) : 0 ≤ weightedCell k i := by
  unfold weightedCell
  apply sub_nonneg.mpr
  apply weightedPrefix_mono
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

private theorem exponential_cell_antitone {h : ℝ} (hh : 0 ≤ h) :
    Antitone (fun a : ℝ => Real.exp (-a)-Real.exp (-(a+h))) := by
  intro a b hab
  have he (x : ℝ) : Real.exp (-x)-Real.exp (-(x+h)) = Real.exp (-x)*(1-Real.exp (-h)) := by
    rw [neg_add, Real.exp_add]
    ring
  simp only [he]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hab))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)))

private theorem clipped_cell_antitone {h : ℝ} (hh : 0 ≤ h) :
    Antitone (fun a : ℝ => Real.exp (-(min a window))-Real.exp (-(min (a+h) window))) := by
  intro a b hab
  change Real.exp (-(min b window))-Real.exp (-(min (b+h) window)) ≤
    Real.exp (-(min a window))-Real.exp (-(min (a+h) window))
  have hb₀ : b ≤ b+h := by linarith
  by_cases hbw : window ≤ b
  · rw [min_eq_right hbw,min_eq_right (hbw.trans hb₀),sub_self]
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (min_le_min_right window (by linarith))))
  · have hb := (lt_of_not_ge hbw).le
    rw [min_eq_left hb,min_eq_left (hab.trans hb)]
    by_cases hwa : window ≤ a+h
    · rw [min_eq_right hwa,min_eq_right (hwa.trans (by linarith))]
      exact sub_le_sub_right (Real.exp_le_exp.mpr (neg_le_neg hab)) _
    · rw [min_eq_left (lt_of_not_ge hwa).le]
      have hExp := Real.exp_le_exp.mpr (neg_le_neg (min_le_left (b+h) window))
      exact (sub_le_sub_left hExp _).trans (exponential_cell_antitone hh hab)

theorem weightedCell_antitone (k : ℕ) : Antitone (fun i : Fin k => weightedCell k i.val) := by
  intro i j hij
  unfold weightedCell weightedPrefix
  have hi (a : ℝ) : (a+1)/(k:ℝ) = a/k+1/k := add_div _ _ _
  simp only [hi]
  have hz : 0 ≤ (1:ℝ)/k := by positivity
  have h := div_le_div_of_nonneg_right (show (i.val:ℝ) ≤ j.val by exact_mod_cast hij) (Nat.cast_nonneg k)
  have h₁ := exponential_cell_antitone hz h
  have h₂ := mul_le_mul_of_nonneg_left (clipped_cell_antitone hz h)
    (sub_nonneg.mpr earlyPremiumFactor_ge_one)
  linarith only [h₁,h₂]

private theorem sum_weighted_Ico (k a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, weightedCell k i = weightedPrefix (b/(k:ℝ))-weightedPrefix (a/(k:ℝ)) := by
  induction b generalizing a with
  | zero =>
    have ha : a=0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases he : a=b+1
    · subst a
      simp
    have h : a ≤ b := by omega
    rw [sum_Ico_succ_top h,ih a h]
    simp [weightedCell, Nat.cast_succ]

private theorem sum_weighted_late (k m : ℕ) (hm : m ≤ k) :
    ∑ i ∈ lateDates k m, weightedCell k i.val =
      weightedPrefix (k/(k:ℝ))-weightedPrefix (m/(k:ℝ)) := by
  calc
    _ = ∑ i ∈ (lateDates k m).map Fin.valEmbedding, weightedCell k i :=
      (sum_map (s := lateDates k m) (f := weightedCell k) Fin.valEmbedding).symm
    _ = _ := by rw [lateDates_map_val,sum_weighted_Ico k m k hm]

private theorem sum_weighted_total {k : ℕ} (hk : 0 < k) :
    (∑ i : Fin k, weightedCell k i.val) = premiumIntegral := by
  have h := sum_weighted_late k 0 (Nat.zero_le k)
  have he : lateDates k 0 = univ := by simp [lateDates]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have hT₁ : window ≤ 1 := by norm_num [window]
  have hT₀ : 0 ≤ window := by norm_num [window]
  rw [he, div_self hk'] at h
  simpa [weightedPrefix, premiumIntegral, min_eq_right hT₁, min_eq_left hT₀, c,r,earlySurvival] using h

theorem sum_weighted_subset {k : ℕ} (hk : 0 < k) (S : Finset (Fin k)) :
    latePremium ((S.card:ℝ)/k) ≤ ∑ i ∈ S, weightedCell k i.val := by
  have h := lateDates_min_sum S (fun i => weightedCell k i.val) (weightedCell_antitone k)
  have hS : S.card ≤ k := by simpa using card_le_univ S
  have hk' : (k:ℝ) ≠ 0 := by positivity
  rw [sum_weighted_late _ _ (Nat.sub_le ..), div_self hk', Nat.cast_sub hS] at h
  have hT₁ : window ≤ 1 := by norm_num [window]
  let m := ((k:ℝ)-S.card)/k
  have he : Real.exp (-m) = r*Real.exp ((S.card:ℝ)/k) := by
    rw [show -m = -1+(S.card:ℝ)/k by dsimp [m]; field_simp; ring, Real.exp_add, r]
  have hmax : Real.exp (-(min m window))-earlySurvival =
      max 0 (Real.exp (-m)-earlySurvival) := by
    unfold earlySurvival
    rcases le_total m window with hm | hm
    · rw [min_eq_left hm, max_eq_right (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hm)))]
    · rw [min_eq_right hm, sub_self, max_eq_left (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hm)))]
  unfold weightedPrefix at h
  rw [min_eq_right hT₁] at h
  change 1-r+(earlyPremiumFactor-1)*(1-earlySurvival) -
    (1-Real.exp (-m)+(earlyPremiumFactor-1)*(1-Real.exp (-(min m window)))) ≤ _ at h
  have hf :
      1-r+(earlyPremiumFactor-1)*(1-earlySurvival) -
        (1-Real.exp (-m)+(earlyPremiumFactor-1)*(1-Real.exp (-(min m window)))) =
        latePremium ((S.card:ℝ)/k) := by
    calc
      _ = Real.exp (-m)-r+(earlyPremiumFactor-1)*(Real.exp (-(min m window))-earlySurvival) := by ring
      _ = _ := by rw [hmax, he, latePremium]; ring
  rwa [hf] at h

private def partitionDates {k q : ℕ} (W : Fin 4 → Construction.Path k q) (S : Finset (Fin 15)) : Finset (Fin k) :=
  univ.filter fun i => fourPartitionAt W i ∈ S

private theorem partition_sum_weighted {k q : ℕ} (W : Fin 4 → Construction.Path k q) (S : Finset (Fin 15)) :
    (∑ p ∈ S, ∑ i ∈ (univ.filter fun i : Fin k => fourPartitionAt W i = p), weightedCell k i.val) =
      ∑ i ∈ partitionDates W S, weightedCell k i.val := by
  classical
  simp only [partitionDates,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

def empiricalRefinedWeightedDates {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    RefinedWeightedDates (empiricalProfile hk W) where
  weight p := ∑ i ∈ univ.filter (fun i : Fin k => fourPartitionAt W i=p), weightedCell k i.val
  nonneg p := sum_nonneg (fun i _ => weightedCell_nonneg k i.val)
  total := by
    rw [partition_sum_weighted]
    simpa [partitionDates] using sum_weighted_total hk
  subset_lower S := by
    have he : (empiricalProfile hk W).mean (indicator S) = ((partitionDates W S).card:ℝ)/k := by
      unfold empiricalProfile Profile.mean
      rw [fourPartitionFrequency_mean]
      simp only [partitionDates,indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [he,partition_sum_weighted]
    exact sum_weighted_subset hk (partitionDates W S)

def premiumAffine (S : Finset (Fin 15)) (t : ℝ) (p : Fin 15) : ℝ :=
  let e := r*Real.exp t*(1+indicator S p-t)
  e-r + (if 1-window < t then (earlyPremiumFactor-1)*(e-earlySurvival) else 0)

theorem RefinedWeightedDates.affine_subset_lower {P : Profile} (D : RefinedWeightedDates P)
    (S : Finset (Fin 15)) (t : ℝ) :
    P.mean (premiumAffine S t) ≤ ∑ p ∈ S, D.weight p := by
  have h := mul_le_mul_of_nonneg_left (P.tangent_mean (indicator S) 0 t) (Real.exp_pos (-1)).le
  simp only [sub_zero] at h
  have hf : P.mean (fun p => r*Real.exp t*(1+indicator S p-t)) ≤ r*Real.exp (P.mean (indicator S)) := by
    rw [show (fun p => r*Real.exp t*(1+indicator S p-t)) =
      (fun p => r*(Real.exp t*(1+indicator S p-t))) by funext; ring, P.mean_mul]
    exact h
  apply le_trans _ (D.subset_lower S)
  have hK := sub_nonneg.mpr earlyPremiumFactor_ge_one
  unfold premiumAffine latePremium
  split_ifs
  · let E := fun p => r * Real.exp t * (1 + indicator S p - t)
    change P.mean (fun p => E p-r+(earlyPremiumFactor-1)*(E p-earlySurvival)) ≤ _
    change P.mean E ≤ _ at hf
    rw [P.mean_add,P.mean_sub E,P.mean_const,P.mean_mul (fun p => E p-earlySurvival),
      P.mean_sub E,P.mean_const]
    have g := mul_le_mul_of_nonneg_left
      ((sub_le_sub_right hf earlySurvival).trans (le_max_right 0
        (r*Real.exp (P.mean (indicator S))-earlySurvival))) hK
    linarith only [hf,g]
  · rw [show (fun p => r * Real.exp t * (1 + indicator S p - t) - r + (0:ℝ)) =
      (fun p => r * Real.exp t * (1 + indicator S p - t) - r) by simp,
      P.mean_sub,P.mean_const]
    have g := mul_nonneg hK (le_max_left 0 (r*Real.exp (P.mean (indicator S))-earlySurvival))
    linarith only [hf,g]

end
end SubadditiveProphet.Refined
