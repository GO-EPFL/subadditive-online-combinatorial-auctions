import SubadditiveProphet.Construction.MaskedOverlap
import SubadditiveProphet.Construction.TestPatterns

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests
open scoped BigOperators
noncomputable section

variable {ι : Type} {k q : ℕ}

/-- The active labels outside the frozen column of the slice. -/
def maskedSliceLabels (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (col : Column k q) (l : Column k q) : Finset (Fin k) :=
  if l = col then ∅ else maskedLabels J W dates l

theorem maskedSliceLabels_subset (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (col l : Column k q) : maskedSliceLabels J W dates col l ⊆ maskedLabels J W dates l := by
  unfold maskedSliceLabels
  split_ifs <;> simp

/-- A union of exact hit patterns on the active, unfrozen tests. -/
def slicePatternGoods (i : Fin k) (col : Column k q) (A : Column k q → Finset (Fin k))
    (patterns : Finset (Finset (Σ l, A l))) : Finset (Good k q) :=
  (slice col i).filter fun x =>
    sigmaHitsEquiv (fun l => observedHits (A l) (x l)) ∈ patterns

/-- The categorical-to-Bernoulli comparison for a whole set of asynchronous
date patterns costs one error. It does not pay the error separately for each
tuple of eligible dates. -/
theorem slicePatternGoods_mass_error (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (i : Fin k) (col : Column k q) :
    let A := maskedSliceLabels J W dates col
    ∀ patterns : Finset (Finset (Σ l, A l)),
      |sliceMass i col (slicePatternGoods i col A patterns) -
        (∑ s ∈ patterns, (1/(k:ℚ))^s.card * (Schedule.w k)^(Fintype.card (Σ l, A l)-s.card))| ≤
        columnError A := by
  classical
  intro A patterns
  have hk := Nat.zero_lt_of_lt i.isLt
  let f (t : Finset (Σ l, A l)) : ℚ := if t ∈ patterns then 1 else 0
  have hf (t) : f t ∈ Set.Icc 0 1 := by dsimp [f]; split_ifs <;> norm_num
  have hError := categorical_columns_expect_error hk A f hf
  dsimp only at hError
  let B := slicePatternGoods i col A patterns
  have hEq (x : Good k q) :
      sigmaHitsEquiv (fun l => observedHits (A l) (x l)) =
        sigmaHitsEquiv (fun l => observedHits (A l) (freeze col i x l)) := by
    apply congrArg sigmaHitsEquiv
    funext l
    by_cases h : l = col
    · subst l
      have hA0 : A col = ∅ := by simp [A,maskedSliceLabels]
      ext s
      have hs := s.property
      simp [hA0] at hs
    · simp [freeze,Function.update_of_ne h]
  have hC : (categoricalColumns hk A).expect f = sliceMass i col B := by
    rw [categoricalColumns,Law.expect_pushforward,uniform_columns_expect]
    have hfun : (fun x : Good k q => f (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) =
        (fun x => saleIndicator B (freeze col i x)) := by
      funext x
      dsimp only [f,saleIndicator]
      rw [hEq x]
      apply if_congr _ rfl rfl
      simp [B,slicePatternGoods,freeze]
    rw [hfun,expect_freeze,expect_eq_sum_div_card]
    have hb : B ⊆ slice col i := filter_subset _ _
    simp only [saleIndicator,sliceMass,sum_ite_mem,inter_eq_right.mpr hb,sum_const,nsmul_eq_mul,mul_one]
  have hD (hp : 0 ≤ 1/(k:ℚ)) (hp' : 1/(k:ℚ) ≤ 1) :
      (independentHits (1/(k:ℚ)) hp hp').expect f =
        ∑ s ∈ patterns, (1/(k:ℚ))^s.card * (Schedule.w k)^(Fintype.card (Σ l,A l)-s.card) := by
    simp only [Law.expect,independentHits,f,mul_ite,mul_one,mul_zero,independent,Schedule.w]
    rw [sum_ite_mem,univ_inter]
  rwa [hC,hD] at hError


theorem slicePatternGoods_mass_approx (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (i : Fin k) (col : Column k q) :
    let A := maskedSliceLabels J W dates col
    ∀ patterns : Finset (Finset (Σ l, A l)),
      |sliceMass i col (slicePatternGoods i col A patterns) -
        (∑ s ∈ patterns, (1/(k:ℚ))^s.card * (Schedule.w k)^(Fintype.card (Σ l, A l)-s.card))| ≤
        (J.card:ℚ)^2/(k:ℚ) := by
  intro A patterns
  have hk := Nat.zero_lt_of_lt i.isLt
  have hA (l) : A l ⊆ maskedLabels J W dates l := maskedSliceLabels_subset J W dates col l
  have hMax (l) : (A l).card ≤ J.card :=
    (card_le_card (hA l)).trans (maskedLabels_card_le J W dates l)
  have hCount : ∑ l, (A l).card ≤ k*J.card := by
    exact (sum_le_sum fun l _ => card_le_card (hA l)).trans <|
      (sum_maskedLabels_card J W dates).trans_le (maskedTestCount_le J W dates)
  exact (slicePatternGoods_mass_error J W dates i col patterns).trans (columnError_le hk A hMax hCount)

/-- Exact test-pattern sums of fixed cardinality simplify to one odds
factor per hit and the cardinality of the eligible pattern family. -/
theorem slicePattern_formula_constant_hits (A : Column k q → Finset (Fin k))
    (patterns : Finset (Finset (Σ l, A l))) (b : ℕ) (hb : ∀ s ∈ patterns, s.card = b) :
    (∑ s ∈ patterns, (1/(k:ℚ))^s.card * (Schedule.w k)^(Fintype.card (Σ l,A l)-s.card)) =
      (patterns.card:ℚ)*(1/(k:ℚ))^b * (Schedule.w k)^(Fintype.card (Σ l,A l)-b) := by
  calc
    _ = ∑ _ ∈ patterns, (1/(k:ℚ))^b * (Schedule.w k)^(Fintype.card (Σ l,A l)-b) := by
      apply sum_congr rfl
      intro s hs
      rw [hb s hs]
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_assoc]


/-- A prescribed hit on one active test multiplies the all-miss probability
by one over the number of rival symbols. -/
theorem slicePattern_formula_odds (hk : 1 < k) (A : Column k q → Finset (Fin k))
    (patterns : Finset (Finset (Σ l, A l))) (b : ℕ)
    (hb : ∀ s ∈ patterns, s.card = b) (hs : b ≤ Fintype.card (Σ l,A l)) :
    (∑ s ∈ patterns, (1/(k:ℚ))^s.card * (Schedule.w k)^(Fintype.card (Σ l,A l)-s.card)) =
      (patterns.card:ℚ) * (Schedule.w k)^Fintype.card (Σ l,A l) * (1/((k:ℚ)-1))^b := by
  rw [slicePattern_formula_constant_hits A patterns b hb]
  have hkq : (1:ℚ) < k := by exact_mod_cast hk
  have hOdds : (1/(k:ℚ))/Schedule.w k = 1/((k:ℚ)-1) := by
    unfold Schedule.w
    field_simp [show (k:ℚ) ≠ 0 by positivity, (sub_pos.mpr hkq).ne']
  have he : (Schedule.w k)^Fintype.card (Σ l,A l) =
      (Schedule.w k)^(Fintype.card (Σ l,A l)-b)*(Schedule.w k)^b := by
    rw [← pow_add,Nat.sub_add_cancel hs]
  have hp : ((1/(k:ℚ))/Schedule.w k)^b = (1/(k:ℚ))^b/(Schedule.w k)^b :=
    div_pow _ _ _
  rw [← hOdds,hp,he]
  symm
  calc
    _ = (patterns.card:ℚ) * (Schedule.w k)^(Fintype.card (Σ l,A l)-b) *
        ((Schedule.w k)^b * ((1/(k:ℚ))^b/(Schedule.w k)^b)) := by ring
    _ = _ := by
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (Schedule.w_pos hk).ne')]
      ring

end
end SubadditiveProphet.Construction
