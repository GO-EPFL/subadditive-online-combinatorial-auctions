import SubadditiveProphet.Refined.FourBase
import SubadditiveProphet.Refined.FourDateWeights
import SubadditiveProphet.Budgets.FourRowChecks

namespace SubadditiveProphet.Refined
open Finset Construction Budgets.FourRecords Budgets.Interval

noncomputable section

def refinedPremium {P : Profile} (D : RefinedWeightedDates P) : ℝ :=
  r^3 * ∑ p, D.weight p * ∑ i, P.bestWeight p i

private theorem sum_map_fin {α : Type} (xs : List α) (f : α → ℝ) :
    (xs.map f).sum = ∑ j : Fin xs.length, f xs[j.val] := by
  have h := congrArg (fun ys : List α => (ys.map f).sum) (List.ofFn_getElem (xs := xs))
  rw [List.map_ofFn,List.sum_ofFn] at h
  exact h.symm

theorem RefinedWeightedDates.layer_lower {P : Profile} (D : RefinedWeightedDates P)
    {ι : Type} [Fintype ι] (S : ι → Finset (Fin 15)) (w t : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hpoint : ∀ p, ∑ j, w j * indicator (S j) p ≤ ∑ i, P.bestWeight p i) :
    P.mean (fun p => ∑ j, r^3*w j*premiumAffine (S j) (t j) p) ≤ refinedPremium D := by
  classical
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  have hs (j : ι) :
      (r^3*w j)*P.mean (premiumAffine (S j) (t j)) ≤
        r^3*w j * ∑ p ∈ S j, D.weight p :=
    mul_le_mul_of_nonneg_left (D.affine_subset_lower (S j) (t j)) (mul_nonneg hr (hw j))
  rw [P.mean_sum]
  simp only [P.mean_mul]
  apply (sum_le_sum (fun j _ => hs j)).trans
  unfold refinedPremium
  have hsplit : (∑ j, r^3*w j*∑ p ∈ S j, D.weight p) =
      r^3 * ∑ j, w j*∑ p ∈ S j, D.weight p := by
    rw [mul_sum]
    exact sum_congr rfl (fun p _ => by ring)
  rw [hsplit]
  apply mul_le_mul_of_nonneg_left _ hr
  calc
    _ = ∑ j, ∑ p, D.weight p*(w j*indicator (S j) p) := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      simp only [indicator,mul_ite,mul_one,mul_zero]
      rw [sum_ite_mem,univ_inter]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = ∑ p, D.weight p*∑ j, w j*indicator (S j) p := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hpoint p) (D.nonneg p))

theorem RefinedWeightedDates.fixed_pair_affine_lower {P : Profile} (D : RefinedWeightedDates P)
    (i : Fin 4) (j : Fin 6) (τ lo hi : ℝ) (W : Fin 15 → ℝ)
    (hlo : 0 ≤ lo) (hweight_lo : lo ≤ P.rivalWeight j) (hweight_hi : P.rivalWeight j ≤ hi)
    (hW : P.mean W ≤ P.rivalWeight j) :
    let E := premiumAffine (eligibleTypes i j) τ
    P.mean (fun p => lo*E p) ≤ ∑ p, D.weight p*P.bestWeight p i ∧
    P.mean (fun p => hi*E p+premiumIntegral*(W p-hi)) ≤ ∑ p, D.weight p*P.bestWeight p i := by
  classical
  let S := eligibleTypes i j
  let E := premiumAffine S τ
  let I := ∑ p ∈ S, D.weight p
  have hI₀ : 0 ≤ I := sum_nonneg (fun p _ => D.nonneg p)
  have hI : I ≤ premiumIntegral := by
    rw [← D.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun p _ _ => D.nonneg p)
  have hsub : P.mean E ≤ I := D.affine_subset_lower S τ
  have he : 0 ≤ premiumIntegral := by rw [← D.total]; exact sum_nonneg (fun p _ => D.nonneg p)
  have hIbest : I*P.rivalWeight j ≤ ∑ p, D.weight p*P.bestWeight p i := by
    unfold I
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ S, D.weight p*P.bestWeight p i :=
        sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (P.rival_le_best ((mem_filter.mp hp).2)) (D.nonneg p))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun p _ _ =>
        mul_nonneg (D.nonneg p) (P.bestWeight_nonneg p i))
  change P.mean (fun p => lo*E p) ≤ _ ∧ P.mean (fun p => hi*E p+premiumIntegral*(W p-hi)) ≤ _
  constructor
  · rw [P.mean_mul]
    calc
      _ ≤ lo*I := mul_le_mul_of_nonneg_left hsub hlo
      _ = I*lo := mul_comm _ _
      _ ≤ I*P.rivalWeight j := mul_le_mul_of_nonneg_left hweight_lo hI₀
      _ ≤ _ := hIbest
  · rw [P.mean_add,P.mean_mul,P.mean_mul (fun p => W p-hi),P.mean_sub,P.mean_const]
    have hhi : 0 ≤ hi := hlo.trans (hweight_lo.trans hweight_hi)
    have h₁ := mul_le_mul_of_nonneg_left hsub hhi
    have h₂ := mul_nonneg (sub_nonneg.mpr hI) (sub_nonneg.mpr hweight_hi)
    have h₃ := mul_le_mul_of_nonneg_left hW he
    nlinarith only [h₁,h₂,h₃,hIbest]

def refinedFixedVertex (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15) : ℝ :=
  let S := eligibleTypes i choice.pair
  let τ : ℝ := p.mean (fun u => if u ∈ S then 1 else 0)
  let E := premiumAffine S τ z
  let b := R (pairAsAxis choice.pair)
  if choice.chord then
    let w := 1-Real.exp ((b.lo:ℝ)-1)
    r^3 * (w*E+premiumIntegral*(fixedWeightVertex R choice.pair z-w))
  else r^3 * ((1-Real.exp ((b.hi:ℝ)-1))*E)

theorem RefinedWeightedDates.fixedVertex_lower {P : Profile} (D : RefinedWeightedDates P)
    (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (a : FixedPair)
    (hB : (R (pairAsAxis a.pair)).Contains (P.pairOverlap a.pair))
    (hhi : (R (pairAsAxis a.pair)).hi ≤ 1) :
    P.mean (refinedFixedVertex R p i a) ≤ r^3 * ∑ z, D.weight z * P.bestWeight z i := by
  let b := R (pairAsAxis a.pair)
  let lo := 1-Real.exp ((b.hi:ℝ)-1)
  let hi := 1-Real.exp ((b.lo:ℝ)-1)
  let τ := ((p.mean (fun z => if z ∈ eligibleTypes i a.pair then 1 else 0)):ℝ)
  have h0 : 0 ≤ lo := by
    unfold lo
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (by exact_mod_cast hhi)))
  have hlow : lo ≤ P.rivalWeight a.pair := by
    unfold lo Profile.rivalWeight
    exact sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right hB.2 1)) _
  have hhigh : P.rivalWeight a.pair ≤ hi := by
    unfold hi Profile.rivalWeight
    exact sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right hB.1 1)) _
  have h := D.fixed_pair_affine_lower i a.pair τ lo hi (fixedWeightVertex R a.pair)
    h0 hlow hhigh (fixedWeightVertex_valid P R a.pair hB)
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  unfold refinedFixedVertex
  by_cases hc : a.chord = true
  · simp only [hc,if_true,P.mean_mul]
    exact mul_le_mul_of_nonneg_left h.2 hr
  · simp only [if_neg hc]
    rw [P.mean_mul]
    exact mul_le_mul_of_nonneg_left h.1 hr

def refinedLayerVertex (p : TrialPoint) (a : Layer) (z : Fin 15) : ℝ :=
  let τ : ℝ := p.mean (fun i => if i ∈ a.types then 1 else 0)
  r^3 * a.increment * premiumAffine a.types τ z

theorem RefinedWeightedDates.layerVertex_lower {P : Profile} (D : RefinedWeightedDates P)
    (p : TrialPoint) (w : Fin 6 → ℚ) (ls : List Layer)
    (hd : LayerDataValid w ls) (hw : ∀ j, (w j:ℝ) ≤ P.rivalWeight j) :
    P.mean (fun z => (ls.map (fun a => refinedLayerVertex p a z)).sum) ≤ refinedPremium D := by
  let L (j : Fin ls.length) := ls[j.val]
  let S (j : Fin ls.length) := (L j).types
  let d (j : Fin ls.length) : ℝ := (L j).increment
  let t (j : Fin ls.length) : ℝ := p.mean (fun u => if u ∈ S j then 1 else 0)
  have hd0 (j : Fin ls.length) : 0 ≤ d j := by
    exact Rat.cast_nonneg.mpr (hd.1 (L j) (List.getElem_mem ..))
  have hpoint (u : Fin 15) : ∑ j, d j*indicator (S j) u ≤ ∑ i, P.bestWeight u i := by
    calc
      _ = ((ls.map fun X => if u ∈ X.types then X.increment else 0).sum : ℝ) := by
        rw [sum_map_fin]
        apply sum_congr rfl
        intro j _
        by_cases hj : u ∈ S j <;> simp [S,L,d,indicator,hj]
      _ ≤ (∑ i, ((lowerBestWeight w u i):ℝ)) := by
        have h := (Rat.cast_le (K := ℝ)).mpr (hd.2 u)
        push_cast at h
        simpa [List.map_map,Function.comp_def,apply_ite] using h
      _ ≤ _ := sum_le_sum (fun i _ => lowerBest_le P w u i hw)
  have h := D.layer_lower S d t hd0 hpoint
  simp only [sum_map_fin]
  exact h

end
end SubadditiveProphet.Refined

namespace SubadditiveProphet.Refined
open Finset Construction Budgets.FourRecords Budgets.Interval Separation

noncomputable section

/-- Data for the two kinds of supporting premium inequalities and the
linear and box constraints. -/
inductive RefinedRowSource where
  | pairOrder (smaller larger : Fin 6)
  | boxLower (axis : Fin 11)
  | boxUpper (axis : Fin 11)
  | budgetLayer (p : TrialPoint) (pairLower : Fin 6 → ℚ) (layers : List Layer)
      (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ)
  | budgetFixed (p : TrialPoint) (choices : Fin 4 → FixedPair)
      (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ)

def RefinedRowSource.vertex (R : Fin 11 → Box) (z : Fin 15) : RefinedRowSource → ℝ
  | .pairOrder j k => (RowSource.pairOrder j k).vertex R z
  | .boxLower j => (RowSource.boxLower j).vertex R z
  | .boxUpper j => (RowSource.boxUpper j).vertex R z
  | .budgetLayer p _ ls rates trials =>
    refinedBaseVertex R (fun j => p.onBox R j) p.unanimous z +
      (ls.map fun a => refinedLayerVertex p a z).sum +
      singletonAffine (fun i => rates i) (fun j => trials j) z
  | .budgetFixed p choices rates trials =>
    refinedBaseVertex R (fun j => p.onBox R j) p.unanimous z +
      (∑ i, refinedFixedVertex R p i (choices i) z) +
      singletonAffine (fun i => rates i) (fun j => trials j) z

def RefinedRowSource.Valid (R : Fin 11 → Box) : RefinedRowSource → Prop
  | .pairOrder j k => k=0 ∨ k=1 ∧ (j=2 ∨ j=3 ∨ j=4)
  | .boxLower _ | .boxUpper _ => True
  | .budgetLayer _ w ls rates _ =>
    LayerDataValid w ls ∧
      (∀ j : Fin 6, LowerWeightCheck R j (w j)) ∧
      ∀ i : Fin 16, (rates i : ℝ) ≤ thirdRate (pairCap R 0 : ℝ) i
  | .budgetFixed _ _ rates _ =>
     (∀ j : Fin 6, (R (pairAsAxis j)).hi ≤ 1) ∧
      ∀ i : Fin 16, (rates i : ℝ) ≤ thirdRate (pairCap R 0 : ℝ) i

private theorem refined_pairOverlap_le_one (P : Profile) (j : Fin 6) : P.pairOverlap j ≤ 1 := by
  have hb : ∀ j : Fin 6, (fourSubsets (pairAsAxis j)).card = 2 := by decide
  have h := (P.duplicateRate_bounds (pairAsAxis j)).2
  rw [hb j] at h
  norm_num at h
  exact h

theorem refined_pairCap_bound (P : Profile) (R : Fin 11 → Box) (hP : Ordered P)
    (hR : ∀ j, (R j).Contains (P.duplicateRate j)) (j : Fin 6) :
    P.pairOverlap j ≤ (pairCap R j:ℝ) := by
  unfold pairCap
  rw [Rat.cast_min,Rat.cast_min]
  refine le_min (hR (pairAsAxis j)).2 (le_min (hP.1 j |>.trans (hR 0).2) ?_)
  split_ifs with hj
  · exact (hP.2 j hj).trans (hR 1).2
  · simpa only [Rat.cast_one] using refined_pairOverlap_le_one P j

private theorem refined_lower_weight_valid (P : Profile) (R : Fin 11 → Box) (hP : Ordered P)
    (hR : ∀ j, (R j).Contains (P.duplicateRate j)) (j : Fin 6) (w : ℚ)
    (hw : LowerWeightCheck R j w) : (w:ℝ) ≤ P.rivalWeight j := by
  rcases hw with rfl | h
  · rw [Rat.cast_zero]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (refined_pairOverlap_le_one P j)))
  · have hi := (Box.contains_pt 1).sub (Box.dyadicExpPoint_contains (pairCap R j-1))
    push_cast at hi
    exact ((Rat.cast_le (K := ℝ)).mpr h).trans (hi.1.trans
      (sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right (refined_pairCap_bound P R hP hR j) 1)) 1))

theorem singletonPremium_mono {P : Profile} (D : BinnedDates P) {x y : Fin 16 → ℝ}
    (h : ∀ i, x i ≤ y i) : singletonPremium D x ≤ singletonPremium D y := by
  unfold singletonPremium
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.exp_pos _).le 3)
  exact sum_le_sum (fun i _ => sum_le_sum (fun p _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i) (D.nonneg i p)) (Nat.cast_nonneg _)))

private theorem trialUnanimous_nonneg (a : TrialPoint) : 0 ≤ (a.unanimous : ℝ) := by
  apply Rat.cast_nonneg.mpr
  unfold TrialPoint.unanimous TrialPoint.mean
  positivity

/-- An affine row selected for a leaf is nonpositive whenever the leaf's
budget upper inequality holds. -/
theorem RefinedRowSource.vertex_nonpos {P : Profile} (D : RefinedWeightedDates P) (E : BinnedDates P)
    (R : Fin 11 → Box) (hP : Ordered P) (hR : ∀ j, (R j).Contains (P.duplicateRate j))
    (hzero : refinedBaseFour P + refinedPremium D + singletonPremium E (thirdRate (pairCap R 0 : ℝ)) ≤ 0)
    (s : RefinedRowSource) (hs : s.Valid R) :
    P.mean (s.vertex R) ≤ 0 := by
  cases s with
  | pairOrder j k => exact pairOrder_valid P hP R hs
  | boxLower j => exact boxLower_valid P R j (hR j)
  | boxUpper j => exact boxUpper_valid P R j (hR j)
  | budgetLayer p w ls rates trials =>
    have hb := refinedBaseVertex_lower P R (fun j => (p.onBox R j : ℝ))
      (trialUnanimous_nonneg p) hR
    have hp := D.layerVertex_lower p w ls hs.1
      (fun j => refined_lower_weight_valid P R hP hR j (w j) (hs.2.1 j))
    have ht := E.singletonAffine_lower (fun i => (rates i : ℝ)) (fun j => trials j)
    have ht' := ht.trans (singletonPremium_mono E hs.2.2)
    unfold RefinedRowSource.vertex
    rw [P.mean_add, P.mean_add]
    exact (add_le_add (add_le_add hb hp) ht').trans hzero
  | budgetFixed p ch rates trials =>
    classical
    have hb := refinedBaseVertex_lower P R (fun j => (p.onBox R j : ℝ))
      (trialUnanimous_nonneg p) hR
    have hp := sum_le_sum (s := (univ : Finset (Fin 4))) fun i _ =>
      D.fixedVertex_lower R p i (ch i) (hR _) (hs.1 _)
    have hp' : (∑ i, P.mean (refinedFixedVertex R p i (ch i))) ≤ refinedPremium D := by
      apply hp.trans_eq
      unfold refinedPremium
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    have ht := E.singletonAffine_lower (fun i => (rates i : ℝ)) (fun j => trials j)
    have ht' := ht.trans (singletonPremium_mono E hs.2)
    unfold RefinedRowSource.vertex
    rw [P.mean_add, P.mean_add, P.mean_sum]
    exact (add_le_add (add_le_add hb hp') ht').trans hzero

theorem scaledRowValue_le (P : Profile) (v : Row) (f : Fin 15 → ℝ)
    (h : ∀ j : Fin 15, (((v[j.val]?.getD 0 : ℤ)) : ℝ) ≤ (10^12 : ℝ)*f j) :
    rowValue P.weight v ≤ (10^12 : ℝ)*P.mean f := by
  unfold rowValue Profile.mean
  rw [mul_sum]
  refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (h j) (P.nonneg j)).trans_eq ?_
  ring

structure RefinedRow where
  multiplier : ℕ
  coefficients : Row
  source : RefinedRowSource

abbrev RefinedCertificate := List RefinedRow

def RefinedCertificate.project (C : RefinedCertificate) : Certificate :=
  C.map (fun row => (row.multiplier,row.coefficients))

def RefinedCertificate.Valid (R : Fin 11 → Box) (C : RefinedCertificate) : Prop :=
  passes C.project = true ∧
    ∀ row ∈ C, row.source.Valid R ∧
      ∀ j : Fin 15, ((row.coefficients[j.val]?.getD 0 : ℤ) : ℝ) ≤ 10^12 * row.source.vertex R j

/-- If the numerical checker authenticates every leaf, no overlap profile
satisfies the nonpositive four-record budget. The singleton lower bound
may vary with the selected leaf's common pair-overlap cap. -/
theorem refinedFour_budget_of_certificate {P : Profile} (D : RefinedWeightedDates P) (E : BinnedDates P)
    (hP : Ordered P) (T : BoxTree 11 RefinedCertificate) (value : ℝ)
    (hCert : ∀ R C, (R,C) ∈ T.leaves Verification.fourRecordRoot → C.Valid R)
    (hBudget : ∀ R, (∀ j, (R j).Contains (P.duplicateRate j)) →
      refinedBaseFour P + refinedPremium D + singletonPremium E (thirdRate (pairCap R 0 : ℝ)) ≤ value) :
    0 < value := by
  by_contra! hn
  obtain ⟨R,C,hRC,hR⟩ := T.exists_covering_leaf Verification.fourRecordRoot P.duplicateRate (fourRecordRoot_contains P)
  have hC := hCert R C hRC
  apply excludes C.project hC.1 P.weight P.nonneg P.total
  intro z hz
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hS,hbound⟩ := hC.2 row hrow
  exact (scaledRowValue_le P row.coefficients (row.source.vertex R) hbound).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (RefinedRowSource.vertex_nonpos D E R hP hR ((hBudget R hR).trans hn) row.source hS))

end
end SubadditiveProphet.Refined
