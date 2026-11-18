import SubadditiveProphet.Budgets.FourProfile

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction
noncomputable section

def indicator (S : Finset (Fin 15)) (x : Fin 15) : ℝ := if x ∈ S then 1 else 0

/-- Distribution of the date weight `exp(-s)` over partition types. The
last field is the late-date rearrangement bound for every set of types. -/
structure WeightedDates (P : Profile) where
  weight : Fin 15 → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  total : ∑ p, weight p = c
  subset_lower : ∀ S : Finset (Fin 15), r*(Real.exp (P.mean (indicator S))-1) ≤ ∑ p ∈ S, weight p

def Profile.pairOverlap (P : Profile) (j : Fin 6) : ℝ :=
  P.duplicateRate (Fin.castLE (by decide) j)

def Profile.rivalWeight (P : Profile) (j : Fin 6) : ℝ := 1-Real.exp (P.pairOverlap j-1)

def Profile.bestWeight (P : Profile) (p : Fin 15) (i : Fin 4) : ℝ := by
  classical
  exact (insert 0 ((fourEligible p i).image P.rivalWeight)).max' (insert_nonempty ..)

theorem Profile.bestWeight_nonneg (P : Profile) (p : Fin 15) (i : Fin 4) : 0 ≤ P.bestWeight p i := by
  unfold Profile.bestWeight
  exact le_max' _ _ (mem_insert_self ..)

theorem Profile.bestWeight_le_one (P : Profile) (p : Fin 15) (i : Fin 4) : P.bestWeight p i ≤ 1 := by
  classical
  unfold Profile.bestWeight
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | h
  · norm_num
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact sub_le_self _ (Real.exp_pos _).le

theorem Profile.rival_le_best (P : Profile) {p : Fin 15} {i : Fin 4} {j : Fin 6}
    (h : j ∈ fourEligible p i) : P.rivalWeight j ≤ P.bestWeight p i := by
  unfold Profile.bestWeight
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ h))

theorem Profile.bestWeight_cases (P : Profile) (p : Fin 15) (i : Fin 4) :
    P.bestWeight p i = 0 ∨ ∃ j ∈ fourEligible p i, P.bestWeight p i = P.rivalWeight j := by
  classical
  unfold Profile.bestWeight
  have hm := max'_mem (insert (0:ℝ) ((fourEligible p i).image P.rivalWeight)) (insert_nonempty ..)
  rcases mem_insert.mp hm with h | h
  · exact Or.inl h
  · obtain ⟨j,hj,h⟩ := mem_image.mp h
    exact Or.inr ⟨j,hj,h.symm⟩

def Profile.premium (P : Profile) (D : WeightedDates P) : ℝ :=
  r^3 * ∑ p, D.weight p * ∑ i, P.bestWeight p i

theorem WeightedDates.affine_subset_lower {P : Profile} (D : WeightedDates P)
    (S : Finset (Fin 15)) (a : ℝ) :
    r * (P.mean (fun p => Real.exp a * (1 + indicator S p - a) - 1)) ≤ ∑ p ∈ S, D.weight p := by
  rw [P.mean_sub,P.mean_const]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (by
    simpa using P.tangent_mean (indicator S) 0 a) _) (Real.exp_pos (-1)).le).trans (D.subset_lower S)

/-- The weighted threshold decomposition lower-bounds the best eligible
premium. The pointwise comparison can be checked on the fifteen partitions. -/
theorem Profile.layer_premium_lower (P : Profile) (D : WeightedDates P)
    {ι : Type} [Fintype ι] (S : ι → Finset (Fin 15)) (w t : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hpoint : ∀ p, ∑ j, w j * indicator (S j) p ≤ ∑ i, P.bestWeight p i) :
    P.mean (fun p => ∑ j, r^4*w j*(Real.exp (t j)*(1+indicator (S j) p-t j)-1)) ≤ P.premium D := by
  classical
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hs (j : ι) :
      (r^4*w j) * P.mean (fun p => Real.exp (t j)*(1+indicator (S j) p-t j)-1) ≤
        r^3 * w j * ∑ p ∈ S j, D.weight p := by
    have h := mul_le_mul_of_nonneg_left (D.affine_subset_lower (S j) (t j))
      (mul_nonneg (pow_nonneg hr 3) (hw j))
    nlinarith only [h]
  rw [P.mean_sum]
  simp only [P.mean_mul]
  apply (sum_le_sum (fun j _ => hs j)).trans
  unfold Profile.premium
  have hsplit : (∑ j, r^3*w j*∑ p ∈ S j, D.weight p) =
      r^3 * ∑ j, w j*∑ p ∈ S j, D.weight p := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [hsplit]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr 3)
  calc
    _ = ∑ j, ∑ p, D.weight p*(w j*indicator (S j) p) := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      simp only [indicator,mul_ite,mul_one,mul_zero]
      rw [sum_ite_mem,univ_inter]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = ∑ p, D.weight p * ∑ j, w j*indicator (S j) p := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ _ := sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hpoint p) (D.nonneg p))

def eligibleTypes (i : Fin 4) (j : Fin 6) : Finset (Fin 15) :=
  univ.filter fun p => j ∈ fourEligible p i

theorem Profile.fixed_pair_affine_lower (P : Profile) (D : WeightedDates P) (i : Fin 4) (j : Fin 6)
    (τ lo hi : ℝ) (W : Fin 15 → ℝ)
    (hlo : 0 ≤ lo) (hweight_lo : lo ≤ P.rivalWeight j) (hweight_hi : P.rivalWeight j ≤ hi)
    (hW : P.mean W ≤ P.rivalWeight j) :
    let s := eligibleTypes i j
    let E (p : Fin 15) := r*(Real.exp τ*(1+indicator s p-τ)-1)
    P.mean (fun p => lo*E p) ≤ ∑ p, D.weight p*P.bestWeight p i ∧
    P.mean (fun p => hi*E p+c*(W p-hi)) ≤ ∑ p, D.weight p*P.bestWeight p i := by
  let s := eligibleTypes i j
  let E (p : Fin 15) := r*(Real.exp τ*(1+indicator s p-τ)-1)
  let I := ∑ p ∈ s, D.weight p
  have hI₀ : 0 ≤ I := sum_nonneg (fun p _ => D.nonneg p)
  have hI : I ≤ c := by
    rw [← D.total]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun p _ _ => D.nonneg p)
  have hsub : P.mean E ≤ I := by
    dsimp only [E]
    rw [P.mean_mul]
    exact D.affine_subset_lower s τ
  have hmin := fixed_pair_minorants hI hI₀ hsub hlo hweight_lo hweight_hi
  have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
  have hIbest : I*P.rivalWeight j ≤ ∑ p, D.weight p*P.bestWeight p i := by
    unfold I
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ s, D.weight p*P.bestWeight p i :=
        sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (P.rival_le_best ((mem_filter.mp hp).2)) (D.nonneg p))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun p _ _ =>
        mul_nonneg (D.nonneg p) (P.bestWeight_nonneg p i))
  dsimp only
  change P.mean (fun p => lo*E p) ≤ _ ∧ P.mean (fun p => hi*E p+c*(W p-hi)) ≤ _
  have h' := mul_le_mul_of_nonneg_left (sub_le_sub_right hW hi) hc
  constructor
  · rw [P.mean_mul, mul_comm lo (P.mean E)]
    exact hmin.1.trans hIbest
  · rw [P.mean_add, P.mean_mul E hi, P.mean_mul (fun z => W z-hi) c, P.mean_sub,P.mean_const,
      mul_comm hi (P.mean E)]
    exact (add_le_add le_rfl h').trans (hmin.2.trans hIbest)

end
end SubadditiveProphet.Budgets.FourRecords
