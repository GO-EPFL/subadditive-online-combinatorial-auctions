import SubadditiveProphet.Construction.InventoryFiber
import SubadditiveProphet.Construction.SurvivalLimit

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} {k q : ℕ}

/-- Distinct tests over a family of paths, counted separately at each date. -/
def overlapTestCount (J : Finset ι) (W : ι → Path k q) : ℕ :=
  ∑ h : Fin k, (J.image fun j => W j h).card

theorem overlapTestCount_le (J : Finset ι) (W : ι → Path k q) :
    overlapTestCount J W ≤ k*J.card := by
  calc
    _ ≤ ∑ _h : Fin k, J.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

/-- Event that all paths in the specified family miss every test. -/
def jointMissGoods (J : Finset ι) (W : ι → Path k q) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∀ j ∈ J, misses (W j) x

/-- Tested symbols in a categorical column, keeping identical tests only once. -/
def overlapLabels (J : Finset ι) (W : ι → Path k q) (l : Column k q) : Finset (Fin k) :=
  J.biUnion fun j => pathLabels (W j) l

theorem mem_overlapLabels {J : Finset ι} {W : ι → Path k q} {l : Column k q} {h : Fin k} :
    h ∈ overlapLabels J W l ↔ ∃ j ∈ J, W j h = l := by
  rw [overlapLabels,mem_biUnion]
  simp only [mem_pathLabels]

theorem overlapLabels_card_le (J : Finset ι) (W : ι → Path k q) (l : Column k q) :
    (overlapLabels J W l).card ≤ J.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ J, 1 := sum_le_sum fun j _ => pathLabels_card_le_one (W j) l
    _ = _ := by simp

theorem card_overlapLabels_eq_testCount (J : Finset ι) (W : ι → Path k q) :
    Fintype.card (Σ l, overlapLabels J W l) = overlapTestCount J W := by
  classical
  have he (h : Fin k) (l : Column k q) :
      h ∈ overlapLabels J W l ↔ l ∈ J.image (fun j => W j h) :=
    mem_overlapLabels.trans mem_image.symm
  have hcol (l : Column k q) :
      overlapLabels J W l = univ.filter (fun h : Fin k => l ∈ J.image (fun j => W j h)) := by
    ext h
    simpa only [mem_filter,mem_univ,true_and] using he h l
  simp only [Fintype.card_sigma,Fintype.card_coe,overlapTestCount]
  calc
    _ = ∑ l : Column k q, ∑ h : Fin k, if l ∈ J.image (fun j => W j h) then 1 else 0 := by
      simp only [hcol, card_eq_sum_ones, sum_filter]
    _ = ∑ h : Fin k, ∑ l : Column k q, if l ∈ J.image (fun j => W j h) then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro h _
      rw [sum_ite_mem, univ_inter]
      simp

private theorem observed_overlapHits_empty_iff (J : Finset ι) (W : ι → Path k q) (x : Good k q) :
    sigmaHitsEquiv (fun l => observedHits (overlapLabels J W l) (x l)) = ∅ ↔ x ∈ jointMissGoods J W := by
  classical
  change univ.sigma (fun l => observedHits (overlapLabels J W l) (x l)) = ∅ ↔ _
  simp only [eq_empty_iff_forall_notMem,jointMissGoods,mem_filter,mem_univ,true_and]
  constructor
  · intro hempty j hj h hhit
    let a : (Σ l, overlapLabels J W l) := ⟨W j h,⟨h,mem_overlapLabels.mpr ⟨j,hj,rfl⟩⟩⟩
    have ha : a ∈ univ.sigma (fun l => observedHits (overlapLabels J W l) (x l)) := by
      apply mem_sigma.mpr
      exact ⟨mem_univ _,(mem_observedHits _ _ _).mpr hhit.symm⟩
    exact hempty a ha
  · intro hmiss t ht
    obtain ⟨j,hj,heq⟩ := mem_overlapLabels.mp t.2.property
    have hbit := (mem_observedHits _ _ _).mp (mem_sigma.mp ht).2
    exact hmiss j hj t.2.val ((congrArg x heq).trans hbit.symm)

/-- Finite all-miss probability for any path family, with an explicit error
for the replacement of its categorical columns by independent tests. -/
theorem jointMissGoods_approx {k q : ℕ} (hk : 0 < k) (J : Finset ι) (W : ι → Path k q) :
    |inventoryMass (jointMissGoods J W) - (Schedule.w k)^(overlapTestCount J W)| ≤
      (J.card : ℚ)^2/(k:ℚ) := by
  classical
  let A := overlapLabels J W
  let f (t : Finset (Σ l, A l)) : ℚ := if t = ∅ then 1 else 0
  have hf (t) : f t ∈ Set.Icc 0 1 := by
    dsimp only [f]
    split_ifs <;> norm_num
  have hA : ∑ l, (A l).card ≤ k*J.card := by
    have h := card_overlapLabels_eq_testCount J W
    simp only [Fintype.card_sigma,Fintype.card_coe] at h
    exact h.trans_le (overlapTestCount_le J W)
  have herr := (categorical_columns_expect_error hk A f hf).trans
    (columnError_le hk A (overlapLabels_card_le J W) hA)
  have hC : (categoricalColumns hk A).expect f = inventoryMass (jointMissGoods J W) := by
    rw [categoricalColumns,Law.expect_pushforward,uniform_columns_expect]
    have he : (fun x : Good k q =>
        f (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) = saleIndicator (jointMissGoods J W) := by
      funext x
      exact if_congr (observed_overlapHits_empty_iff J W x) rfl rfl
    rw [he,Fintype.expect_eq_sum_div_card,saleIndicator_sum]
    rfl
  have hD (hp : 0 ≤ 1/(k:ℚ)) (hp' : 1/(k:ℚ) ≤ 1) :
      (independentHits (1/(k:ℚ)) hp hp').expect f = (Schedule.w k)^(overlapTestCount J W) := by
    rw [show f = (fun t => if t=∅ then 1 else 0) from rfl, independentHits_expect_empty,
      card_overlapLabels_eq_testCount,Schedule.w]
  rwa [hC,hD] at herr

/-- Mean excess of the nominal number of tests over the number of distinct
tests after merging same-date witnesses. -/
def overlapFrequency (J : Finset ι) (W : ι → Path k q) : ℝ :=
  (J.card : ℝ) - (overlapTestCount J W : ℝ) / k

theorem overlapExponential_eq (J : Finset ι) (W : ι → Path k q) :
    Real.exp (-(overlapTestCount J W : ℝ)/k) =
      r^J.card * Real.exp (overlapFrequency J W) := by
  rw [r, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  unfold overlapFrequency
  ring

/-- Uniform finite-to-continuum error for the all-miss probabilities of
every subfamily of a bounded family of records. -/
theorem uniform_jointMiss_limit (B : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (J : Finset ι) (W : ι → Path k q), J.card ≤ B →
        |(inventoryMass (jointMissGoods J W) : ℝ) -
          r^J.card * Real.exp (overlapFrequency J W)| ≤ e k := by
  obtain ⟨e,he,hE⟩ := Schedule.uniform_survival_limit B
  let err (k : ℕ) := (B:ℝ)^2/k + e k
  refine ⟨err,?_,?_⟩
  · have hinv : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa [err,div_eq_mul_inv] using (hinv.const_mul ((B:ℝ)^2)).add he
  · filter_upwards [eventually_ge_atTop 1,hE] with k hk hsurv q J W hcard
    have hcount : overlapTestCount J W ≤ B*k :=
      (overlapTestCount_le J W).trans (by
        rw [Nat.mul_comm B k]
        exact Nat.mul_le_mul_left k hcard)
    have h1 : |(inventoryMass (jointMissGoods J W) : ℝ) -
        (Schedule.w k : ℝ)^(overlapTestCount J W)| ≤ (J.card:ℝ)^2/k := by
      have h := (Rat.cast_le (K := ℝ)).mpr (jointMissGoods_approx hk J W)
      push_cast at h
      exact h
    have hm : (J.card:ℝ)^2/k ≤ (B:ℝ)^2/k :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) _) (by positivity)
    rw [← overlapExponential_eq]
    apply (abs_sub_le _ _ _).trans
    exact add_le_add (h1.trans hm) (hsurv _ hcount)

end
end SubadditiveProphet.Construction
