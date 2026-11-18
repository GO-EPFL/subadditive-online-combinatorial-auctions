import SubadditiveProphet.Budgets.HarrisFactor
import SubadditiveProphet.Budgets.BaseRebate
import SubadditiveProphet.Construction.OverlapEvents

/-! The high near-hit branch for the actual finite inventory, with an explicit
two-event error for replacing categorical columns by independent tests. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction IndependentTests
noncomputable section

variable {ι : Type} {k q : ℕ}

abbrev Test (J : Finset ι) (W : ι → Construction.Path k q) :=
  Σ l : Column k q, overlapLabels J W l

def slotTest (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J) (i : Fin k) :
    Test J W := ⟨W j i,⟨i,mem_overlapLabels.mpr ⟨j,hj,rfl⟩⟩⟩

theorem slotTest_inj (J : Finset ι) (W : ι → Construction.Path k q) (j : ι)
    (hj : j ∈ J) : Function.Injective (slotTest J W j hj) := by
  intro a b h
  exact congrArg (fun i : Test J W => i.2.val) h

def recordTests (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) : Finset (Test J W) := by
  classical
  exact if hj : j ∈ J then univ.image (slotTest J W j hj) else ∅

theorem card_recordTests (J : Finset ι) (W : ι → Construction.Path k q)
    (j : ι) (hj : j ∈ J) : (recordTests J W j).card = k := by
  simp only [recordTests,dif_pos hj]
  rw [card_image_of_injective _ (slotTest_inj J W j hj),card_univ,Fintype.card_fin]

def commonTests (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J) :
    Finset (Test J W) := (unanimousDates J W).image (slotTest J W j hj)

theorem card_commonTests (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J) :
    (commonTests J W j hj).card = (unanimousDates J W).card :=
  card_image_of_injective _ (slotTest_inj J W j hj)

theorem commonTests_subset (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J)
    (l : ι) (hl : l ∈ J) : commonTests J W j hj ⊆ recordTests J W l := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have he := (mem_filter.mp hi).2 l hl j hj
  have hsame : slotTest J W l hl i = slotTest J W j hj i := Sigma.subtype_ext he rfl
  simp only [recordTests,dif_pos hl]
  exact mem_image.mpr ⟨i,mem_univ _,hsame⟩

private def observedTests (J : Finset ι) (W : ι → Construction.Path k q) (x : Good k q) :
    Finset (Test J W) :=
  sigmaHitsEquiv (fun l => observedHits (overlapLabels J W l) (x l))

private theorem slotTest_observed (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J)
    (i : Fin k) (x : Good k q) :
    slotTest J W j hj i ∈ observedTests J W x ↔ x (W j i) = i := by
  change slotTest J W j hj i ∈ univ.sigma (fun l => observedHits (overlapLabels J W l) (x l)) ↔ _
  simp only [slotTest,mem_sigma,mem_observedHits,mem_univ,true_and,eq_comm]

private theorem disjoint_observed_iff (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J)
    (x : Good k q) : Disjoint (observedTests J W x) (recordTests J W j) ↔ misses (W j) x := by
  constructor
  · intro h i hi
    have hx := (slotTest_observed J W j hj i x).2 hi
    have hT : slotTest J W j hj i ∈ recordTests J W j := by
      simp only [recordTests,dif_pos hj]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    exact disjoint_left.mp h hx hT
  · intro h
    apply disjoint_left.mpr
    intro t ht hT
    simp only [recordTests,dif_pos hj] at hT
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    exact h i ((slotTest_observed J W j hj i x).1 ht)

private theorem testHits_eq_inventory (J : Finset ι) (W : ι → Construction.Path k q) (x : Good k q) :
    testHits J (recordTests J W) (observedTests J W x) = inventoryHits J W x := by
  classical
  ext j
  by_cases hj : j ∈ J
  · simp only [testHits,inventoryHits,mem_filter,hj,true_and,disjoint_observed_iff J W j hj x]
  · simp [testHits,inventoryHits,hj]

theorem tested_expect_comparison (hk : 0 < k) (J : Finset ι)
    (W : ι → Construction.Path k q) (f : Finset ι → ℚ) (hf : ∀ Z, f Z ∈ Set.Icc 0 1) :
    let D : Law (Finset (Test J W)) := independentHits (1/(k:ℚ)) (by positivity)
      (div_le_self (by norm_num) (by exact_mod_cast hk))
    |(inventoryLaw k q hk).expect (fun x => f (inventoryHits J W x)) -
      D.expect (fun Z => f (testHits J (recordTests J W) Z))| ≤ (J.card:ℚ)^2/(k:ℚ) := by
  classical
  let A := overlapLabels J W
  let g (Z : Finset (Test J W)) := f (testHits J (recordTests J W) Z)
  have hA : ∑ l, (A l).card ≤ k*J.card := by
    have h := card_overlapLabels_eq_testCount J W
    simp only [Fintype.card_sigma,Fintype.card_coe] at h
    exact h.trans_le (overlapTestCount_le J W)
  have h := (categorical_columns_expect_error hk A g (fun Z => hf _)).trans
    (columnError_le hk A (overlapLabels_card_le J W) hA)
  have hEq : (categoricalColumns hk A).expect g =
      (inventoryLaw k q hk).expect (fun x => f (inventoryHits J W x)) := by
    rw [categoricalColumns,Law.expect_pushforward,inventoryLaw]
    congr 1
    funext x
    exact congrArg f (testHits_eq_inventory J W x)
  rwa [hEq] at h

/-- A high near-hit probability in the finite inventory implies the same
all-hit estimate as the independent test model, minus the two categorical
comparison errors. -/
theorem actual_harris_of_near {k q : ℕ} (hk : 1 < k) (J : Finset ι)
    (hJ : J.Nonempty) (W : ι → Construction.Path k q) (threshold : ℝ)
    (hNear : threshold ≤ (inventoryMass (nearJointHitGoods J W) : ℝ)) :
    let u : ℝ := (Schedule.w k : ℝ)^(unanimousDates J W).card
    let r₀ : ℝ := Schedule.r k
    let t : ℝ := J.card
    let tv : ℝ := t^2/k
    1-u+(u-r₀)/(u+(t-1)*r₀)*(threshold-tv-1+u)-tv ≤
      (inventoryMass (jointHitGoods J W) : ℝ) := by
  classical
  let p : ℚ := 1/(k:ℚ)
  have hp : 0 ≤ p := by positivity
  have hp' : p < 1 := by
    exact (div_lt_one (by positivity)).2 (by exact_mod_cast hk)
  let D : Law (Finset (Test J W)) := independentHits p hp hp'.le
  let H := testHits J (recordTests J W)
  let tv : ℝ := (J.card:ℝ)^2/k
  let u : ℝ := (Schedule.w k:ℝ)^(unanimousDates J W).card
  let r₀ : ℝ := Schedule.r k
  let t : ℝ := J.card
  have hk' : 0 < k := by omega
  have prob_bounds (f : Prop) [Decidable f] : (if f then (1:ℚ) else 0) ∈ Set.Icc 0 1 := by
    split_ifs <;> norm_num
  have nearCmp := tested_expect_comparison hk' J W (fun Z => if (J \ Z).card ≤ 1 then 1 else 0)
    (fun Z => prob_bounds _)
  have allCmp := tested_expect_comparison hk' J W (fun Z => if J ⊆ Z then 1 else 0)
    (fun Z => prob_bounds _)
  change |nearWholeHitProbability (inventoryLaw k q hk') (inventoryHits J W) J -
      nearWholeHitProbability D H J| ≤ _ at nearCmp
  change |wholeHitProbability (inventoryLaw k q hk') (inventoryHits J W) J -
      wholeHitProbability D H J| ≤ _ at allCmp
  rw [nearWholeHitProbability_inventory] at nearCmp
  rw [wholeHitProbability_inventory hk' J J W Subset.rfl] at allCmp
  have hN := (Rat.cast_le (K := ℝ)).2 nearCmp
  have hA := (Rat.cast_le (K := ℝ)).2 allCmp
  push_cast at hN hA
  have hN' : threshold-tv ≤ (nearWholeHitProbability D H J : ℝ) := by
    unfold tv
    linarith only [hNear,(abs_le.mp hN).2]
  have hJ' := hJ
  obtain ⟨j,hj⟩ := hJ
  let C := commonTests J W j hj
  have h := independent_harris_of_near hp hp' J hJ' (recordTests J W) C k
    (card_recordTests J W) (commonTests_subset J W j hj) (threshold-tv) hN'
  have hU : (1-(p:ℝ))^C.card=u := by
    simp only [C,card_commonTests,u,p,Schedule.w,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  have hR : (1-(p:ℝ))^k=r₀ := by
    simp only [r₀,p,Schedule.r,Schedule.w,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  rw [hU,hR] at h
  change 1-u+(u-r₀)/(u+(t-1)*r₀)*(threshold-tv-1+u)-tv ≤ _
  unfold tv at *
  linarith only [h,(abs_le.mp hA).1]

end
end SubadditiveProphet.Budgets
