import SubadditiveProphet.Construction.OverlapProfile
import SubadditiveProphet.Budgets.Recurrence

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} {k q : ℕ}

/-- All records hit at least one of their tests. -/
def jointHitGoods (J : Finset ι) (W : ι → Path k q) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∀ j ∈ J, ¬misses (W j) x

theorem jointHitGoods_eq_allHitGoods (J : Finset ι) (R : ι → SalesRecord k q) :
    jointHitGoods J (fun j => (R j).witness) = allHitGoods J R := by
  ext x
  simp only [jointHitGoods,allHitGoods,mem_filter,mem_univ,true_and,
    ← not_mem_opportunities_iff_misses, not_not]

/-- At most one record misses every one of its tests. -/
def nearJointHitGoods (J : Finset ι) (W : ι → Path k q) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => (J.filter fun j => misses (W j) x).card ≤ 1

private theorem prod_indicator {α : Type} (S : Finset α) (P : α → Prop)
    [∀ x, Decidable (P x)] [Decidable (∀ x ∈ S, P x)] :
    (∏ a ∈ S, if P a then (1:ℚ) else 0) = if ∀ a ∈ S, P a then 1 else 0 := by
  classical
  by_cases h : ∀ a ∈ S, P a
  · rw [if_pos h]
    exact prod_eq_one fun a ha => if_pos (h a ha)
  · rw [if_neg h]
    obtain ⟨a,ha,hna⟩ : ∃ a ∈ S, ¬P a := by push Not at h; exact h
    exact prod_eq_zero ha (if_neg hna)

private theorem saleIndicator_jointHit_IE (J : Finset ι) (W : ι → Path k q) (x : Good k q) :
    saleIndicator (jointHitGoods J W) x =
      ∑ S ∈ J.powerset, (-1:ℚ)^S.card * saleIndicator (jointMissGoods S W) x := by
  classical
  let f (j : ι) : ℚ := if misses (W j) x then 1 else 0
  have hProd (S : Finset ι) : (∏ j ∈ S, f j) = saleIndicator (jointMissGoods S W) x := by
    simp only [f, saleIndicator,jointMissGoods,mem_filter,mem_univ,true_and]
    exact prod_indicator S _
  have hHit : saleIndicator (jointHitGoods J W) x = ∏ j ∈ J, (1-f j) := by
    simp only [saleIndicator,jointHitGoods,mem_filter,mem_univ,true_and]
    rw [← prod_indicator J (fun j => ¬misses (W j) x)]
    apply prod_congr rfl
    intro j _
    by_cases hj : misses (W j) x <;> simp [f,hj]
  rw [hHit,prod_sub]
  simp only [prod_const_one,mul_one,hProd]

private theorem expect_saleIndicator (S : Finset (Good k q)) :
    (𝔼 x, saleIndicator S x) = inventoryMass S := by
  simp only [Fintype.expect_eq_sum_div_card,saleIndicator_sum,inventoryMass]

/-- Exact inclusion–exclusion in the finite categorical market. -/
theorem jointHitGoods_IE (J : Finset ι) (W : ι → Path k q) :
    inventoryMass (jointHitGoods J W) =
      ∑ S ∈ J.powerset, (-1:ℚ)^S.card * inventoryMass (jointMissGoods S W) := by
  rw [← expect_saleIndicator]
  simp_rw [saleIndicator_jointHit_IE]
  rw [expect_sum_comm]
  simp only [← mul_expect,expect_saleIndicator]

/-- The finite uniform law of the goods, used in the deletion recurrence. -/
def inventoryLaw (k q : ℕ) (hk : 0 < k) : Law (Good k q) :=
  Law.piLaw fun _ : Column k q => Law.uniform k hk

theorem inventoryLaw_expect_indicator (hk : 0 < k) (S : Finset (Good k q)) :
    (inventoryLaw k q hk).expect (saleIndicator S) = inventoryMass S := by
  rw [inventoryLaw,uniform_columns_expect,expect_saleIndicator]

/-- The record indices marked hit by a good. -/
def inventoryHits (J : Finset ι) (W : ι → Path k q) (x : Good k q) : Finset ι := by
  classical
  exact J.filter fun j => ¬misses (W j) x

theorem wholeHitProbability_inventory (hk : 0 < k) [DecidableEq ι]
    (J S : Finset ι) (W : ι → Path k q) (hS : S ⊆ J) :
    Budgets.wholeHitProbability (inventoryLaw k q hk) (inventoryHits J W) S =
      inventoryMass (jointHitGoods S W) := by
  classical
  rw [← inventoryLaw_expect_indicator hk]
  unfold Budgets.wholeHitProbability
  congr 1
  funext x
  apply if_congr _ rfl rfl
  simp only [jointHitGoods,mem_univ,mem_filter,true_and,Finset.subset_iff]
  simp only [inventoryHits,mem_filter]
  exact ⟨fun hh j hj => (hh hj).2,fun hh j hj => ⟨hS hj,hh j hj⟩⟩

theorem nearWholeHitProbability_inventory (hk : 0 < k) [DecidableEq ι]
    (J : Finset ι) (W : ι → Path k q) :
    Budgets.nearWholeHitProbability (inventoryLaw k q hk) (inventoryHits J W) J =
      inventoryMass (nearJointHitGoods J W) := by
  classical
  rw [← inventoryLaw_expect_indicator hk]
  unfold Budgets.nearWholeHitProbability
  congr 1
  funext x
  apply if_congr _ rfl rfl
  have h : J \ inventoryHits J W x = J.filter (fun j => misses (W j) x) := by
    ext j
    classical
    simp [inventoryHits]
    tauto
  simp [h,nearJointHitGoods]

/-- The probability of at most one missed record recovered from whole-hit
probabilities of the family and of each one-record deletion. -/
theorem nearJointHitGoods_delete (hk : 0 < k) [DecidableEq ι] (J : Finset ι)
    (W : ι → Path k q) (hJ : J.Nonempty) :
    inventoryMass (nearJointHitGoods J W) =
      (∑ j ∈ J, inventoryMass (jointHitGoods (J.erase j) W)) -
        ((J.card-1:ℕ):ℚ) * inventoryMass (jointHitGoods J W) := by
  have h := Budgets.wholeHitProbability_delete (inventoryLaw k q hk) (inventoryHits J W) J hJ
  have he (j) : Budgets.wholeHitProbability (inventoryLaw k q hk) (inventoryHits J W) (J.erase j) =
      inventoryMass (jointHitGoods (J.erase j) W) :=
    wholeHitProbability_inventory hk J (J.erase j) W (erase_subset _ _)
  simp only [he,wholeHitProbability_inventory hk J J W Subset.rfl,
    nearWholeHitProbability_inventory hk J W] at h
  linarith only [h]

private theorem sum_erase_powerset [DecidableEq ι] (J : Finset ι) (f : Finset ι → ℚ) :
    (∑ j ∈ J, ∑ S ∈ (J.erase j).powerset, f S) =
      ∑ S ∈ J.powerset, ((J.card-S.card:ℕ):ℚ) * f S := by
  classical
  have hpow (j : ι) : (J.erase j).powerset = J.powerset.filter (fun S => j ∉ S) := by
    ext S
    simp only [mem_powerset,mem_filter]
    constructor
    · intro h
      exact ⟨h.trans (erase_subset _ _),fun hj => notMem_erase _ _ (h hj)⟩
    · intro h x hx
      exact mem_erase.mpr ⟨fun he => h.2 (he ▸ hx),h.1 hx⟩
  simp only [hpow,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : J.filter (fun j => j∉S) = J \ S := by
    ext j
    simp
  rw [he,card_sdiff_of_subset (mem_powerset.mp hS)]

/-- Exact inclusion–exclusion for at most one missed record. A set of
size s contributes the coefficient (-1)^s (1-s). -/
theorem nearJointHitGoods_IE (hk : 0 < k) [DecidableEq ι] (J : Finset ι)
    (W : ι → Path k q) (hJ : J.Nonempty) :
    inventoryMass (nearJointHitGoods J W) =
      ∑ S ∈ J.powerset, (-1:ℚ)^S.card * (1-(S.card:ℚ)) * inventoryMass (jointMissGoods S W) := by
  let f (S : Finset ι) : ℚ := (-1:ℚ)^S.card * inventoryMass (jointMissGoods S W)
  rw [nearJointHitGoods_delete hk J W hJ]
  simp_rw [jointHitGoods_IE]
  change (∑ j ∈ J, ∑ S ∈ (J.erase j).powerset, f S) -
    ((J.card-1:ℕ):ℚ)*(∑ S ∈ J.powerset, f S) = _
  rw [sum_erase_powerset,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  have hsub : S.card ≤ J.card := card_le_card (mem_powerset.mp hS)
  have hpos : 1 ≤ J.card := card_pos.mpr hJ
  rw [Nat.cast_sub hsub,Nat.cast_sub hpos,Nat.cast_one]
  dsimp [f]
  ring

/-- The exponential all-miss expression on the finite overlap profile. -/
def exponentialMiss (J : Finset ι) (W : ι → Path k q) : ℝ :=
  r^J.card * Real.exp (overlapFrequency J W)

/-- The continuum all-hit polynomial evaluated on the finite overlap profile. -/
def exponentialJointHit (J : Finset ι) (W : ι → Path k q) : ℝ :=
  ∑ S ∈ J.powerset, (-1:ℝ)^S.card * exponentialMiss S W

/-- The continuum near-all-hit polynomial evaluated on the overlap profile. -/
def exponentialNearJointHit (J : Finset ι) (W : ι → Path k q) : ℝ :=
  ∑ S ∈ J.powerset, (-1:ℝ)^S.card * (1-(S.card:ℝ)) * exponentialMiss S W

private theorem weightedMiss_error (J : Finset ι) (W : ι → Path k q) (c : Finset ι → ℝ)
    {D e : ℝ} (hD : 0 ≤ D)
    (hc : ∀ S ⊆ J, |c S| ≤ D)
    (hmiss : ∀ S ⊆ J, |(inventoryMass (jointMissGoods S W) : ℝ)-exponentialMiss S W| ≤ e) :
    |(∑ S ∈ J.powerset, c S * (inventoryMass (jointMissGoods S W) : ℝ)) -
      (∑ S ∈ J.powerset, c S * exponentialMiss S W)| ≤ (2:ℝ)^J.card*D*e := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ J.powerset, |c S * (inventoryMass (jointMissGoods S W) : ℝ) -
        c S * exponentialMiss S W| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ J.powerset, D*e := by
      apply sum_le_sum
      intro S hS
      have h := mem_powerset.mp hS
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hc S h) (hmiss S h) (abs_nonneg _) hD
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem uniform_jointHit_and_near_limit [DecidableEq ι] (B : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (J : Finset ι) (W : ι → Path k q),
        J.Nonempty → J.card ≤ B →
        |(inventoryMass (jointHitGoods J W) : ℝ)-exponentialJointHit J W| ≤ e k ∧
        |(inventoryMass (nearJointHitGoods J W) : ℝ)-exponentialNearJointHit J W| ≤ e k := by
  obtain ⟨e,he,herr⟩ := uniform_jointMiss_limit (ι := ι) B
  let D : ℝ := (B:ℝ)+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let err (k : ℕ) : ℝ := ((2:ℝ)^B*D)*e k
  refine ⟨err,by simpa [err] using he.const_mul ((2:ℝ)^B*D),?_⟩
  filter_upwards [eventually_ge_atTop 1,herr] with k hk hbound q J W hJ hB
  have hmiss (S : Finset ι) (hS : S ⊆ J) :
      |(inventoryMass (jointMissGoods S W) : ℝ)-exponentialMiss S W| ≤ e k :=
    hbound q S W ((card_le_card hS).trans hB)
  have he' : 0 ≤ e k := (abs_nonneg _).trans (hmiss ∅ (empty_subset _))
  have hfinal : (2:ℝ)^J.card*D*e k ≤ err k := by
    apply mul_le_mul_of_nonneg_right _ he'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hB) hD
  have hc₁ (S : Finset ι) : |(-1:ℝ)^S.card| ≤ D := by
    simp [abs_pow,D]
  have hc₂ (S : Finset ι) (hS : S ⊆ J) :
      |(-1:ℝ)^S.card*(1-(S.card:ℝ))| ≤ D := by
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hn : (S.card:ℝ) ≤ (B:ℝ) := by exact_mod_cast (card_le_card hS).trans hB
    have hn' : (0:ℝ) ≤ S.card := by positivity
    dsimp [D]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  constructor
  · rw [jointHitGoods_IE,exponentialJointHit]
    push_cast
    exact (weightedMiss_error J W (fun S => (-1:ℝ)^S.card) hD
      (fun S _ => hc₁ S) hmiss).trans hfinal
  · rw [nearJointHitGoods_IE hk J W hJ,exponentialNearJointHit]
    push_cast
    exact (weightedMiss_error J W (fun S => (-1:ℝ)^S.card*(1-(S.card:ℝ))) hD
      hc₂ hmiss).trans hfinal

end
end SubadditiveProphet.Construction
