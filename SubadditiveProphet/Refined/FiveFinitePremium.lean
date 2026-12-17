import SubadditiveProphet.Refined.FiveSlotRebate
import SubadditiveProphet.Refined.FiveChecker

namespace SubadditiveProphet.Refined.Five
open Finset Filter Topology CommonPartition Budgets
noncomputable section
variable {k q : ℕ} {ι : Type}

/-- Aggregate the two premium terms on the exact finite rebate budget. -/
theorem uniform_premium_sum_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, 16 ∣ k → ∀ (q : ℕ) (ι : Type) (J : Finset ι) (W : ι → Construction.Path k q)
      (a b : ι), J.card = 5 → (a,b) ∈ J.offDiag →
      let S := fiveOutside J a b
      let t := (pairDates W a b).card
      ∀ M : ℕ, M ≤ t →
        (∀ p ∈ J.offDiag, (pairDates W p.1 p.2).card ≤ t) →
        (∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ M) →
        let E := unanimousDates J W
        let x := (E.card:ℝ)/k
        let z := ((fourOneDates J W).card:ℝ)/k
        5*(unanimousBase x-(baseOpening-c)) + extraPremium x z ((t:ℝ)/k) ((M:ℝ)/k)-e k ≤
          ∑ j ∈ J, (averageBasicRebate J W j:ℝ) := by
  classical
  obtain ⟨e,he,hE⟩ := uniform_slot_premium_lower
  obtain ⟨d,hd,hD⟩ := unanimous_average_uniform
  let err (k : ℕ) := 5*(e k+d k)
  refine ⟨err,by simpa [err] using (he.add hd).const_mul (5:ℝ),?_⟩
  filter_upwards [hE,hD,eventually_ge_atTop 1] with k hE hD hk hK q ι J W a b hJ hp
  dsimp only
  intro M hM ht hm
  let S := fiveOutside J a b
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let t := (pairDates W a b).card
  let x : ℝ := (E.card:ℝ)/k
  let z : ℝ := (Z.card:ℝ)/k
  let s : ℝ := (t:ℝ)/k
  let m : ℝ := (M:ℝ)/k
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hms : m ≤ s := div_le_div_of_nonneg_right (by exact_mod_cast hM) hk₀.le
  have hs : s ≤ 1 := (div_le_one hk₀).mpr (by exact_mod_cast (show t ≤ k by simpa [t] using card_le_univ (pairDates W a b)))
  have ht' (p : ι × ι) (hp : p ∈ J.offDiag) : ((pairDates W p.1 p.2).card:ℝ)/k ≤ s :=
    div_le_div_of_nonneg_right (by exact_mod_cast ht p hp) hk₀.le
  have hm' (p : ι × ι) (hp : p ∈ S.offDiag) : ((pairDates W p.1 p.2).card:ℝ)/k ≤ m :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm p hp) hk₀.le
  have hWe := mul_le_mul_of_nonneg_left (eligible_weight_lower hk J W hJ) (mainRate_nonneg hs)
  have hWi := mul_le_mul_of_nonneg_left (improved_weight_lower hk J W hJ hp M hm) (bonusRate_nonneg hms)
  have hB : unanimousBase x-(baseOpening-c)-d k ≤ ∑ i, baseAt J W i/(k:ℝ) := by
    have h := hD E
    rw [← sum_div]
    have h' : (∑ i, baseAt J W i) = ∑ i ∈ univ \ E, (Schedule.overlapBasicRebate i (prefixCount E i):ℝ) := by
      rw [show (univ : Finset (Fin k)) \ E = univ.filter (fun i => i ∉ E) from by ext; simp,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i∈E <;> simp [baseAt,E,hi]
    rw [h',← Rat.cast_sum]
    exact h
  have hSlots := hE hK q ι J S W s m (fiveOutside_subset J a b) hms hs ht' hm'
  have hSlot (j : ι) (hj : j ∈ J) :
      (∑ i, baseAt J W i/(k:ℝ))+mainRate s*(∑ i, eligibleWeight J W j i)+
      bonusRate s m*(∑ i, improvedWeight S W j i)-e k ≤ (averageBasicRebate J W j:ℝ) := by
    have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hSlots j hj i)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    rw [show (k:ℝ)*(e k/(k:ℝ)) = e k by field_simp] at h
    simpa only [averageBasicRebate,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,sum_div] using h
  have hTotal := sum_le_sum (s := J) hSlot
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hJ,Nat.cast_ofNat,← mul_sum] at hTotal
  change 5*(unanimousBase x-(baseOpening-c))+extraPremium x z s m-err k ≤ _
  rw [extraPremium_eq]
  unfold err
  linarith only [hTotal,hB,hWe,hWi]

end
end SubadditiveProphet.Refined.Five
