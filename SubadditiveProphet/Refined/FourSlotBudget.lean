import SubadditiveProphet.Refined.FourDateTransfer
import SubadditiveProphet.Refined.FourFiniteRebate
import SubadditiveProphet.Refined.FourRows
import SubadditiveProphet.Refined.UnanimousBudget

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology Construction Budgets.FourRecords
open Budgets (unanimousDates)

noncomputable section

variable {k q : ℕ}

private theorem pair_from_labels : ∀ a b : Fin 4, a ≠ b →
    ∃ l : Fin 6, fourPairEndpoints l = (a,b) ∨ fourPairEndpoints l = (b,a) := by
  decide +kernel

private theorem pair_endpoints_different : ∀ p : Fin 6,
    (fourPairEndpoints p).1 ≠ (fourPairEndpoints p).2 := by decide +kernel

private theorem pair_third_label : ∀ (j : Fin 4) (p : Fin 6), j ∉ fourPairs p →
    ∃ n : Fin 4, n ≠ j ∧ n ≠ (fourPairEndpoints p).1 ∧ n ≠ (fourPairEndpoints p).2 := by
  decide +kernel

private theorem singleton_has_rivals : ∀ (p : Fin 15) (j : Fin 4),
    (fourEligible p j).card = 3 → ∀ l : Fin 4, l ≠ j →
      fourPartition p l ≠ fourPartition p j := by decide +kernel

private theorem pair_count_symmetric (a b : Construction.Path k q) :
    pairCoincidenceCount a b univ = pairCoincidenceCount b a univ := by
  unfold pairCoincidenceCount
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  exact eq_comm

private theorem pair_overlap_le {hk : 0 < k} {W : Fin 4 → Construction.Path k q} {z : ℝ}
    (hZ : ∀ p : Fin 6, (empiricalProfile hk W).pairOverlap p ≤ z)
    {a b : Fin 4} (h : a ≠ b) :
    (pairCoincidenceCount (W a) (W b) univ : ℝ)/k ≤ z := by
  obtain ⟨p,hp | hp⟩ := pair_from_labels a b h
  · simpa only [empirical_pair_frequency,hp] using hZ p
  · simpa only [empirical_pair_frequency,hp,pair_count_symmetric (W b) (W a)] using hZ p

private theorem every_rival_weight_nonneg {hk : 0 < k} (W : Fin 4 → Construction.Path k q)
    (p : Fin 6) :
    0 ≤ (empiricalProfile hk W).rivalWeight p := by
  have h : pairCoincidenceCount (W (fourPairEndpoints p).1) (W (fourPairEndpoints p).2) univ ≤ k :=
    (card_filter_le ..).trans_eq (by simp)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [Profile.rivalWeight,empirical_pair_frequency]
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    ((div_le_one hk').mpr (Nat.cast_le.mpr h))))

private theorem bestWeight_eq_of_eligible {hk : 0 < k} (W : Fin 4 → Construction.Path k q)
    (i : Fin k) (j : Fin 4) (h : (fourEligible (fourPartitionAt W i) j).Nonempty) :
    ∃ p ∈ fourEligible (fourPartitionAt W i) j,
      (empiricalProfile hk W).bestWeight (fourPartitionAt W i) j = (empiricalProfile hk W).rivalWeight p := by
  rcases (empiricalProfile hk W).bestWeight_cases (fourPartitionAt W i) j with hz | hp
  · obtain ⟨p,hp⟩ := h
    refine ⟨p,hp,?_⟩
    have h := (empiricalProfile hk W).rival_le_best hp
    exact le_antisymm (hz.trans_le (every_rival_weight_nonneg W p)) h
  · exact hp

private theorem triple_prefix_bound (W : Fin 4 → Construction.Path k q)
    (i : Fin k) (j a b : Fin 4) :
    prefixCount (unanimousDates univ W) i ≤
      tripleCoincidenceCount (W j) (W a) (W b) (Iio i) := by
  classical
  apply card_le_card
  intro x hx
  obtain ⟨hE,hx⟩ := mem_filter.mp hx
  have he : ∀ a b, W a x = W b x := by simpa [unanimousDates] using hE
  exact mem_filter.mpr ⟨mem_Iio.mpr hx,he j a,he j b⟩

private theorem prefixCount_le_date (E : Finset (Fin k)) (i : Fin k) :
    prefixCount E i ≤ i.val := by
  have h := card_le_card (show E.filter (· < i) ⊆ Iio i from fun _ hx => mem_Iio.mpr (mem_filter.mp hx).2)
  simpa only [prefixCount,Fin.card_Iio] using h

private theorem prefix_triple_le_pair (W : Fin 4 → Construction.Path k q)
    (i : Fin k) (j a b : Fin 4) :
    tripleCoincidenceCount (W j) (W a) (W b) (Iio i) ≤ pairCoincidenceCount (W a) (W b) univ := by
  apply card_le_card
  intro x hx
  have he := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,he.1.symm.trans he.2⟩

private theorem singleton_eligible (W : Fin 4 → Construction.Path k q)
    (i : Fin k) (j : Fin 4) (h : (fourEligible (fourPartitionAt W i) j).card = 3) :
    (fourEligible (fourPartitionAt W i) j).Nonempty :=
  card_pos.mp (by omega)

private theorem best_zero_when_none {P : Profile} {p : Fin 15} {j : Fin 4}
    (h : ¬ (fourEligible p j).Nonempty) : P.bestWeight p j = 0 := by
  unfold Profile.bestWeight
  have h' : fourEligible p j = ∅ := not_nonempty_iff_eq_empty.mp h
  simp [h']

private theorem thirdRate_le_one (z : ℝ) (b : Fin 16) : thirdRate z b ≤ 1 := by
  have hJ : thirdMass z ≤ 1 := pow_le_one₀ (le_max_left _ _) (max_le zero_le_one
    (sub_le_self _ (Real.exp_pos _).le))
  unfold thirdRate
  split_ifs
  · have hE : earlySurvival ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [window])
    exact mul_le_one₀ hE (le_min (sq_nonneg _) (by positivity)) ((min_le_left ..).trans hJ)
  · dsimp only
    have hE : Real.exp (-((b.val+1:ℝ)/16)) ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity))
    exact mul_le_one₀ hE (le_min (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 29/1000).trans (le_max_left _ _)))
      ((min_le_left ..).trans hJ)

def fourSlotBase (W : Fin 4 → Construction.Path k q) (i : Fin k) : ℝ :=
  if i ∈ unanimousDates univ W then 0
    else (Schedule.overlapBasicRebate i (prefixCount (unanimousDates univ W) i):ℝ)

def fourSlotThird (W : Fin 4 → Construction.Path k q) (z : ℝ) (j : Fin 4) (i : Fin k) : ℝ :=
  if (fourEligible (fourPartitionAt W i) j).card = 3 then
    r^3 * ∑ b : Fin 16, stageBinWeight b i * thirdRate z b
  else 0

private theorem fourSlotThird_le (W : Fin 4 → Construction.Path k q) (z : ℝ) (j : Fin 4) (i : Fin k) :
    fourSlotThird W z j i ≤ r^3/(k:ℝ) := by
  unfold fourSlotThird
  split_ifs
  · rw [div_eq_mul_inv,← one_div (k:ℝ),← sum_stageBinWeight_col i]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.exp_pos _).le _)
    exact sum_le_sum fun b _ => mul_le_of_le_one_right (stageBinWeight_nonneg b i) (thirdRate_le_one z b)
  · unfold r
    positivity

private theorem slot_base_lower {W : Fin 4 → Construction.Path k q} (i : Fin k) (j : Fin 4)
    (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8) :
    fourSlotBase W i-12/(k:ℝ) ≤ (bestBasicRebate univ W j i:ℝ) := by
  unfold fourSlotBase
  split_ifs with h
  · have h' : (0:ℝ) ≤ (bestBasicRebate univ W j i:ℝ) := by
      exact_mod_cast bestBasicRebate_ge_zero univ W j i
    exact le_trans (by linarith only [show 0 ≤ (12:ℝ)/k by positivity]) h'
  · have h' := (Rat.cast_le (K := ℝ)).mpr (best_basic_ge_overlap hk hr univ W j (mem_univ _) i h)
    push_cast at h'
    exact h'

def fourSlotPair (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (j : Fin 4) (i : Fin k) : ℝ :=
  r^3*weightedCell k i.val*(empiricalProfile hk W).bestWeight (fourPartitionAt W i) j

def boundaryCharge (k : ℕ) (i : Fin k) : ℝ :=
  if i ∈ boundaryStages k then r^3*(earlyPremiumFactor+1)/(k:ℝ) else 0

/-- Uniform stage comparison for an actual four-record inventory. Each
crossing cell can be charged its entire pair and singleton premium. -/
theorem uniform_four_slot_budget_lower :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (W : Fin 4 → Construction.Path k q)
        (z : ℝ), (∀ p : Fin 6, (empiricalProfile hk W).pairOverlap p ≤ z) →
        ∀ (j : Fin 4) (i : Fin k),
          fourSlotBase W i/(k:ℝ)+fourSlotPair hk W j i+fourSlotThird W z j i -
            (err k/(k:ℝ)+boundaryCharge k i) ≤ (bestBasicRebate univ W j i:ℝ)/(k:ℝ) := by
  obtain ⟨err,hErr,hSlot⟩ := uniform_four_slot_rebate_lower
  have hRlt : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨err,hErr,?_⟩
  filter_upwards [hSlot,eventually_ge_atTop 2,SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hRlt]
    with k hSlot hk₂ hr' hk q W z hZ j i
  classical
  let P := empiricalProfile hk W
  let p := fourPartitionAt W i
  let E := unanimousDates univ W
  let w := P.bestWeight p j
  let s := stageStart i
  let F := fourPremiumFactor (decide (Schedule.early i))
  let d := prefixCount E i
  let M : ℝ := bestBasicRebate univ W j i
  let base := fourSlotBase W i
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hr : SubadditiveProphet.Schedule.r k ≤ 3/8 := Rat.cast_le.mp hr'.le
  have hr₃ : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  have hw : 0 ≤ w ∧ w ≤ 1 := ⟨P.bestWeight_nonneg p j,P.bestWeight_le_one p j⟩
  have hBase := slot_base_lower i j (show 1 < k by omega) hr (W := W)
  have hBase' := div_le_div_of_nonneg_right
    (hBase.trans' (sub_le_sub_left hSlot.1 _)) hkR.le
  change (base-err k)/(k:ℝ) ≤ M/(k:ℝ) at hBase'
  rw [sub_div] at hBase'
  by_cases hBad : i ∈ boundaryStages k
  · have hPair : fourSlotPair hk W j i ≤ r^3*earlyPremiumFactor/k := by
      change r^3*weightedCell k i.val*w ≤ _
      have h₁ := mul_le_of_le_one_right (mul_nonneg hr₃ (weightedCell_nonneg k i.val)) hw.2
      have h₂ := mul_le_mul_of_nonneg_left (weightedCell_uniform i) hr₃
      rw [← mul_div_assoc] at h₂
      exact h₁.trans h₂
    have hThird := fourSlotThird_le W z j i
    rw [boundaryCharge,if_pos hBad]
    change base/k+fourSlotPair hk W j i+fourSlotThird W z j i-(err k/k+r^3*(earlyPremiumFactor+1)/k) ≤ M/k
    linarith only [hBase',hPair,hThird,show r^3*(earlyPremiumFactor+1)/(k:ℝ) =
      r^3*earlyPremiumFactor/k+r^3/k by ring]
  rw [boundaryCharge,if_neg hBad,add_zero]
  by_cases hNo : ¬ (fourEligible p j).Nonempty
  · have hw₀ : w = 0 := best_zero_when_none hNo
    have hSingleton : ¬ (fourEligible p j).card = 3 := fun h => hNo (singleton_eligible W i j h)
    unfold fourSlotThird
    rw [if_neg hSingleton]
    change base/k+r^3*weightedCell k i.val*w+0-err k/k ≤ M/k
    rwa [hw₀,mul_zero,add_zero,add_zero]
  obtain ⟨a,ha,hew⟩ := bestWeight_eq_of_eligible (hk := hk) W i j (not_not.mp hNo)
  let l := (fourPairEndpoints a).1
  let m := (fourPairEndpoints a).2
  let σ : ℝ := (pairCoincidenceCount (W l) (W m) univ:ℝ)/k
  have hEl := (fourEligible_at W i j a).mp ha
  have hlmem : l ∈ fourPairs a := by rw [fourPairs_eq_endpoints]; simp [l]
  have hmmem : m ∈ fourPairs a := by rw [fourPairs_eq_endpoints]; simp [m]
  have hlj := hEl.2 l hlmem
  have hmj := hEl.2 m hmmem
  have hid : i ∉ E := by
    intro h
    have hU : ∀ a b, W a i = W b i := by simpa [E,unanimousDates] using h
    exact hlj (hU l j)
  have hBaseEq : base = (Schedule.overlapBasicRebate i d:ℝ) := if_neg hid
  have hW : w = 1-r*Real.exp σ := by
    calc
      w = P.rivalWeight a := hew
      _ = 1-r*Real.exp σ := by
        unfold Profile.rivalWeight P
        rw [empirical_pair_frequency]
        change 1-Real.exp (σ-1) = 1-r*Real.exp σ
        rw [show σ-1 = -1+σ by ring,Real.exp_add,r]
  have hB := hSlot.2 q (Fin 4) univ W j l m i d (mem_univ _) (mem_univ _) hlj hmj
    (prefixCount_le_date E i) (triple_prefix_bound W i j l m)
  let N := base+r^3*F*Real.exp (-s)*w
  have h₂ : N-err k ≤ M := by
    simpa only [N,hBaseEq,hW,F,s,stageStart,σ,M] using hB.1
  have hPair : fourSlotPair hk W j i ≤ (r^3*F*Real.exp (-s)*w)/k := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weightedCell_le_slot i hBad) hr₃) hw.1
    exact hh.trans_eq (by dsimp [F,s]; ring)
  by_cases hSing : (fourEligible p j).card = 3
  · obtain ⟨n,hnj,hnl,hnm⟩ := pair_third_label j a hEl.1
    have hnj' : W n i ≠ W j i := by
      intro h
      exact singleton_has_rivals p j hSing n hnj ((fourPartitionIndex_spec _ n j).mpr h)
    have hLz : (d:ℝ)/k ≤ z :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ((triple_prefix_bound W i j l m).trans
        (prefix_triple_le_pair W i j l m))) hkR.le).trans (pair_overlap_le hZ (pair_endpoints_different a))
    have hn₁ : l ≠ j := fun h => hlj (congrArg (fun x => W x i) h)
    have hn₂ : m ≠ j := fun h => hmj (congrArg (fun x => W x i) h)
    have this (bin : Fin 16) :
        stageBinWeight bin i*(N+r^3*thirdRate z bin-err k) ≤ stageBinWeight bin i*M := by
      rcases (stageBinWeight_nonneg bin i).eq_or_lt with h | h
      · rw [← h,zero_mul,zero_mul]
      · obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := stage_good_bin hBad h
        have h' := hB.2 n z bin (mem_univ _) hnj' hLz (pair_overlap_le hZ hn₁)
          (pair_overlap_le hZ hn₂) (pair_overlap_le hZ hnl.symm) (pair_overlap_le hZ hnm.symm)
          hc₁ hc₂ hc₃ hc₄
        have hh : N+r^3*thirdRate z bin-err k ≤ M := by
          simpa only [N,hBaseEq,hW,F,s,stageStart,σ,M] using h'
        exact mul_le_mul_of_nonneg_left hh h.le
    have hSum := sum_le_sum fun b (_ : b ∈ (univ : Finset (Fin 16))) => this b
    have hF : (∑ b : Fin 16, stageBinWeight b i*(N+r^3*thirdRate z b-err k)) =
        N/k+fourSlotThird W z j i-err k/k := by
      unfold fourSlotThird
      rw [if_pos hSing]
      simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,
        show (fun b : Fin 16 => stageBinWeight b i*(r^3*thirdRate z b)) =
          (fun b => r^3*(stageBinWeight b i*thirdRate z b)) from funext fun b => by ring,
        ← mul_sum,sum_stageBinWeight_col]
      ring
    rw [hF,← sum_mul,sum_stageBinWeight_col] at hSum
    change base/k+fourSlotPair hk W j i+fourSlotThird W z j i-err k/k ≤ M/k
    unfold N at hSum
    rw [add_div] at hSum
    linarith only [hSum,hPair,show (1/(k:ℝ))*M=M/k by ring]
  · rw [fourSlotThird,if_neg hSing]
    have h := div_le_div_of_nonneg_right h₂ hkR.le
    unfold N at h
    rw [sub_div,add_div] at h
    change base/k+fourSlotPair hk W j i+0-err k/k ≤ M/k
    linarith only [h,hPair]

end
end SubadditiveProphet.Refined
