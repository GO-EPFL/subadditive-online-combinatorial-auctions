import SubadditiveProphet.Refined.FourSlotBudget
import SubadditiveProphet.Budgets.FourCertificate

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology Construction Budgets.FourRecords Budgets.Interval
open Budgets (unanimousDates deletionBudget)

noncomputable section

variable {k q : ℕ}

private theorem sum_by_profile {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (t : α → β) (w : α → ℝ) (f : β → ℝ) :
    (∑ p, (∑ i ∈ univ.filter (fun i => t i = p), w i)*f p) = ∑ i, w i*f (t i) := by
  simp only [sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

private theorem sum_pair_rebates (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    (∑ j, ∑ i, fourSlotPair hk W j i) = refinedPremium (empiricalRefinedWeightedDates hk W) := by
  let P := empiricalProfile hk W
  let w (p : Fin 15) := (empiricalRefinedWeightedDates hk W).weight p
  have hpart (j : Fin 4) : (∑ i : Fin k, weightedCell k i.val*P.bestWeight (fourPartitionAt W i) j) =
      ∑ p, w p*P.bestWeight p j :=
    (sum_by_profile (fourPartitionAt W) (fun i => weightedCell k i.val)
      (fun p => P.bestWeight p j)).symm
  calc
    _ = r^3 * ∑ j : Fin 4, ∑ i : Fin k,
          weightedCell k i.val*P.bestWeight (fourPartitionAt W i) j := by
      simp only [fourSlotPair,P,mul_sum,mul_assoc]
    _ = r^3 * ∑ j : Fin 4, ∑ p, w p*P.bestWeight p j := by simp only [hpart]
    _ = _ := by
      unfold refinedPremium
      change r^3*(∑ j : Fin 4, ∑ p, w p*P.bestWeight p j) = r^3*∑ p, w p*∑ j, P.bestWeight p j
      rw [sum_comm]
      simp only [mul_sum]

private theorem sum_singleton_rebates (hk : 0 < k) (W : Fin 4 → Construction.Path k q) (z : ℝ) :
    (∑ j, ∑ i, fourSlotThird W z j i) = singletonPremium (empiricalBinnedDates hk W) (thirdRate z) := by
  let n (i : Fin k) : ℝ := singletonCount (fourPartitionAt W i)
  let v (i : Fin k) (b : Fin 16) := stageBinWeight b i*thirdRate z b
  have hA (i : Fin k) : (∑ j : Fin 4, fourSlotThird W z j i) = r^3*(∑ b, v i b)*n i := by
    unfold fourSlotThird n singletonCount
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold v
    ring
  have hB (i : Fin k) : r^3*(∑ b, v i b)*n i = r^3*(∑ b, v i b*n i) := by
    rw [mul_assoc,sum_mul]
  calc
    _ = ∑ i : Fin k, ∑ j : Fin 4, fourSlotThird W z j i := sum_comm
    _ = r^3*∑ i : Fin k, ∑ b, v i b*n i := by
      simp only [hA,hB]
      rw [mul_sum]
    _ = r^3*∑ b : Fin 16, ∑ i : Fin k, v i b*n i := by rw [sum_comm]
    _ = _ := by
      unfold singletonPremium
      congr 1
      apply sum_congr rfl
      intro b _
      calc
        _ = ∑ p : Fin 15, ((empiricalBinnedDates hk W).weight b p)*
              (thirdRate z b*singletonCount p) := by
          unfold v n
          simp_rw [mul_assoc]
          exact (sum_by_profile (fourPartitionAt W) (fun i => stageBinWeight b i)
            (fun p => thirdRate z b*singletonCount p)).symm
        _ = _ := by simp only [mul_assoc]

private theorem empirical_unanimous_freq (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    (empiricalProfile hk W).unanimous = ((unanimousDates univ W).card:ℝ)/k := by
  unfold Profile.unanimous Profile.mean empiricalProfile
  rw [fourUnanimous_mean]
  have h : (univ.filter fun i : Fin k => ∀ j, W j i = W 0 i) = unanimousDates univ W := by
    ext i
    simp [unanimousDates]
    exact ⟨fun h a b => (h a).trans (h b).symm,fun h j => h j 0⟩
  rw [h]

private theorem sum_base_rebates (W : Fin 4 → Construction.Path k q) :
    (∑ i, fourSlotBase W i/(k:ℝ)) =
      ((∑ i ∈ univ \ unanimousDates univ W,
        Schedule.overlapBasicRebate i (prefixCount (unanimousDates univ W) i) : ℚ):ℝ)/k := by
  rw [← sum_div]
  push_cast
  rw [show (univ \ unanimousDates univ W) = univ.filter (fun i => i ∉ unanimousDates univ W) from by ext; simp]
  rw [sum_filter]
  apply congrArg (fun a : ℝ => a/k)
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ unanimousDates univ W <;> simp [fourSlotBase,h]

private theorem boundary_charge_sum :
    (∑ i : Fin k, boundaryCharge k i) ≤ 16*r^3*(earlyPremiumFactor+1)/(k:ℝ) := by
  classical
  unfold boundaryCharge
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [show (univ.filter fun i : Fin k => i ∈ boundaryStages k) = boundaryStages k by ext i; simp]
  have hN := (Nat.cast_le (α := ℝ)).mpr (boundaryStages_card k)
  have hA : 0 ≤ r^3*(earlyPremiumFactor+1)/(k:ℝ) :=
    div_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (add_nonneg (zero_le_one.trans earlyPremiumFactor_ge_one) zero_le_one)) (Nat.cast_nonneg _)
  calc
    _ ≤ (16:ℝ)*(r^3*(earlyPremiumFactor+1)/(k:ℝ)) := mul_le_mul_of_nonneg_right hN hA
    _ = _ := by ring

private theorem four_average_budget_lower {hk : 0 < k} (W : Fin 4 → Construction.Path k q) (z err : ℝ)
    (hSlot : ∀ (j : Fin 4) (i : Fin k),
      fourSlotBase W i/(k:ℝ)+fourSlotPair hk W j i+fourSlotThird W z j i -
        (err/(k:ℝ)+boundaryCharge k i) ≤ (bestBasicRebate univ W j i:ℝ)/(k:ℝ)) :
    4*(∑ i : Fin k, fourSlotBase W i/(k:ℝ))+
      refinedPremium (empiricalRefinedWeightedDates hk W)+
      singletonPremium (empiricalBinnedDates hk W) (thirdRate z)-
      4*(err+16*r^3*(earlyPremiumFactor+1)/(k:ℝ)) ≤ ∑ j : Fin 4, (averageBasicRebate univ W j:ℝ) := by
  have h := sum_le_sum (s := (univ : Finset (Fin 4))) fun (j : Fin 4) _ =>
    sum_le_sum (s := (univ : Finset (Fin k))) fun (i : Fin k) _ => hSlot j i
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_ofNat,sum_pair_rebates] at h
  rw [sum_singleton_rebates hk W z] at h
  have hkR : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [show (k:ℝ)*(err/(k:ℝ)) = err by field_simp] at h
  simp only [averageBasicRebate,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,sum_div]
  have hB := (boundary_charge_sum (k := k))
  linarith only [h,hB]

/-- The continuum budget used by the four-record certificate is a lower
bound on the finite column-only budget, up to a uniform vanishing error. -/
theorem uniform_four_budget_transfer :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (W : Fin 4 → Construction.Path k q)
        (z : ℝ), (∀ p : Fin 6, (empiricalProfile hk W).pairOverlap p ≤ z) →
        let P := empiricalProfile hk W
        baseCover+refinedBaseFour P+refinedPremium (empiricalRefinedWeightedDates hk W)+
            singletonPremium (empiricalBinnedDates hk W) (thirdRate z)-err k ≤
          (basicBudget hk univ W univ:ℝ) := by
  obtain ⟨e,hE,hSlot⟩ := uniform_four_slot_budget_lower
  obtain ⟨a,hA,hBase⟩ := unanimous_average_uniform
  obtain ⟨d,hD,hHit⟩ := uniform_jointHit_and_near_limit (ι := Fin 4) 4
  let F (k : ℕ) := (baseOpeningOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ)
  let const := baseOpening-c
  let C := 16*r^3*(earlyPremiumFactor+1)
  let err (k : ℕ) := 4*(e k+C/(k:ℝ)+a k+|F k-const|)+d k
  have ho : Tendsto (fun k => (baseOpeningOnGrid k:ℝ)) atTop (𝓝 baseOpening) := by
    simpa [baseOpeningOnGrid,opening,cast_finiteCredit] using openingOnGrid_tendsto.sub_const complementaryCredit
  have hc : Tendsto (fun k => (SubadditiveProphet.Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [SubadditiveProphet.Schedule.c,c] using SubadditiveProphet.Schedule.tendsto_r.const_sub (1:ℝ)
  have ht : Tendsto (fun k : ℕ => C/(k:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  have hF : Tendsto F atTop (𝓝 const) := ho.sub hc
  refine ⟨err,by simpa [err] using (((hE.add ht).add hA).add (hF.sub_const const).abs).const_mul 4 |>.add hD,?_⟩
  filter_upwards [hSlot,hBase,hHit] with k hSlot hBase hHit hk q W z hZ
  let P := empiricalProfile hk W
  let E := unanimousDates univ W
  have H := four_average_budget_lower W z (e k) (hSlot hk q W z hZ)
  have HBase := hBase E
  rw [← sum_base_rebates W,← empirical_unanimous_freq hk W] at HBase
  have heq : unanimousBase P.unanimous = recordBase P.unanimous := by
    unfold unanimousBase recordBase unanimousSlope
    ring
  rw [heq] at HBase
  have HHit := (abs_le.mp (hHit q univ W univ_nonempty (by simp)).1).1
  rw [← empirical_allHit hk] at HHit
  change -d k ≤ (inventoryMass (jointHitGoods univ W):ℝ)-P.allHit at HHit
  have HF := neg_abs_le (F k-const)
  dsimp only
  unfold basicBudget deletionBudget
  rw [wholeHitProbability_inventory hk univ univ W Subset.rfl]
  push_cast
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat]
  change baseCover+refinedBaseFour P+refinedPremium (empiricalRefinedWeightedDates hk W)+
    singletonPremium (empiricalBinnedDates hk W) (thirdRate z)-err k ≤
      4*F k+(inventoryMass (jointHitGoods univ W):ℝ)+∑ j : Fin 4, (averageBasicRebate univ W j:ℝ)
  unfold refinedBaseFour err const C at *
  linarith only [H,HBase,HHit,HF]

/-- A checked four-record tree upgrades the finite lower estimate to the
four-record budget bound, after the opening and mesh errors. -/
theorem uniform_ordered_four_budget_lower (T : BoxTree 11 RefinedCertificate)
    (hCert : ∀ R C, (R,C) ∈ T.leaves Verification.fourRecordRoot → C.Valid R) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (W : Fin 4 → Construction.Path k q),
        Ordered (empiricalProfile hk W) → baseCover-err k ≤ (basicBudget hk univ W univ:ℝ) := by
  obtain ⟨e,he,h⟩ := uniform_four_budget_transfer
  refine ⟨e,he,?_⟩
  filter_upwards [h] with k h hk q W hOrd
  let P := empiricalProfile hk W
  let v := (basicBudget hk univ W univ:ℝ)-baseCover+e k
  have hExists : 0 < v := by
    apply refinedFour_budget_of_certificate (empiricalRefinedWeightedDates hk W) (empiricalBinnedDates hk W) hOrd T v hCert
    intro R hR
    have hZ (p : Fin 6) : P.pairOverlap p ≤ (pairCap R 0:ℝ) :=
      (hOrd.1 p).trans (refined_pairCap_bound P R hOrd hR 0)
    have H := h hk q W (pairCap R 0) hZ
    dsimp only at H
    unfold v
    linarith only [H]
  linarith only [hExists]

private theorem basicBudget_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (hk : 0 < k) (f : α ↪ β) (J : Finset α) (W : β → Construction.Path k q) :
    basicBudget hk J (W ∘ f) J = basicBudget hk (J.map f) W (J.map f) := by
  classical
  have hChoice (p : RivalPiece k q) : basicChoice J (W ∘ f) p ↔ basicChoice (J.map f) W p := by
    have h (r : Construction.Path k q) : (∃ j ∈ J, r = (W ∘ f) j) ↔
        (∃ j ∈ J.map f, r = W j) := by
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨f j,Finset.mem_map.mpr ⟨j,hj,rfl⟩,he⟩
      · rintro ⟨j,hj,he⟩
        obtain ⟨a,ha,hEq⟩ := Finset.mem_map.mp hj
        exact ⟨a,ha,by simpa only [Function.comp_apply,hEq] using he⟩
    cases p <;> simp only [basicChoice,h]
  have hPiece (j : α) (i : Fin k) (B : Finset (Good k q)) :
      admissibleBasicPiece J (W ∘ f) j i B ↔ admissibleBasicPiece (J.map f) W (f j) i B := by
    unfold admissibleBasicPiece
    simp only [Function.comp_apply,hChoice]
  have hBest (j : α) (i : Fin k) :
      bestBasicRebate J (W ∘ f) j i = bestBasicRebate (J.map f) W (f j) i := by
    have hEq : admissibleBasicPiece J (W ∘ f) j i = admissibleBasicPiece (J.map f) W (f j) i :=
      funext (fun B => propext (hPiece j i B))
    unfold bestBasicRebate basicRebateChoices
    simp only [Function.comp_apply,hEq]
  have hAvg (j : α) : averageBasicRebate J (W ∘ f) j = averageBasicRebate (J.map f) W (f j) := by
    simp only [averageBasicRebate,hBest]
  have hHit : jointHitGoods J (W ∘ f) = jointHitGoods (J.map f) W := by
    ext x
    simp only [jointHitGoods,mem_filter,mem_univ,true_and,Function.comp_apply]
    constructor
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact h i hi
    · intro h i hi
      exact h (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  unfold basicBudget deletionBudget
  rw [wholeHitProbability_inventory hk J J (W ∘ f) Subset.rfl,
      wholeHitProbability_inventory hk (J.map f) (J.map f) W Subset.rfl,hHit,card_map]
  simp only [sum_map,hAvg]

/-- The checked certificate applies to every four-element subfamily after
relabeling the two maximizing pairs. -/
theorem uniform_four_basic_budget_lower (T : BoxTree 11 RefinedCertificate)
    (hCert : ∀ R C, (R,C) ∈ T.leaves Verification.fourRecordRoot → C.Valid R) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (W : ι → Construction.Path k q), J.card = 4 →
        baseCover-err k ≤ (basicBudget hk J W J:ℝ) := by
  obtain ⟨e,he,h⟩ := uniform_ordered_four_budget_lower T hCert
  refine ⟨e,he,?_⟩
  filter_upwards [h] with k h hk q ι _ J W hJ
  classical
  have hJ' : Fintype.card J = 4 := by simpa using hJ
  let f := (Fintype.equivFinOfCardEq hJ').symm
  let e : Fin 4 ↪ ι := f.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have he : (univ : Finset (Fin 4)).map e = J := by
    ext j
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
      exact (f a).property
    · intro hj
      exact Finset.mem_map.mpr ⟨f.symm ⟨j,hj⟩,mem_univ _,by simp [e]⟩
  obtain ⟨p,hord⟩ := empirical_ordered_relabel hk (W ∘ e)
  let e' : Fin 4 ↪ ι := p.toEmbedding.trans e
  have he' : (univ : Finset (Fin 4)).map e' = J := by rw [← Finset.map_map,map_univ_equiv,he]
  have hB := h hk q (W ∘ e') hord
  rw [basicBudget_map hk e' univ W,he'] at hB
  exact hB

end
end SubadditiveProphet.Refined
