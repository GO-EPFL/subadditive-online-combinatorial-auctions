import SubadditiveProphet.Budgets.TwoAsyncEnvelope
import SubadditiveProphet.Budgets.TwoAsyncRebate
import SubadditiveProphet.Budgets.TwoAsyncMassLower
import SubadditiveProphet.Budgets.TwoAsyncLocalBounds
import SubadditiveProphet.Budgets.TwoLegalSelector

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Construction CommonPartition
noncomputable section

variable {k q : ℕ}

theorem twoAsyncRow_eq_of_symm (F : Finset (Fin k × Fin k))
    (hF : ∀ i j, (i,j)∈F ↔ (j,i)∈F) (j : Fin 2) (i : Fin k) :
    twoAsyncRow F j i = dateSelectorRow F i := by
  ext h
  fin_cases j
  · simp [twoAsyncRow,dateSelectorRow]
  · simpa [twoAsyncRow,dateSelectorRow] using (hF h i)

private theorem otherRecord_eq_rev (j : Fin 2) : otherRecord j = j.rev := by
  fin_cases j <;> rfl

private theorem oriented_row_mem (F : Finset (Fin k × Fin k))
    (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F) (j : Fin 2) {i d : Fin k}
    (hd : d ∈ twoAsyncRow F j i) : (i,d) ∈ F := by
  simpa [twoAsyncRow_eq_of_symm F hF j i,dateSelectorRow] using hd

private theorem legal_row_data (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k))
    (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F) (j : Fin 2) {i d : Fin k}
    (hd : d ∈ twoAsyncRow (legalDatePairs W F) j i) :
    W (otherRecord j) d ≠ W j i ∧ (d < i → W (otherRecord j) d ≠ W j d) := by
  have hp := oriented_row_mem _ (legalDatePairs_symm W F hF) j hd
  have h := mem_sdiff.mp hp
  have h' := mem_filter.mp h.1
  have hcross : ¬ (i=d ∨ W 0 i=W 1 d ∨ W 1 i=W 0 d) :=
    fun e => h.2 (mem_filter.mpr ⟨h'.1,e⟩)
  have hn := h'.2.2
  exact ⟨by
    fin_cases j
    · exact fun e => hcross (Or.inr (Or.inl e.symm))
    · exact fun e => hcross (Or.inr (Or.inr e.symm)),
    fun _ e => hn ((otherRecord_agrees W j d).mp e)⟩

private def smallChoices (R : Fin 2 → RegularRecord k q) (F : Finset (Fin k × Fin k))
    (j : Fin 2) (i : Fin k) : Option (RivalPiece k q) :=
  let W := twoPaths R
  if i ∈ twoCoincidenceDates W then none
  else if Schedule.early i then some (.oneDate (W (otherRecord j)) (twoAsyncRow F j i))
  else some (.one (W (otherRecord j)))

private def smallPieces (R : Fin 2 → RegularRecord k q) (F : Finset (Fin k × Fin k))
    (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F) (hEarly : ∀ p∈F, Schedule.early p.1 ∧ Schedule.early p.2)
    (j : Fin 2) : InventoryPieces (R j).val :=
  InventoryPieces.ofRivals (R j).val (smallChoices R F j) (by
    intro i p h
    by_cases hi : i ∈ twoCoincidenceDates (twoPaths R)
    · simp [smallChoices,hi] at h
    · by_cases hE : Schedule.early i
      · simp only [smallChoices,if_neg hi,if_pos hE,Option.some.injEq] at h
        subst p
        exact ⟨fun e => hi ((otherRecord_agrees (twoPaths R) j i).mp e),hE,
          fun d hd => (hEarly _ (oriented_row_mem _ hF j hd)).2⟩
      · simp only [smallChoices,if_neg hi,if_neg hE,Option.some.injEq] at h
        subst p
        exact fun e => hi ((otherRecord_agrees (twoPaths R) j i).mp e))

private theorem small_empty (R : Fin 2 → RegularRecord k q) (F : Finset (Fin k × Fin k))
    (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F) (hE : ∀ p∈F, Schedule.early p.1 ∧ Schedule.early p.2)
    (j : Fin 2) (i : Fin k) (hi : i ∈ twoCoincidenceDates (twoPaths R)) :
    (smallPieces R F hF hE j).piece i = ∅ := by
  classical
  simp [smallPieces,InventoryPieces.ofRivals,smallChoices,hi]

private theorem small_early (R : Fin 2 → RegularRecord k q) (F : Finset (Fin k × Fin k))
    (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F) (hE : ∀ p∈F, Schedule.early p.1 ∧ Schedule.early p.2)
    (j : Fin 2) (i : Fin k) (hi : i ∉ twoCoincidenceDates (twoPaths R)) (he : Schedule.early i) :
    RealizesInventoryPiece (R j).val i (.oneDate (twoPaths R (otherRecord j)) (twoAsyncRow F j i))
      ((smallPieces R F hF hE j).piece i) := by
  classical
  intro x
  simp [smallPieces,InventoryPieces.ofRivals,smallChoices,hi,he]

private theorem small_late (R : Fin 2 → RegularRecord k q) (F : Finset (Fin k × Fin k))
    (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F) (hE : ∀ p∈F, Schedule.early p.1 ∧ Schedule.early p.2)
    (j : Fin 2) (i : Fin k) (hi : i ∉ twoCoincidenceDates (twoPaths R)) (he : ¬ Schedule.early i) :
    RealizesInventoryPiece (R j).val i (.one (twoPaths R (otherRecord j)))
      ((smallPieces R F hF hE j).piece i) := by
  classical
  intro x
  simp [smallPieces,InventoryPieces.ofRivals,smallChoices,hi,he]

private theorem row_empty_of_not_early (F : Finset (Fin k × Fin k))
    (hE : ∀ p∈F, Schedule.early p.1 ∧ Schedule.early p.2) (i : Fin k)
    (hi : ¬ Schedule.early i) : dateSelectorRow F i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  exact hi (hE (i,d) (mem_filter.mp hd).2).1

private theorem row_empty_of_coincidence (W : Fin 2 → Construction.Path k q)
    (F : Finset (Fin k × Fin k)) (i : Fin k) (hi : i ∈ twoCoincidenceDates W) :
    dateSelectorRow (legalDatePairs W F) i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hd).2).1).2.1 hi

private theorem nominalPrefix_matches {W : Fin 2 → Construction.Path k q} (j : Fin 2) (i : Fin k) :
    (Schedule.w k)^(prefixOneRivalCount (W j) (W (otherRecord j)) i) =
      nominalPrefix (twoCoincidenceDates W) i := by
  rw [prefixOneRivalCount_eq]
  have hset : (Iio i).filter (fun d => W j d = W (otherRecord j) d) =
      (twoCoincidenceDates W).filter (fun d => d < i) := by
    ext d
    rw [mem_filter,mem_filter,mem_Iio,eq_comm,otherRecord_agrees,and_comm]
  rw [nominalPrefix,priorCount,pairCoincidenceCount,hset]

private theorem old_chord_prefix {k : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (E : Finset (Fin k)) (i : Fin k) :
    (Schedule.premium i:ℝ)*((priorCount E i:ℝ)/k) ≤
      (Schedule.oldRebateSlope i:ℝ)*((nominalPrefix E i:ℝ)-(Schedule.a i:ℝ)) := by
  have ha := (Schedule.a_pos hk i).le
  have hL := (Schedule.lam_pos hk i).le
  have hc : Schedule.c k ≤ 1 := by
    unfold Schedule.c Schedule.r
    linarith only [pow_nonneg (Schedule.w_pos hk).le k]
  have hY := (Schedule.normalizedBump_bounds hk hr hT i).1
  let l := (priorCount E i:ℚ)/k
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hΔ : Schedule.a i*l ≤ nominalPrefix E i-Schedule.a i := by
    nlinarith only [nominalPrefix_ge_linear hk E i]
  have hprod : Schedule.lam i*Schedule.a i ≤ Schedule.oldRebateSlope i :=
    le_mul_of_one_le_right (mul_nonneg hL ha) (by linarith only [hY])
  have hp : Schedule.premium i*l ≤ Schedule.oldRebateSlope i*(nominalPrefix E i-Schedule.a i) := by
    calc
      _ = (Schedule.lam i*Schedule.a i)*(Schedule.a i*(Schedule.c k*l)) := by
        unfold Schedule.premium
        ring
      _ ≤ (Schedule.lam i*Schedule.a i)*(Schedule.a i*l) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl hc) ha) (mul_nonneg hL ha)
      _ ≤ (Schedule.oldRebateSlope i)*(Schedule.a i*l) :=
        mul_le_mul_of_nonneg_right hprod (mul_nonneg ha hl)
      _ ≤ _ := mul_le_mul_of_nonneg_left hΔ (hprod.trans' (mul_nonneg hL ha))
  have h := (Rat.cast_le (K := ℝ)).mpr hp
  dsimp [l] at h
  push_cast at h
  exact h

private theorem discount_prefix_lower (hk : 1 < k) (E : Finset (Fin k)) (i : Fin k) :
    (Schedule.r k:ℝ)^2 ≤ (Schedule.lam i:ℝ)*(nominalPrefix E i:ℝ) := by
  have hw := Schedule.w_pos hk
  have hL := (Schedule.lam_pos hk i).le
  have h := Schedule.lam_mul_u_mul_w i
  have he : Schedule.lam i*Schedule.a i*Schedule.w k = (Schedule.r k)^2 := by
    unfold Schedule.a
    linear_combination Schedule.r k*h
  have h' : (Schedule.r k)^2 ≤ Schedule.lam i * nominalPrefix E i := by
    rw [← he]
    exact (mul_le_of_le_one_right (mul_nonneg hL (Schedule.a_pos hk i).le)
      (Schedule.w_lt_one (by omega)).le).trans (mul_le_mul_of_nonneg_left (nominalPrefix_ge_a hk E i) hL)
  have h := (Rat.cast_le (K := ℝ)).mpr h'
  push_cast at h
  exact h

private theorem localLoss_nonneg (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (E : Finset (Fin k)) (i : Fin k) :
    0 ≤ finiteLocalLoss E i := by
  obtain ⟨hY,hY'⟩ := Schedule.normalizedBump_bounds hk hr hT i
  have hp : 0 ≤ Schedule.vertexFraction i := by
    exact_mod_cast (Schedule.vertexFraction_bounds hk i hY (hY'.trans (by linarith [Schedule.c_pos hk]))).1
  have hZ : 0 ≤ Schedule.lam i * Schedule.a i *
      (Schedule.normalizedBump i+Schedule.c k*Schedule.vertexFraction i)*
      (nominalPrefix E i-Schedule.a i) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Schedule.lam_pos hk i).le (Schedule.a_pos hk i).le)
      (add_nonneg hY (mul_nonneg (Schedule.c_pos hk).le hp))) (sub_nonneg.mpr (nominalPrefix_ge_a hk E i))
  have h := (Rat.cast_nonneg (K := ℝ)).mpr hZ
  push_cast at h
  exact h

private theorem stage_rebate_lower (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 2 → RegularRecord k q)
    (F : Finset (Fin k × Fin k)) (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F)
    (hE : ∀ p∈legalDatePairs (twoPaths R) F, Schedule.early p.1 ∧ Schedule.early p.2)
    (j : Fin 2) (i : Fin k) {e : ℝ} (he : 0 ≤ e)
    (hStage : premiumReference i-e ≤ (Schedule.premium i:ℝ))
    (hRow : ((dateSelectorRow (legalDatePairs (twoPaths R) F) i).card:ℝ)/k≤(Schedule.vertexFraction i:ℝ))
    (hCap : Schedule.early i → nominalPrefix (twoCoincidenceDates (twoPaths R)) i*
      (1+Schedule.vertexFraction i)≤Schedule.A i) :
    let W := twoPaths R
    let S := legalDatePairs W F
    let E := twoCoincidenceDates W
    let B := smallPieces R S (legalDatePairs_symm W F hF) hE
    (if i ∈ E then 0 else ((Schedule.z i+Schedule.j i:ℚ):ℝ) +
       premiumReference i*((priorCount E i:ℝ)/k)) +
      (Schedule.r k:ℝ)^2*(Schedule.A i:ℝ)*(((dateSelectorRow S i).card:ℝ)/k) -
      (if Schedule.early i then finiteLocalLoss E i else 0)-e-12/(k:ℝ) ≤
      (effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i):ℝ) := by
  classical
  dsimp only
  let W := twoPaths R
  let S := legalDatePairs W F
  let E := twoCoincidenceDates W
  let hS := legalDatePairs_symm W F hF
  let B := smallPieces R S hS hE
  let D := twoAsyncRow S j i
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hD : D = dateSelectorRow S i := twoAsyncRow_eq_of_symm S hS j i
  have hL : (Schedule.lam i:ℝ) ≤ 1 := by exact_mod_cast (Schedule.lam_mem i).2
  have hprior : (priorCount E i:ℝ)/k ≤ 1 := by
    apply (div_le_one hk').mpr
    exact_mod_cast (show priorCount E i ≤ k by
      unfold priorCount
      simpa using card_le_univ (E.filter (fun t => t < i)))
  have hprior0 : 0 ≤ (priorCount E i:ℝ)/k := by positivity
  have hshift : premiumReference i*((priorCount E i:ℝ)/k)-e ≤
      (Schedule.premium i:ℝ)*((priorCount E i:ℝ)/k) := by
    have h := mul_le_mul_of_nonneg_right hStage hprior0
    have he := mul_le_of_le_one_right he hprior
    linarith only [h,he]
  change (if i ∈ E then 0 else _) + _*(((dateSelectorRow S i).card:ℝ)/k) -
      (if Schedule.early i then finiteLocalLoss E i else 0)-e-12/(k:ℝ) ≤
      (effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i):ℝ)
  by_cases hi : i ∈ E
  · rw [if_pos hi,row_empty_of_coincidence W F i hi,small_empty R S hS hE j i hi,
      effectiveInventoryRebate_empty hk]
    push_cast
    simp only [Finset.card_empty,Nat.cast_zero,zero_div,mul_zero,add_zero]
    have hne : 0 ≤ if Schedule.early i then finiteLocalLoss E i else 0 := by
      split_ifs
      · exact localLoss_nonneg hk hr hT E i
      · rfl
    linarith only [hne,he,show (0:ℝ)≤12/k by positivity]
  rw [if_neg hi]
  have hcol : W (otherRecord j) i ≠ (R j).val.witness i :=
    fun h => hi ((otherRecord_agrees W j i).mp h)
  by_cases hEarly : Schedule.early i
  · rw [if_pos hEarly,←hD]
    have hB := small_early R S hS hE j i hi hEarly
    have hBs : (B j).piece i ⊆ slice ((R j).val.witness i) i :=
      fun x hx => mem_slice.mpr ((hB x).mp hx).1
    have hm := oneDate_mass_lower_nominal hk (R j).val (W (otherRecord j)) i D hcol
      (fun _ hd => legal_row_data W F hF j hd) ((B j).piece i) hB
    change (Schedule.w k)^(prefixOneRivalCount (W j) (W (otherRecord j)) i) * _ - _ ≤ _ at hm
    rw [nominalPrefix_matches j i] at hm
    have hRow' : (D.card:ℚ)/k≤Schedule.vertexFraction i := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [hD]
      push_cast
      exact hRow
    have hw0 : 0 ≤ (D.card:ℚ)/k := by positivity
    have hc := (mul_le_mul_of_nonneg_left (show 1+(D.card:ℚ)/k≤1+Schedule.vertexFraction i by
      linarith only [hRow']) ((Schedule.a_pos hk i).le.trans (nominalPrefix_ge_a hk E i))).trans (hCap hEarly)
    have hR := asynchronous_rebate_lower hk hr hT i _ _ hBs (nominalPrefix_ge_a hk E i)
      hw0 hRow' hc (show (0:ℚ)≤9/(k:ℚ) by positivity) hm
    dsimp only at hR
    push_cast at hR ⊢
    have hAcl : (0:ℝ) ≤ Schedule.A i := by
      exact_mod_cast (show 0≤Schedule.A i from mul_nonneg (by linarith [Schedule.c_pos hk]) (Schedule.a_pos hk i).le)
    have hG := mul_le_mul_of_nonneg_right (discount_prefix_lower hk E i)
      (show (0:ℝ) ≤ (Schedule.A i:ℝ)*((D.card:ℝ)/k) by positivity)
    have hOld := old_chord_prefix hk hr hT E i
    have hErr := mul_le_of_le_one_left (show (0:ℝ)≤9/k by positivity) hL
    have hE' : (9:ℝ)/k≤12/k := div_le_div_of_nonneg_right (by norm_num) hk'.le
    unfold finiteLocalLoss
    nlinarith only [hR,hG,hOld,hshift,hErr,hE']
  · rw [if_neg hEarly,row_empty_of_not_early S hE i hEarly]
    simp only [Finset.card_empty,Nat.cast_zero,zero_div,mul_zero,add_zero,sub_zero]
    have h := oneRival_prefix_rebate_lower hk hr hT (R j).val (W (otherRecord j)) i hcol
      ((B j).piece i) (small_late R S hS hE j i hi hEarly)
    change _ + Schedule.premium i*priorCoincidenceFraction (W j) (W (otherRecord j)) i - _ ≤ _ at h
    rw [twoPrior_eq] at h
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h' ⊢
    change (Schedule.z i:ℝ)+(Schedule.j i:ℝ)+(Schedule.premium i:ℝ)*((priorCount E i:ℝ)/k)-
      (Schedule.lam i:ℝ)*(12/(k:ℝ)) ≤
      (effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i):ℝ) at h'
    have hErr := mul_le_of_le_one_left (show (0:ℝ)≤12/k by positivity) hL
    linarith only [h',hshift,hErr]

private def rowEmbedding (i : Fin k) : Fin k ↪ Fin k × Fin k :=
  ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩

theorem dateSelectorRow_card_eq (F : Finset (Fin k × Fin k)) (i : Fin k) :
    (F.filter fun d => d.1=i).card = (dateSelectorRow F i).card := by
  have h : (dateSelectorRow F i).map (rowEmbedding i) = F.filter (fun d => d.1=i) := by
    ext ⟨a,b⟩
    constructor
    · intro hd
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hd
      change (i,j)=(a,b) at he
      cases he
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
    · intro hd
      obtain ⟨hp,rfl⟩ := mem_filter.mp hd
      exact Finset.mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ b,hp⟩,rfl⟩
  rw [←h,card_map]

private theorem selector_first_sum (F : Finset (Fin k × Fin k)) (A : Fin k → ℝ) :
    ∑ i, A i*((dateSelectorRow F i).card:ℝ) = ∑ p∈F, A p.1 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := Prod.fst)
    (fun _ _ => mem_univ _) (fun p => A p.1)]
  apply sum_congr rfl
  intro i _
  rw [←dateSelectorRow_card_eq]
  calc
    _ = ∑ _p∈F.filter (fun d => d.1=i), A i := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

private theorem selector_first_second (F : Finset (Fin k × Fin k))
    (hF : ∀ i j, (i,j)∈F ↔ (j,i)∈F) (A : Fin k → ℝ) :
    2*(∑ i, A i*((dateSelectorRow F i).card:ℝ)) = ∑ p∈F, (A p.1+A p.2) := by
  have hf : F.map (Equiv.prodComm (Fin k) (Fin k)).toEmbedding = F := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hp,he⟩ := Finset.mem_map.mp h
      change (v,u)=(i,j) at he
      cases he
      exact (hF _ _).mp hp
    · intro h
      exact Finset.mem_map.mpr ⟨(j,i),(hF _ _).mp h,rfl⟩
  have hs : (∑ p∈F, A p.2) = ∑ p∈F, A p.1 := by
    conv_lhs => rw [←hf,sum_map]
    rfl
  rw [selector_first_sum,sum_add_distrib,hs]
  ring

/-- The exact finite cover lower bound using the actual asynchronous menu
pieces. Each returned common-hit item lies in one shared envelope. -/
theorem finite_two_async_cover_lower (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 2 → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j : Fin 2 => (R j).val.leftover))
    (F : Finset (Fin k × Fin k)) (hF : ∀ a b, (a,b)∈F ↔ (b,a)∈F)
    (hEarly : ∀ p∈F, Schedule.early p.1 ∧ Schedule.early p.2)
    {e : ℝ} (he : 0 ≤ e) (hStage : ∀ i : Fin k, premiumReference i-e ≤ (Schedule.premium i:ℝ))
    (hRow : ∀ i : Fin k, ((dateSelectorRow F i).card:ℝ)/k≤(Schedule.vertexFraction i:ℝ))
    (hCap : ∀ i : Fin k, Schedule.early i → nominalPrefix (twoCoincidenceDates (twoPaths R)) i*
      (1+Schedule.vertexFraction i)≤Schedule.A i) :
    let W := twoPaths R
    let S := legalDatePairs W F
    let E := twoCoincidenceDates W
    2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
      (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) +
      2*(totalBaseAverage k-lostAverage E+prefixPremiumAverage E) +
      (Schedule.r k:ℝ)^2 * (∑ p∈S, ((Schedule.A p.1:ℝ)+(Schedule.A p.2:ℝ)))/(k:ℝ)^2 -
      ((S.card:ℝ)/(k:ℝ)^2)*(Schedule.w k:ℝ)^(overlapTestCount univ W-2) -
      2*((∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i), finiteLocalLoss E i)/(k:ℝ)) -
      2*e-64/(k:ℝ)-4/(k:ℝ)^2 ≤ (twoCoverCost R:ℝ) := by
  classical
  dsimp only
  let W := twoPaths R
  let S := legalDatePairs W F
  let E := twoCoincidenceDates W
  let A (i : Fin k) := (Schedule.A i:ℝ)
  let hS := legalDatePairs_symm W F hF
  let hE (p) (hp : p∈S) := hEarly p (legalDatePairs_subset W F hp)
  let B := smallPieces R S hS hE
  let base (i : Fin k) := ((Schedule.z i+Schedule.j i:ℚ):ℝ)
  let addOn (i : Fin k) := premiumReference i*((priorCount E i:ℝ)/k)
  let loss (i : Fin k) := if Schedule.early i then finiteLocalLoss E i else 0
  let v (j : Fin 2) (i : Fin k) := (effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i):ℝ)
  let d := (Schedule.r k:ℝ)^2
  have hk₀ : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk₀
  have hRows (i : Fin k) : ((dateSelectorRow S i).card:ℝ)/k≤(Schedule.vertexFraction i:ℝ) := by
    apply le_trans _ (hRow i)
    apply div_le_div_of_nonneg_right _ hk'.le
    exact_mod_cast (card_le_card (show dateSelectorRow S i ⊆ dateSelectorRow F i from fun p hp =>
      mem_filter.mpr ⟨mem_univ _,legalDatePairs_subset W F (mem_filter.mp hp).2⟩))
  have hCharge := full_inventory_price_ge_rival_budget hk (univ : Finset (Fin 2)) R B hcover
    (fun j _ i => InventoryPieces.ofRivals_spec _ _ _ _)
  have hret := returned_subset_twoAsyncEnvelope R B S (by
    intro j i
    by_cases hi : i ∈ E
    · exact Or.inl (small_empty R S hS hE j i hi)
    · by_cases h : Schedule.early i
      · exact Or.inr (Or.inr (by simpa only [←otherRecord_eq_rev,twoPaths,B] using small_early R S hS hE j i hi h))
      · exact Or.inr (Or.inl (by simpa only [←otherRecord_eq_rev,twoPaths,B] using small_late R S hS hE j i hi h)))
  have hRet : inventoryMass (allHitReturned univ (fun j => (R j).val) B) ≤ inventoryMass (twoAsyncEnvelope W S) := by
    unfold inventoryMass
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hret)) (by positivity)
  have hNon (p) (hp : p ∈ S) : W 0 p.1 ≠ W 1 p.1 ∧ W 0 p.2 ≠ W 1 p.2 := by
    have h := (mem_filter.mp (mem_sdiff.mp hp).1).2
    simpa [twoCoincidenceDates] using h
  have hApprox := (abs_le.mp (twoAsyncEnvelope_approx hk₀ W S hNon)).2
  have hp := (Rat.cast_le (K := ℝ)).mpr hApprox
  push_cast at hp
  have hmu := (Rat.cast_le (K := ℝ)).mpr hRet
  have hmain := (Rat.cast_le (K := ℝ)).mpr hCharge
  push_cast at hmain
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hmain
  have hCost : (twoCoverCost R:ℝ) = ∑ j, ((finalMenu k q).price (some (R j)):ℝ)/
      Fintype.card (Good k q) := by simp [twoCoverCost]
  rw [←hCost] at hmain
  change 2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
    (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) +
    (∑ j, ∑ i, v j i/(k:ℝ)) -2*(18/(k:ℝ)+2/(k:ℝ)^2) -
    (inventoryMass (allHitReturned univ (fun j => (R j).val) B):ℝ) ≤ (twoCoverCost R:ℝ) at hmain
  have hbase : (∑ i, (if i∈E then 0 else base i+addOn i))/(k:ℝ) =
      totalBaseAverage k-lostAverage E+prefixPremiumAverage E := by
    have hfilter : (univ.filter (fun i => i∉E)) = univ\E := by ext t; simp
    have hs : (∑ i, (if i∈E then 0 else base i+addOn i)) = ∑ i∈univ\E, (base i+addOn i) := by
      rw [←hfilter,sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
    rw [hs,sum_add_distrib,add_div]
    have h := sum_sdiff (f := base) (subset_univ E)
    change (∑ i∈univ\E, base i)/(k:ℝ) + prefixPremiumAverage E =
      totalBaseAverage k-lostAverage E+prefixPremiumAverage E
    unfold totalBaseAverage lostAverage
    rw [← sub_div]
    have h' : ∑ i ∈ univ\E, base i = (∑ i, base i)-(∑ i∈E, base i) := by
      linarith only [h]
    rw [h']
  have hloss : ∑ i, loss i = ∑ i∈univ.filter (fun i : Fin k => Schedule.early i), finiteLocalLoss E i := by
    unfold loss
    rw [sum_filter]
  have hreb (j : Fin 2) :
      totalBaseAverage k-lostAverage E+prefixPremiumAverage E +
      d*(∑ i, A i*((dateSelectorRow S i).card:ℝ))/(k:ℝ)^2 -
      (∑ i, loss i)/(k:ℝ) -e-12/(k:ℝ) ≤ ∑ i, v j i/(k:ℝ) := by
    have h := sum_le_sum (s := (univ : Finset (Fin k)))
      (fun i _ => stage_rebate_lower hk hr hT R F hF hE j i he (hStage i) (hRows i) (hCap i))
    have h' := div_le_div_of_nonneg_right h hk'.le
    change (∑ i, ((if i∈E then 0 else base i+addOn i) +
      d*A i*(((dateSelectorRow S i).card:ℝ)/k)-loss i-e-12/(k:ℝ)))/(k:ℝ) ≤ _ at h'
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,add_div,sub_div] at h'
    rw [hbase] at h'
    rw [←sum_div]
    have hg : (∑ i, d*A i*(((dateSelectorRow S i).card:ℝ)/k))/(k:ℝ) =
        d*(∑ i, A i*((dateSelectorRow S i).card:ℝ))/(k:ℝ)^2 := by
      simp_rw [mul_assoc,←mul_div_assoc]
      rw [←sum_div,←mul_sum,div_div,←pow_two]
    rw [hg,mul_div_cancel_left₀ _ hk'.ne',mul_div_cancel_left₀ _ hk'.ne'] at h'
    exact h'
  have hsum := sum_le_sum (s := (univ : Finset (Fin 2))) (fun j _ => hreb j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  have hgain := selector_first_second S hS A
  have hgain' : 2*(d*(∑ i, A i*((dateSelectorRow S i).card:ℝ))/(k:ℝ)^2) =
      d*(∑ p∈S, (A p.1+A p.2))/(k:ℝ)^2 := by
    rw [←hgain]
    ring
  rw [hloss] at hsum
  change 2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
    (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) +
    2*(totalBaseAverage k-lostAverage E+prefixPremiumAverage E) +
    d*(∑ p∈S, (A p.1+A p.2))/(k:ℝ)^2 -
    ((S.card:ℝ)/(k:ℝ)^2)*(Schedule.w k:ℝ)^(overlapTestCount univ W-2) -
    2*((∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i), finiteLocalLoss E i)/(k:ℝ)) -
    2*e-64/(k:ℝ)-4/(k:ℝ)^2 ≤ _
  change _-((S.card:ℝ)*(1/(k:ℝ))^2*(Schedule.w k:ℝ)^(overlapTestCount univ W-2)) ≤ 4/(k:ℝ) at hp
  simp only [div_eq_mul_inv,one_mul,inv_pow] at hp hmain hsum hgain' ⊢
  nlinarith only [hmain,hsum,hgain',hmu,hp]

end
end SubadditiveProphet.Budgets.TwoRecords
