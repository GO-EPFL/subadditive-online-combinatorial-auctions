import SubadditiveProphet.Budgets.BaseRebate
import SubadditiveProphet.Budgets.BaseUniform
import SubadditiveProphet.Budgets.BasicChoices
import SubadditiveProphet.Budgets.FourEmpirical
import SubadditiveProphet.Budgets.PremiumLimit
import SubadditiveProphet.Construction.PrefixRebate

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction CommonPartition Filter Topology
noncomputable section

private def baseAt {k q : ℕ} (W : Fin 4 → Construction.Path k q) (i : Fin k) : ℝ :=
  if i ∈ unanimousDates univ W then 0 else (Schedule.z i : ℝ)+(Schedule.j i:ℝ)

private theorem differs_of_nonunanimous {k q : ℕ} (W : Fin 4 → Construction.Path k q) (i : Fin k)
    (hi : i ∉ unanimousDates univ W) (j : Fin 4) : ∃ b, W b i ≠ W j i := by
  classical
  by_contra! h
  have he : ∀ a b, W a i = W b i := fun a b => (h a).trans (h b).symm
  exact hi (by simpa [unanimousDates] using he)

private theorem bestWeight_zero_of_unanimous {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q)
    (i : Fin k) (hi : i ∈ unanimousDates univ W) (j : Fin 4) :
    (empiricalProfile hk W).bestWeight (fourPartitionAt W i) j = 0 := by
  classical
  have hdate : ∀ a b, W a i = W b i := by simpa [unanimousDates] using hi
  rcases (empiricalProfile hk W).bestWeight_cases (fourPartitionAt W i) j with h | ⟨b,hb,_⟩
  · exact h
  · exfalso
    have h := (fourEligible_at W i j b).mp hb
    have hm : (fourPairEndpoints b).1 ∈ fourPairs b := by rw [fourPairs_eq_endpoints]; simp
    exact h.2 _ hm (hdate _ _)

private theorem slot_best_lower {k q : ℕ} (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 4 → RegularRecord k q) (j : Fin 4) (i : Fin k) {error : ℝ} (he : 0 ≤ error)
    (hFactor : ∀ o ≤ k, r^3*(Schedule.u i:ℝ)*(1-Real.exp ((o:ℝ)/k-1)) - error ≤
      (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*(1-(Schedule.w k:ℝ)^(k-o))) :
    let W (j : Fin 4) := (R j).val.witness
    let P := empiricalProfile (show 0 < k by omega) W
    baseAt W i+r^3*(Schedule.u i : ℝ)*P.bestWeight (fourPartitionAt W i) j-(36/(k:ℝ)+error) ≤
      (bestBasicRebate univ R j i:ℝ) := by
  classical
  have hk₀ : 0 < k := by omega
  let W (j : Fin 4) := (R j).val.witness
  let P := empiricalProfile hk₀ W
  change baseAt W i+r^3*(Schedule.u i : ℝ)*P.bestWeight (fourPartitionAt W i) j-(36/(k:ℝ)+error) ≤
    (bestBasicRebate univ R j i:ℝ)
  by_cases hi : i ∈ unanimousDates univ W
  · have hReb : (0:ℝ) ≤ (bestBasicRebate univ R j i:ℝ) := by
      exact_mod_cast (le_max' (basicOptions univ R j i) 0 (mem_insert_self ..))
    rw [bestWeight_zero_of_unanimous hk₀ W i hi j]
    simp [baseAt,hi]
    linarith only [hReb,he,show 0≤(36:ℝ)/k by positivity]
  rcases P.bestWeight_cases (fourPartitionAt W i) j with h0 | ⟨a,ha,hm⟩
  · obtain ⟨l,hl⟩ := differs_of_nonunanimous W i hi j
    let p := RivalPiece.one (W l)
    have hvalid : l ∈ basicRivals univ R j i := mem_filter.mpr ⟨mem_univ _,hl⟩
    have hbound : basicRebate (R j).val i p ≤ bestBasicRebate univ R j i := by
      apply le_max'
      unfold basicOptions
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨l,hvalid,rfl⟩))
    have h' := (Rat.cast_le (K := ℝ)).mpr
      ((one_rival_base_rebate hk hr hT (R j).val (W l) i hl _ (basicPiece_realizes _ _ _)).trans hbound)
    push_cast at h'
    rw [h0]
    simp [baseAt,hi]
    linarith only [h',he,show 0 ≤ (24:ℝ)/k by positivity,
      show (36:ℝ)/k = 12/k+24/k by ring]
  · let l := (fourPairEndpoints a).1
    let m := (fourPairEndpoints a).2
    have huv := ((fourEligible_at W i j a).mp ha).2
    have hl : W l i ≠ W j i := huv l (by rw [fourPairs_eq_endpoints]; simp [l])
    have hM : W m i ≠ W j i := huv m (by rw [fourPairs_eq_endpoints]; simp [m])
    let p := RivalPiece.two (W l) (W m)
    have hne : ∀ t : Fin 6, (fourPairEndpoints t).1 ≠ (fourPairEndpoints t).2 := by decide
    have hvalid : (l,m) ∈ basicPairs univ R j i := by
      have h₁ := hl
      have h₂ := hM
      change (R l).val.witness i ≠ (R j).val.witness i at h₁
      change (R m).val.witness i ≠ (R j).val.witness i at h₂
      simpa [basicPairs,basicRivals] using And.intro (And.intro h₁ h₂) (hne a)
    have hbound : basicRebate (R j).val i p ≤ bestBasicRebate univ R j i := by
      apply le_max'
      unfold basicOptions
      exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(l,m),hvalid,rfl⟩))
    have h' := (Rat.cast_le (K := ℝ)).mpr
      ((twoRival_stage_rebate_lower hk hr hT (R j).val (W l) (W m) i hl hM _ (basicPiece_realizes _ _ _)).trans hbound)
    push_cast at h'
    let o := pairCoincidenceCount (W l) (W m) univ
    have ho' : o ≤ k := by
      unfold o pairCoincidenceCount
      exact (card_filter_le ..).trans (by simp)
    have h := hFactor o ho'
    have hb : P.rivalWeight a = 1-Real.exp ((o:ℝ)/k-1) := by
      unfold Profile.rivalWeight
      rw [empirical_pair_frequency]
    rw [hm,hb]
    unfold baseAt
    rw [if_neg hi]
    linarith only [h,h']

theorem four_record_rebate_lower {k q : ℕ} (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 4 → RegularRecord k q) {error : ℝ} (he : 0 ≤ error)
    (hFactor : ∀ (i : Fin k) o, o ≤ k → r^3*(Schedule.u i:ℝ)*(1-Real.exp ((o:ℝ)/k-1)) - error ≤
      (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*(1-(Schedule.w k:ℝ)^(k-o))) :
    let W (j : Fin 4) := (R j).val.witness
    let P := empiricalProfile (show 0 < k by omega) W
    4*(∑ i, baseAt W i/k) +
        r^3 * (∑ i : Fin k, ((Schedule.u i : ℝ)/k) * ∑ j, P.bestWeight (fourPartitionAt W i) j) -
        4*(36/(k:ℝ)+error) ≤
      ∑ j, (averageBasicRebate univ R j : ℝ) := by
  classical
  have hk₀ : 0 < k := by omega
  let W (j : Fin 4) := (R j).val.witness
  let P := empiricalProfile hk₀ W
  simp only [averageBasicRebate,sum_div]
  push_cast
  · have hkR : (0:ℝ) < k := by exact_mod_cast hk₀
    have h := sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ =>
      sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
        div_le_div_of_nonneg_right (slot_best_lower hk hr hT R j i he (hFactor i)) hkR.le))
    apply le_trans _ h
    apply le_of_eq
    rw [sum_comm]
    have hs (i : Fin k) :
        (∑ j : Fin 4, (baseAt W i+r^3*(Schedule.u i:ℝ)*P.bestWeight (fourPartitionAt W i) j-
          (36/(k:ℝ)+error))/k) =
        4*(baseAt W i/k)+r^3*(((Schedule.u i:ℝ)/k)*∑ j, P.bestWeight (fourPartitionAt W i) j) -
          4*((36/(k:ℝ)+error)/k) := by
      simp only [← sum_div, sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
        card_univ,Fintype.card_fin,Nat.cast_ofNat,← mul_sum]
      ring
    rw [show (∑ i : Fin k, ∑ j : Fin 4, ((baseAt W i+r^3*(Schedule.u i:ℝ)*
          P.bestWeight (fourPartitionAt W i) j-(36/(k:ℝ)+error))/k)) = (∑ i : Fin k,
        (4*(baseAt W i/k)+r^3*(((Schedule.u i:ℝ)/k)*∑ j, P.bestWeight (fourPartitionAt W i) j) -
          4*((36/(k:ℝ)+error)/k))) from sum_congr rfl (fun i _ => hs i)]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum]
    field_simp [hkR.ne']
    rfl

private theorem unanimous_frequency {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    (empiricalProfile hk W).unanimous = ((unanimousDates univ W).card:ℝ)/k := by
  unfold Profile.unanimous Profile.mean empiricalProfile
  rw [fourUnanimous_mean]
  have h : (univ.filter fun i : Fin k => ∀ j, W j i = W 0 i) = unanimousDates univ W := by
    ext i
    simp [unanimousDates]
    exact ⟨fun h a b => (h a).trans (h b).symm,fun h j => h j 0⟩
  rw [h]

private theorem baseAt_sum {k q : ℕ} (W : Fin 4 → Construction.Path k q) :
    (∑ i, baseAt W i/k) = ((∑ i ∈ univ \ unanimousDates univ W, (Schedule.z i+Schedule.j i) : ℚ):ℝ)/k := by
  rw [← sum_div]
  push_cast
  rw [show (univ \ unanimousDates univ W) = univ.filter (fun i => i ∉ unanimousDates univ W) from by ext; simp]
  rw [sum_filter]
  apply congrArg (fun a : ℝ => a/k)
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ unanimousDates univ W <;> simp [baseAt,h]

/-- Uniform approximation of the four-record budget by its empirical
continuum profile, with the relative date weights integrated on each cell. -/
theorem uniform_four_budget_comparison :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (R : Fin 4 → RegularRecord k q),
        let W (j : Fin 4) := (R j).val.witness
        let P := empiricalProfile hk W
        G + P.baseFour + P.premium (empiricalWeightedDates hk W) - error k ≤
          (basicBudget hk univ R univ:ℝ) := by
  obtain ⟨eHit,hHit,hHits⟩ := uniform_jointHit_and_near_limit (ι := Fin 4) 4
  obtain ⟨eBase,hBase,hBases⟩ := nonunanimous_base_budget_uniform
  obtain ⟨eDate,hDate,hDate₀,hDates⟩ := uniform_dateCellWeight_le_finite
  obtain ⟨eFactor,hFactor,hFactor₀,hFactors⟩ := uniform_premium_factor
  have hc : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)
  let error (k : ℕ) : ℝ := 4*|(Schedule.opening k:ℝ)-opening| + 4*|(Schedule.c k:ℝ)-c| +
    eHit k + 4*eBase k + 60*eDate k + 4*(36/(k:ℝ)+eFactor k)
  refine ⟨error,?_,?_⟩
  · have h₁ := (Schedule.tendsto_opening.sub_const opening).abs.const_mul (4:ℝ)
    have h₂ := (hc.sub_const c).abs.const_mul (4:ℝ)
    have h₃ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (36:ℝ)
    simpa [error,div_eq_mul_inv,mul_assoc] using
      (((((h₁.add h₂).add hHit).add (hBase.const_mul 4)).add (hDate.const_mul 60)).add
        ((h₃.add hFactor).const_mul 4))
  · filter_upwards [hHits,hBases,hDates,hFactors,Schedule.eventually_slice_parameters] with k hh hb hd hp hc hk q R
    let W (j : Fin 4) := (R j).val.witness
    let P := empiricalProfile hk W
    have hHit := (abs_le.mp (hh q univ W univ_nonempty (by simp)).1).1
    rw [← empirical_allHit hk] at hHit
    have hBase := hb (unanimousDates univ W)
    rw [← baseAt_sum W, neg_div, ← unanimous_frequency hk W] at hBase
    have hBaseEq : baseBudget (Real.exp (-P.unanimous))-(U-c) =
        Z+H-rebatePrefix P.unanimous-jMax*P.unanimous := by
      unfold baseBudget rebatePrefix Z c
      rw [Real.log_exp]
      ring
    change baseBudget (Real.exp (-P.unanimous))-(U-c)-eBase k ≤ _ at hBase
    rw [hBaseEq] at hBase
    have hReb := four_record_rebate_lower hc.1 hc.2.1 hc.2.2 R (hFactor₀ k) hp
    have hPrem := empirical_premium_from_finite hk W (hDate₀ k) hd
    let v := r^3 * (∑ i : Fin k, ((Schedule.u i : ℝ)/k) * ∑ j, P.bestWeight (fourPartitionAt W i) j)
    change 4*(∑ i, baseAt W i/k) + v - 4*(36/(k:ℝ)+eFactor k) ≤
      ∑ j, (averageBasicRebate univ R j:ℝ) at hReb
    change P.premium (empiricalWeightedDates hk W)-60*eDate k ≤ v at hPrem
    change -eHit k ≤ (inventoryMass (jointHitGoods univ W):ℝ)-P.allHit at hHit
    have hOpen := neg_abs_le ((Schedule.opening k:ℝ)-opening)
    have hC := le_abs_self ((Schedule.c k:ℝ)-c)
    change G + P.baseFour + P.premium (empiricalWeightedDates hk W) - error k ≤ _
    unfold basicBudget deletionBudget
    rw [wholeHitProbability_inventory hk univ univ W Subset.rfl]
    push_cast
    simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat]
    unfold Profile.baseFour error at *
    have hq : (8703/10^8:ℝ) = b₂ := by norm_num [b₂]
    rw [hq]
    unfold opening at hOpen ⊢
    linarith only [hReb,hBase,hPrem,hHit,hOpen,hC]

theorem uniform_four_high_near (hcert : fourRowsCertificate = true) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (R : Fin 4 → RegularRecord k q),
        let W (j : Fin 4) := (R j).val.witness
        let P := empiricalProfile hk W
        Ordered P → G-4*(27/10000+beta) ≤ P.nearHit →
        G-e k ≤ (basicBudget hk univ R univ:ℝ) := by
  obtain ⟨e,he,h⟩ := uniform_four_budget_comparison
  refine ⟨e,he,?_⟩
  filter_upwards [h] with k hk kpos q R
  dsimp only
  intro hOrd hHit
  have hA := hk kpos q R
  have hB := four_budget_of_checked_rows hcert _ (empiricalWeightedDates kpos (fun j => (R j).val.witness)) hOrd hHit
  linarith only [hA,hB]

theorem uniform_four_basic_budget (hcert : fourRowsCertificate = true)
    (hThree : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), J.card = 3 →
        G-(27/10000+beta)-e k ≤ (basicBudget hk J R J:ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), J.card = 4 →
        G-e k ≤ (basicBudget hk J R J:ℝ) := by
  obtain ⟨eComp,hComp,hcompare⟩ := uniform_four_high_near hcert
  obtain ⟨eThree,hThree,hPrev⟩ := hThree
  obtain ⟨eHits,hHits,hClose⟩ := uniform_jointHit_and_near_limit (ι := Fin 4) 4
  let error (k : ℕ) := max (eComp k) ((5/3)*max (eThree k) (eHits k))
  refine ⟨error,by simpa [error] using hComp.max ((hThree.max hHits).const_mul (5/3:ℝ)),?_⟩
  filter_upwards [hcompare,hPrev,hClose] with k hc hp hh hk q ι _ J R hJ
  classical
  have hJ' : Fintype.card J = 4 := by simpa using hJ
  let f := (Fintype.equivFinOfCardEq hJ').symm
  let e : Fin 4 ↪ ι := f.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have he : (univ : Finset (Fin 4)).map e = J := by
    ext j
    constructor
    · intro h
      obtain ⟨a,_,rfl⟩ := mem_map.mp h
      exact (f a).property
    · intro hj
      exact mem_map.mpr ⟨f.symm ⟨j,hj⟩,mem_univ _,by simp [e]⟩
  let W (j : Fin 4) := (R (e j)).val.witness
  obtain ⟨p,hord⟩ := empirical_ordered_relabel hk W
  let e' : Fin 4 ↪ ι := p.toEmbedding.trans e
  have he' : (univ : Finset (Fin 4)).map e' = J := by rw [← Finset.map_map,map_univ_equiv,he]
  let R' := R ∘ e'
  let W' (j : Fin 4) := (R' j).val.witness
  let P := empiricalProfile hk W'
  by_cases hNear : G-4*(27/10000+beta) ≤ P.nearHit
  · have hB := hc hk q R' hord hNear
    rw [show basicBudget hk univ R' univ = basicBudget hk J R J from (basicBudget_map hk e' univ R).trans (by rw [he'])] at hB
    exact (sub_le_sub_left (le_max_left ..) _).trans hB
  · let d := max (eThree k) (eHits k)
    have hN := (abs_le.mp (hh q univ W' univ_nonempty (by simp)).2).2
    rw [← empirical_nearHit hk] at hN
    change (inventoryMass (nearJointHitGoods univ ((fun j => (R j).val.witness) ∘ e')):ℝ)-P.nearHit ≤ _ at hN
    rw [nearJointHitGoods_map,he',← nearWholeHitProbability_inventory hk] at hN
    have hsmall : (nearWholeHitProbability (inventoryLaw k q hk) (inventoryHits J (fun j => (R j).val.witness)) J:ℝ) ≤
        G-4*(27/10000+beta)+d := by
      linarith only [hN,lt_of_not_ge hNear,le_max_right (eThree k) (eHits k)]
    have hOld (a : ι) (ha : a ∈ J) : G-(27/10000+beta)-d ≤ (basicBudget hk J R (J.erase a):ℝ) := by
      rw [basicBudget_ambient hk (erase_subset _ _)]
      exact (sub_le_sub_left (le_max_left (eThree k) (eHits k)) _).trans
        (hp hk q ι (J.erase a) R (by rw [card_erase_of_mem ha,hJ]))
    have hh := four_budget_when_near_small (inventoryLaw k q hk) (inventoryHits J (fun j => (R j).val.witness))
      (Schedule.opening k-8703/10^8-Schedule.c k) (fun S => averageBasicRebate S R) J hJ d
      (fun a ha l hl => averageBasicRebate_mono (erase_subset _ _) R l) hOld hsmall
    exact (sub_le_sub_left (le_max_right ..) _).trans hh

end
end SubadditiveProphet.Budgets.FourRecords
