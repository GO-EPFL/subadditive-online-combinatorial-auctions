import SubadditiveProphet.Budgets.ThreeAsyncStage
import SubadditiveProphet.Budgets.ThreeSelectorGrid
import SubadditiveProphet.Budgets.ThreeSynchronous

/-! Full covers with asynchronous three-date rebates on the retained grid. -/
namespace SubadditiveProphet.Budgets.ThreeInventory
open Finset Filter Topology Construction CommonPartition ThreeAnalytic ThreeSelector
open scoped BigOperators
noncomputable section

attribute [local instance 10] Classical.propDecidable

variable {k q : ℕ}

def selectorErase (W : Fin 3 → Construction.Path k q) : Finset (Fin k) := commonDates W ∪ pairDates W

def chosenTriples (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) : Finset (Fin 3 → Fin k) :=
  selectTriples hk (selectorErase W)

def chosenSection (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    Finset (Fin k × Fin k) :=
  selectorSection (chosenTriples hk W) j (rivals j).1 (rivals j).2 i

def nominalSelected (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : ℚ :=
  selectorNominalMass (W j) (W (rivals j).1) (W (rivals j).2) i (chosenSection hk W j i)

def slotClipping (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : ℚ :=
  Schedule.lam i*Schedule.a i*max 0 (nominalSelected hk W j i-plateauHeadroom i)

def asynchronousCredit (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) : ℚ :=
  (Schedule.r k)^4*(∑ p ∈ chosenTriples hk W, ∑ j : Fin 3, Schedule.u (p j))/(k:ℚ)^3

private theorem rival_distinct (j : Fin 3) : j ≠ (rivals j).1 ∧ j ≠ (rivals j).2 ∧ (rivals j).1 ≠ (rivals j).2 :=
  (by decide : ∀ j : Fin 3, j ≠ (rivals j).1 ∧ j ≠ (rivals j).2 ∧ (rivals j).1 ≠ (rivals j).2) j

private theorem eligible_of_clean (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k)
    (h : i ∉ selectorErase W) : bothEligible W j i :=
  ⟨fun he => (rival_distinct j).1 ((clean_date_injective W i h) he).symm,
    fun he => (rival_distinct j).2.1 ((clean_date_injective W i h) he).symm⟩

private theorem chosen_section_empty_common (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q)
    (j : Fin 3) (i : Fin k) (hi : i ∈ commonDates W) : chosenSection hk W j i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact (section_clean hk (selectorErase W) j (rivals j).1 (rivals j).2 i hp).1 (mem_union_left _ hi)

private theorem slot_async_credit (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    (Schedule.r k)^4*Schedule.u i*((chosenSection hk W j i).card/(k:ℚ)^2) ≤
      Schedule.lam i*Schedule.a i*nominalSelected hk W j i := by
  have hk' : 1<k := by omega
  have hR : 0 ≤ Schedule.r k := pow_nonneg (Schedule.w_pos hk').le _
  have hN : 0 ≤ nominalSelected hk W j i := by
    unfold nominalSelected selectorNominalMass
    positivity [Schedule.w_pos hk']
  have hh := Schedule.lam_mul_u_mul_w i
  have hw : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega)).le
  have hla : 0 ≤ Schedule.lam i*Schedule.a i := mul_nonneg (Schedule.lam_pos hk' i).le (Schedule.a_pos hk' i).le
  have he : (Schedule.lam i*Schedule.a i)*Schedule.w k = (Schedule.r k)^2 := by
    unfold Schedule.a
    linear_combination (Schedule.r k)*hh
  have hl : (Schedule.r k)^2 ≤ Schedule.lam i*Schedule.a i := by
    rw [←he]
    exact mul_le_of_le_one_right hla hw
  have hM := selectorNominalMass_lower hk' W j i (chosenSection hk W j i)
  change _ ≤ nominalSelected hk W j i at hM
  nlinarith only [mul_le_mul_of_nonneg_left hM (sq_nonneg (Schedule.r k)),mul_le_mul_of_nonneg_right hl hN]

private theorem selected_slot_rebate (hk : 500 ≤ k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k)
    (hs : (chosenSection hk (fun l => (R l).val.witness) j i).Nonempty) :
    let W (l : Fin 3) := (R l).val.witness
    let F := chosenSection hk W j i
    baselineSlot W j i+(Schedule.r k)^4*Schedule.u i*(F.card/(k:ℚ)^2)-
      12/(k:ℚ)-slotClipping hk W j i ≤
        basicRebate (R j).val i (.twoDates (W (rivals j).1) (W (rivals j).2) F) := by
  let W (l : Fin 3) := (R l).val.witness
  let F := chosenSection hk W j i
  have hk' : 1<k := by omega
  have hClean (p : Fin k×Fin k) (hp : p∈F) :=
    section_clean hk (selectorErase W) j (rivals j).1 (rivals j).2 i hp
  have hE : bothEligible W j i := eligible_of_clean W j i ((hClean _ hs.choose_spec).1)
  obtain ⟨ha,hA,hbaseline⟩ := clipped_rival_comparison hk' hr hT W j i hE
  have hM := clipped_rival_mass_lower hk' R j i hE
  have h := two_dates_effective_rebate_lower hk' hr hT (R j).val (W (rivals j).1) (W (rivals j).2) i F
    hE.1 hE.2 (fun p hp =>
      ⟨rotated_clean_date_injective W j p.1 (hClean p hp).2.1,
       rotated_clean_date_injective W j p.2 (hClean p hp).2.2⟩) ha hA hM
  have hAsync := slot_async_credit hk W j i
  change (Schedule.r k)^4*Schedule.u i*(F.card/(k:ℚ)^2) ≤ _ at hAsync
  change _ + Schedule.lam i*Schedule.a i*nominalSelected hk W j i - 48/(k:ℚ) -
    slotClipping hk W j i ≤ _ at h
  change baselineSlot W j i+(Schedule.r k)^4*Schedule.u i*(F.card/(k:ℚ)^2)-
    12/(k:ℚ)-slotClipping hk W j i ≤
      basicRebate (R j).val i (.twoDates (W (rivals j).1) (W (rivals j).2) F)
  have hErr : 36/(k:ℚ)+12/(k:ℚ)=48/(k:ℚ) := by ring
  linarith only [h,hbaseline,hAsync,hErr]

private theorem chosen_opportunity_return (hk : 500 ≤ k) (R : Fin 3 → RegularRecord k q)
    (j : Fin 3) (i : Fin k) (B : InventoryPieces (R j).val) (x : Good k q)
    (hx : x ∈ B.chargeAt i) (hall : ∀ l : Fin 3, x ∈ opportunities (R l).val)
    (hB : let W (l : Fin 3) := (R l).val.witness
      RealizesInventoryPiece (R j).val i (.twoDates (W (rivals j).1) (W (rivals j).2) (chosenSection hk W j i)) (B.piece i)) :
    x ∈ soleTripleGoods (fun l => (R l).val.witness) (chosenTriples hk (fun l => (R l).val.witness)) := by
  classical
  let W (l : Fin 3) := (R l).val.witness
  let l := (rivals j).1
  let s := (rivals j).2
  have hS : sole (W j) i x := B.unique_hit hx
  have hP := ((hB x).mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2.2
  rcases hP with hL | hR | ⟨p,hp,hpL,hpR⟩
  · exact False.elim ((not_mem_opportunities_iff_misses _ _).mpr hL (hall l))
  · exact False.elim ((not_mem_opportunities_iff_misses _ _).mpr hR (hall s))
  · obtain ⟨t,ht,he⟩ := mem_image.mp hp
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    have hIndices := (by decide : ∀ j a : Fin 3, a=j ∨ a=(rivals j).1 ∨ a=(rivals j).2) j
    have hPl : t l=p.1 := congrArg Prod.fst he
    have hPr : t s=p.2 := congrArg Prod.snd he
    unfold soleTripleGoods
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨t,ht,?_⟩
    intro a
    rcases hIndices a with rfl | h | h
    · rw [hi]
      exact hS
    · rw [h,hPl]
      exact hpL
    · rw [h,hPr]
      exact hpR

private theorem asynchronous_credit_sum (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) :
    (∑ j : Fin 3, dateAverage univ (fun i => (Schedule.r k)^4*Schedule.u i*
      ((chosenSection hk W j i).card/(k:ℚ)^2))) = asynchronousCredit hk W := by
  let R := Schedule.r k
  have h (j : Fin 3) (i : Fin k) :
      (Schedule.r k)^4*Schedule.u i*((chosenSection hk W j i).card/(k:ℚ)^2) =
        (R^4/(k:ℚ)^2)*((chosenSection hk W j i).card*Schedule.u i) := by unfold R; ring
  have hRow (j : Fin 3) : (∑ i, ((chosenSection hk W j i).card:ℚ)*Schedule.u i) =
      ∑ p ∈ chosenTriples hk W, Schedule.u (p j) :=
    sum_selector_sections (chosenTriples hk W) j _ _ (rival_distinct j).1 (rival_distinct j).2.1
      (rival_distinct j).2.2 Schedule.u
  have he (j : Fin 3) : dateAverage univ (fun i => (Schedule.r k)^4*Schedule.u i*
      ((chosenSection hk W j i).card/(k:ℚ)^2)) =
      (R^4/(k:ℚ)^3)*(∑ p ∈ chosenTriples hk W, Schedule.u (p j)) := by
    unfold dateAverage
    simp_rw [h]
    rw [←mul_sum,hRow]
    ring
  simp_rw [he]
  rw [←mul_sum,sum_comm]
  unfold asynchronousCredit
  unfold R
  ring

private theorem inventory_mass_union_le (A B : Finset (Good k q)) :
    inventoryMass (A∪B) ≤ inventoryMass A+inventoryMass B := by
  unfold inventoryMass
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) (Nat.cast_nonneg _)

theorem finite_selected_cover_bound (hk : 500 ≤ k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 3 → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover)) :
    let W (j : Fin 3) := (R j).val.witness
    3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+finiteNominalRebate k-
      finiteFullLoss true true W-(210/(k:ℚ)+6/(k:ℚ)^2)+asynchronousCredit hk W-
      inventoryMass (soleTripleGoods W (chosenTriples hk W))-
      (∑ j : Fin 3, dateAverage univ (slotClipping hk W j)) ≤ coverPrice R := by
  classical
  let W (j : Fin 3) := (R j).val.witness
  let E := commonDates W
  let F := chosenTriples hk W
  let Y := soleTripleGoods W F
  let a (j : Fin 3) := RivalPiece.synchronous (W (rivals j).1) (W (rivals j).2)
  let b (j : Fin 3) (i : Fin k) := RivalPiece.twoDates (W (rivals j).1) (W (rivals j).2) (chosenSection hk W j i)
  have hk' : 1 < k := by omega
  choose C hCavail hCprev hCreal hCmiss hCval using fun j i => best_basic_attained hk' univ R j i
  let M (j : Fin 3) (i : Fin k) :=
    if i∈E then basicPiece (R j).val i (a j) else
      if (chosenSection hk W j i).Nonempty then basicPiece (R j).val i (b j i) else C j i
  have ha (j : Fin 3) (i : Fin k) (hi : i∈E) : RealizesInventoryPiece (R j).val i (a j) (M j i) := by
    simpa only [M,if_pos hi] using basicPiece_realizes (R j).val i (a j)
  have hb (j : Fin 3) (i : Fin k) (hi : i∉E) (hp : (chosenSection hk W j i).Nonempty) :
      RealizesInventoryPiece (R j).val i (b j i) (M j i) := by
    simpa only [M,if_neg hi,if_pos hp] using basicPiece_realizes (R j).val i (b j i)
  have hbadm (j : Fin 3) (i : Fin k) (hp : (chosenSection hk W j i).Nonempty) :
      (b j i).admissible i (W j i) := by
    obtain ⟨p,hp⟩ := hp
    have hc := (section_clean hk (selectorErase W) j (rivals j).1 (rivals j).2 i hp).1
    have hE := eligible_of_clean W j i hc
    have hh := (section_horizon hk (selectorErase W) j (rivals j).1 (rivals j).2 i hp).1
    change W (rivals j).1 i ≠ W j i ∧ W (rivals j).2 i ≠ W j i ∧ Schedule.tripleDate i ∧
      ∀ p ∈ chosenSection hk W j i, Schedule.tripleDate p.1 ∧ Schedule.tripleDate p.2
    refine ⟨hE.1,hE.2,by simpa [Schedule.tripleDate] using hh,?_⟩
    intro p hp
    have hP := (section_horizon hk (selectorErase W) j (rivals j).1 (rivals j).2 i hp).2
    simpa [Schedule.tripleDate] using hP
  let B (j : Fin 3) : InventoryPieces (R j).val :=
    { piece := M j
      available := by
        intro i
        by_cases hi : i∈E
        · exact Or.inr ⟨W j,a j,rfl,⟨common_agreement W i hi _ _,common_agreement W i hi _ _⟩,ha j i hi⟩
        · by_cases hp : (chosenSection hk W j i).Nonempty
          · exact Or.inr ⟨W j,b j i,rfl,hbadm j i hp,hb j i hi hp⟩
          · simpa only [M,if_neg hi,if_neg hp] using hCavail j i
      earlier := by
        intro i x hx
        by_cases hi : i∈E
        · exact (((ha j i hi) x).mp hx).2.1
        · by_cases hp : (chosenSection hk W j i).Nonempty
          · exact (((hb j i hi hp) x).mp hx).2.1
          · exact hCprev j i x (by simpa only [M,if_neg hi,if_neg hp] using hx) }
  have hpieces (j : Fin 3) (i : Fin k) : (B j).piece i=∅ ∨
      ∃ p, RealizesInventoryPiece (R j).val i p ((B j).piece i) := by
    by_cases hi : i∈E
    · exact Or.inr ⟨a j,ha j i hi⟩
    · by_cases hp : (chosenSection hk W j i).Nonempty
      · exact Or.inr ⟨b j i,hb j i hi hp⟩
      · simpa only [B,M,if_neg hi,if_neg hp] using hCreal j i
  have hprice := full_inventory_price_ge_rival_budget hk' univ R B hcover (fun j _ i => hpieces j i)
  have hret := returned_subset_of_synchronous R Y B ha (by
    dsimp only
    intro j i hi x hx hall
    change i∉E at hi
    by_cases hp : (chosenSection hk W j i).Nonempty
    · exact chosen_opportunity_return hk R j i (B j) x hx hall (hb j i hi hp)
    · have hM := (mem_sdiff.mp (mem_filter.mp hx).1).1
      have hm : x ∈ C j i := by simpa only [B,M,if_neg hi,if_neg hp] using hM
      obtain ⟨l,_,hm⟩ := hCmiss j i x hm
      exact False.elim ((not_mem_opportunities_iff_misses _ _).mpr hm (hall l)))
  have hretMass := (mass_subset hret).trans ((inventory_mass_union_le _ _).trans
    (add_le_add (envelope_return_upper hk' W) (le_rfl : inventoryMass Y ≤ inventoryMass Y)))
  let extra (j : Fin 3) (i : Fin k) : ℚ :=
    (Schedule.r k)^4*Schedule.u i*((chosenSection hk W j i).card/(k:ℚ)^2)
  have hSlot (j : Fin 3) (i : Fin k) :
      baselineSlot W j i+(if i∈E then synchronousSlot W i else 0)+extra j i-12/(k:ℚ)-slotClipping hk W j i ≤
        effectiveInventoryRebate i (W j i) ((B j).piece i) := by
    have hc : 0 ≤ slotClipping hk W j i :=
      mul_nonneg (mul_nonneg (Schedule.lam_pos hk' i).le (Schedule.a_pos hk' i).le) (le_max_left _ _)
    by_cases hi : i∈E
    · have he : extra j i=0 := by simp [extra,chosen_section_empty_common hk W j i hi]
      have hS := synchronous_record_slot hk' hr hT R j i hi
      change synchronousSlot W i-12/(k:ℚ) ≤ _ at hS
      simpa only [B,M,basicRebate,if_pos hi,he,add_zero] using
        (show baselineSlot W j i+synchronousSlot W i-12/(k:ℚ)-slotClipping hk W j i ≤
          basicRebate (R j).val i (a j) by
          linarith only [hS,hc,baseline_nonpos_of_common hk' W j i hi])
    · rw [if_neg hi,add_zero]
      by_cases hp : (chosenSection hk W j i).Nonempty
      · simpa only [B,M,basicRebate,if_neg hi,if_pos hp] using selected_slot_rebate hk hr hT R j i hp
      · have hEmpty := not_nonempty_iff_eq_empty.mp hp
        have he : extra j i=0 := by simp [extra,hEmpty]
        have hA := basic_slot_rebate_lower hk' hr hT R j i
        change baselineSlot W j i ≤ _ at hA
        rw [he,add_zero]
        rw [show effectiveInventoryRebate i (W j i) ((B j).piece i) = bestBasicRebate univ R j i by
          simpa only [B,M,if_neg hi,if_neg hp] using hCval j i]
        linarith only [hA,hc,(show (0:ℚ)≤12/k by positivity)]
  have hkq : (k:ℚ) ≠ 0 := by positivity
  have hRow (j : Fin 3) :
      dateAverage univ (baselineSlot W j)+dateAverage E (synchronousSlot W)+dateAverage univ (extra j)-
      12/(k:ℚ)-dateAverage univ (slotClipping hk W j) ≤
        ∑ i, effectiveInventoryRebate i (W j i) ((B j).piece i)/(k:ℚ) := by
    have hs := div_le_div_of_nonneg_right (sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => hSlot j i)
      (Nat.cast_nonneg k : (0:ℚ) ≤ k)
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
      filter_mem_eq_of_subset (subset_univ E),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_div,sub_div,add_div,add_div] at hs
    simpa only [dateAverage,sum_div,mul_comm (k:ℚ),mul_div_cancel_right₀ _ hkq] using hs
  have hSum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => hRow j)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hSum
  have hx : (∑ j : Fin 3, dateAverage univ (extra j)) = asynchronousCredit hk W :=
    asynchronous_credit_sum hk W
  rw [hx,←finiteBaseline] at hSum
  rw [←jointHitGoods_eq_allHitGoods] at hprice
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hprice
  change 3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+
      (∑ j, ∑ i, effectiveInventoryRebate i (W j i) ((B j).piece i)/(k:ℚ))-
      3*(18/(k:ℚ)+2/(k:ℚ)^2)-inventoryMass (allHitReturned univ (fun j => (R j).val) B) ≤ coverPrice R at hprice
  change inventoryMass (allHitReturned univ (fun j => (R j).val) B) ≤
    synchronousRate W*dateDensity E+12/(k:ℚ)+inventoryMass Y at hretMass
  have hSync := sync_slot_average W
  have hRec := common_loss_after_recovery hk' W
  have hBase := finite_baseline_comparison hk' W
  have hErr : 3*(12/(k:ℚ))+3*(18/(k:ℚ)+2/(k:ℚ)^2)+12/(k:ℚ)+108/(k:ℚ)=
      210/(k:ℚ)+6/(k:ℚ)^2 := by ring
  change 3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+finiteNominalRebate k-
      finiteFullLoss true true W-(210/(k:ℚ)+6/(k:ℚ)^2)+asynchronousCredit hk W-inventoryMass Y-
      (∑ j : Fin 3, dateAverage univ (slotClipping hk W j)) ≤ coverPrice R
  unfold finiteFullLoss
  simp only [if_true]
  linarith only [hprice,hretMass,hSum,hSync,hRec,hBase,hErr]

private theorem section_density_bounds (hk : 500 ≤ k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    0 ≤ ((chosenSection hk W j i).card:ℝ)/(k:ℝ)^2 ∧
      ((chosenSection hk W j i).card:ℝ)/(k:ℝ)^2 ≤ 1 := by
  have h := card_le_univ (chosenSection hk W j i)
  rw [Fintype.card_prod,Fintype.card_fin,←pow_two] at h
  have hkq : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  exact ⟨by positivity,(div_le_one (sq_pos_of_pos hkq)).mpr (by exact_mod_cast h)⟩

private theorem triples_density_bounds (F : Finset (Fin 3 → Fin k)) (hk : 0 < k) :
    0 ≤ (F.card:ℝ)/(k:ℝ)^3 ∧ (F.card:ℝ)/(k:ℝ)^3 ≤ 1 := by
  have h := card_le_univ F
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  exact ⟨by positivity,(div_le_one (pow_pos (by exact_mod_cast hk) 3)).mpr (by exact_mod_cast h)⟩

theorem uniform_slot_clipping :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, 0 ≤ e k ∧
      ∀ (hk : 500 ≤ k) (q : ℕ) (W : Fin 3 → Construction.Path k q),
        2*commonFraction W+pairOnlyFraction W ≤ 3/500 →
        ∀ (j : Fin 3) (i : Fin k), (slotClipping hk W j i:ℝ) ≤ e k := by
  obtain ⟨a,ha,hA⟩ := uniform_async_rates
  obtain ⟨b,hb,hB⟩ := uniform_plateau_headroom
  let e (k : ℕ) := a k+max 0 (b k)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using ha.add ((tendsto_const_nhds (x := (0:ℝ))).max hb)
  refine ⟨e,he,?_⟩
  filter_upwards [hA,hB] with k hA hH
  have e0 : 0 ≤ e k := add_nonneg hA.1 (le_max_left _ _)
  refine ⟨e0,?_⟩
  intro hk q W hsmall j i
  have hk' : 1<k := by omega
  let u := Real.exp (-(i.val:ℝ)/k)
  let ρ := ((chosenSection hk W j i).card:ℝ)/(k:ℝ)^2
  let B := r^2*u*correction
  let n := prefixTwoRivalCount (W j) (W (rivals j).1) (W (rivals j).2) i
  have hρ := section_density_bounds hk W j i
  change 0 ≤ ρ ∧ ρ ≤ 1 at hρ
  have hM := (hA.2 q W hsmall).2 j i
  change (Schedule.w k:ℝ)^(n-2) ≤ B+a k at hM
  have hNom : (nominalSelected hk W j i:ℝ) ≤ ρ*B+a k := by
    have h := mul_le_mul_of_nonneg_left hM hρ.1
    have h' := mul_le_of_le_one_left hA.1 hρ.2
    unfold nominalSelected selectorNominalMass
    push_cast
    change ((chosenSection hk W j i).card:ℝ)*(1/(k:ℝ))^2*(Schedule.w k:ℝ)^(n-2) ≤ _
    rw [show ((chosenSection hk W j i).card:ℝ)*(1/(k:ℝ))^2 = ρ by unfold ρ; ring]
    linarith only [h,h']
  have harea := section_area_le hk (selectorErase W) (rival_distinct j).1 (rival_distinct j).2.1
    (rival_distinct j).2.2 i
  simp only [←neg_div] at harea
  change ρ ≤ (1+c/(2*r))*(1-u)/correction at harea
  have hpos : 0 < r := Real.exp_pos _
  have hcor : 0 < correction := Real.exp_pos _
  have hhead : ρ*B ≤ smoothHeadroom r 1 u := by
    calc
      _ ≤ (((1+c/(2*r))*(1-u))/correction)*B :=
        mul_le_mul_of_nonneg_right harea (by unfold B u; positivity)
      _ = _ := by
        unfold B smoothHeadroom c
        field_simp [hpos.ne',hcor.ne']
  have hc := hH i
  have hEx : (nominalSelected hk W j i:ℝ)-(plateauHeadroom i:ℝ) ≤ e k := by
    unfold e
    linarith only [hNom,hhead,hc,le_max_right 0 (b k)]
  have hDisc : 0 ≤ (Schedule.lam i:ℝ)*(Schedule.a i:ℝ) ∧ (Schedule.lam i:ℝ)*(Schedule.a i:ℝ) ≤ 1 := by
    have ha : 0 ≤ Schedule.a i := (Schedule.a_pos hk' i).le
    have ha1 : Schedule.a i ≤ 1 := (Schedule.a_le_r hk' i).trans
      (pow_le_one₀ (Schedule.w_pos hk').le (Schedule.w_lt_one (by omega)).le)
    have hQ : 0 ≤ Schedule.lam i*Schedule.a i ∧ Schedule.lam i*Schedule.a i ≤ 1 :=
      ⟨mul_nonneg (Schedule.lam_mem i).1 ha,(mul_le_of_le_one_right (Schedule.lam_mem i).1 ha1).trans (Schedule.lam_mem i).2⟩
    exact ⟨by exact_mod_cast hQ.1,by exact_mod_cast hQ.2⟩
  unfold slotClipping
  push_cast
  exact (mul_le_mul_of_nonneg_left (max_le e0 hEx) hDisc.1).trans (mul_le_of_le_one_left e0 hDisc.2)

private theorem uniform_async_coefficient :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, 0 ≤ e k ∧
      ∀ i : Fin k, |(Schedule.r k:ℝ)^4*(Schedule.u i:ℝ)-r^4*Real.exp (-(i.val:ℝ)/k)| ≤ e k := by
  obtain ⟨a,ha,hA⟩ := Schedule.uniform_survival_limit 1
  let e (k : ℕ) := |(Schedule.r k:ℝ)^4-r^4|+max 0 (a k)
  refine ⟨e,?_,?_⟩
  · have hPow : Tendsto (fun k => |(Schedule.r k:ℝ)^4-r^4|) atTop (𝓝 |r^4-r^4|) :=
      ((Schedule.tendsto_r.pow 4).sub_const (r^4)).abs
    rw [sub_self,abs_zero] at hPow
    have hMax : Tendsto (fun k => max 0 (a k)) atTop (𝓝 0) := by
      simpa only [max_self] using (tendsto_const_nhds (x := (0:ℝ))).max ha
    simpa only [e,add_zero] using hPow.add hMax
  · filter_upwards [hA,eventually_ge_atTop 2] with k hA hk
    have he : 0 ≤ e k := add_nonneg (abs_nonneg _) (le_max_left _ _)
    refine ⟨he,?_⟩
    intro i
    have hk' : 1<k := hk
    let u := Real.exp (-(i.val:ℝ)/k)
    have hu : 0 ≤ u ∧ u ≤ 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩
    have hR : 0 ≤ (Schedule.r k:ℝ)^4 ∧ (Schedule.r k:ℝ)^4 ≤ 1 := by
      have h0 : 0 ≤ Schedule.r k := pow_nonneg (Schedule.w_pos hk').le _
      have h1 : Schedule.r k ≤ 1 := pow_le_one₀ (Schedule.w_pos hk').le (Schedule.w_lt_one (by omega)).le
      exact ⟨by exact_mod_cast pow_nonneg h0 4,by exact_mod_cast pow_le_one₀ h0 h1 (n := 4)⟩
    have hU : |(Schedule.u i:ℝ)-u| ≤ max 0 (a k) := by
      have h := hA i.val (by have hi := i.isLt; omega)
      simp only [Schedule.u,Rat.cast_pow]
      exact h.trans (le_max_right _ _)
    change |(Schedule.r k:ℝ)^4*(Schedule.u i:ℝ)-r^4*u| ≤ _
    have heq : (Schedule.r k:ℝ)^4*(Schedule.u i:ℝ)-r^4*u =
        (Schedule.r k:ℝ)^4*((Schedule.u i:ℝ)-u)+((Schedule.r k:ℝ)^4-r^4)*u := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hR.1,abs_of_nonneg hu.1]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hR.2).trans hU)
      (mul_le_of_le_one_right (abs_nonneg _) hu.2)).trans_eq (add_comm _ _)

private theorem selected_coefficient_sum_lower (hk : 0 < k) (F : Finset (Fin 3 → Fin k)) {e : ℝ}
    (he : 0 ≤ e) (h : ∀ i : Fin k, |(Schedule.r k:ℝ)^4*(Schedule.u i:ℝ)-r^4*Real.exp (-(i.val:ℝ)/k)| ≤ e) :
    r^4*(∑ p ∈ F, ∑ j : Fin 3, Real.exp (-((p j).val:ℝ)/k))/(k:ℝ)^3-3*e ≤
      (Schedule.r k:ℝ)^4*(∑ p ∈ F, ∑ j : Fin 3, (Schedule.u (p j):ℝ))/(k:ℝ)^3 := by
  have hcard := (triples_density_bounds F hk).2
  have hP (p : Fin 3 → Fin k) :
      (∑ j : Fin 3, (r^4*Real.exp (-((p j).val:ℝ)/k)-e)) ≤
        ∑ j : Fin 3, (Schedule.r k:ℝ)^4*(Schedule.u (p j):ℝ) := by
    apply sum_le_sum
    intro j _
    linarith only [(abs_le.mp (h (p j))).1]
  have hS := sum_le_sum (s := F) fun p _ => hP p
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum] at hS
  have hKr : 0 < (k:ℝ)^3 := pow_pos (by exact_mod_cast hk) _
  have hD := div_le_div_of_nonneg_right hS hKr.le
  rw [sub_div] at hD
  have hErr : ((F.card:ℝ)*(3*e))/(k:ℝ)^3 ≤ 3*e := by
    calc
      _ = 3*e*((F.card:ℝ)/(k:ℝ)^3) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hcard
  linarith only [hD,hErr]

theorem uniform_selected_net_credit :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ (hk : 500 ≤ k) (q : ℕ) (W : Fin 3 → Construction.Path k q),
        commonFraction W ≤ 1/500 → pairOnlyFraction W ≤ 1/500 →
        beta-e k ≤ (asynchronousCredit hk W:ℝ)- (inventoryMass (soleTripleGoods W (chosenTriples hk W)):ℝ)-
          ((∑ j : Fin 3, dateAverage univ (slotClipping hk W j) : ℚ):ℝ) := by
  obtain ⟨ec,hc,hC⟩ := uniform_slot_clipping
  obtain ⟨em,hm,hM⟩ := uniform_async_rates
  obtain ⟨eu,hu,hU⟩ := uniform_async_coefficient
  let e (k : ℕ) := 3*ec k+em k+3*eu k+9/k
  refine ⟨e,?_,?_⟩
  · have hInv := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (9:ℝ)
    simpa [e,div_eq_mul_inv] using ((((hc.const_mul (3:ℝ)).add hm).add (hu.const_mul (3:ℝ))).add hInv)
  · filter_upwards [hC,hM,hU,eventual_selector_gain] with k hC hM hU hGain
    intro hk q W hx hy
    have hk' : 0<k := by omega
    have hkq : 0 < (k:ℝ) := by exact_mod_cast hk'
    have hsmall : 2*commonFraction W+pairOnlyFraction W ≤ 3/500 := by linarith only [hx,hy]
    let F := chosenTriples hk W
    let D := selectorErase W
    have hD : ((D.card:ℝ)/k) ≤ 2/500 := by
      unfold D selectorErase
      rw [card_union_of_disjoint (common_pair_disjoint W)]
      push_cast
      rw [add_div]
      change commonFraction W+pairOnlyFraction W ≤ _
      linarith only [hx,hy]
    have hκ := hGain hk D hD
    change beta < r^3*((∑ p ∈ F, kernel (((p 0).val:ℝ)/k) (((p 1).val:ℝ)/k) (((p 2).val:ℝ)/k))/(k:ℝ)^3) at hκ
    have hκε : r^3*((∑ p ∈ F, kernel (((p 0).val:ℝ)/k) (((p 1).val:ℝ)/k) (((p 2).val:ℝ)/k))/(k:ℝ)^3) =
        r^4*(∑ p ∈ F, ∑ j : Fin 3, Real.exp (-((p j).val:ℝ)/k))/(k:ℝ)^3 -
          ((F.card:ℝ)/(k:ℝ)^3)*(r^3*correction) := by
      simp only [kernel,Fin.sum_univ_three,←neg_div,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      ring
    rw [hκε] at hκ
    have hCredit := selected_coefficient_sum_lower hk' F hU.1 hU.2
    have hCredit' : r^4*(∑ p ∈ F, ∑ j : Fin 3, Real.exp (-((p j).val:ℝ)/k))/(k:ℝ)^3-3*eu k ≤
        (asynchronousCredit hk W:ℝ) := by
      unfold asynchronousCredit
      push_cast
      exact hCredit
    have hRetRat := (abs_le.mp (soleTriple_mass_approx hk' W F
      (fun p hp j => clean_date_injective W (p j) (selected_clean hk D hp j)))).2
    have hRet := (Rat.cast_le (K := ℝ)).mpr hRetRat
    push_cast at hRet
    have hRet' : (inventoryMass (soleTripleGoods W F):ℝ) ≤
        (F.card:ℝ)/(k:ℝ)^3*(r^3*correction)+em k+9/k := by
      let w := (Schedule.w k:ℝ)
      have hR : w^(overlapTestCount univ W-3) ≤ r^3*correction+em k := (hM.2 q W hsmall).1
      have hρ := triples_density_bounds F hk'
      have h := mul_le_mul_of_nonneg_left hR hρ.1
      have hm := mul_le_of_le_one_left hM.1 hρ.2
      have hId : (F.card:ℝ)*(1/(k:ℝ))^3=(F.card:ℝ)/(k:ℝ)^3 := by ring
      rw [hId] at hRet
      linarith only [hRet,h,hm]
    have hClipAvg (j : Fin 3) : (dateAverage univ (slotClipping hk W j):ℝ) ≤ ec k := by
      unfold dateAverage
      push_cast
      apply (div_le_iff₀ hkq).mpr
      calc
        _ ≤ ∑ _i : Fin k, ec k := sum_le_sum fun i _ => hC.2 hk q W hsmall j i
        _ = _ := by simp [nsmul_eq_mul,mul_comm]
    have hClip : ((∑ j : Fin 3, dateAverage univ (slotClipping hk W j) : ℚ):ℝ) ≤ 3*ec k := by
      push_cast
      exact (sum_le_sum fun j _ => hClipAvg j).trans_eq (by simp [nsmul_eq_mul])
    unfold e
    linarith only [hκ,hCredit',hRet',hClip]

theorem uniform_full_three_small_of_shortfall
    (hcheck : ∀ x y : ℝ, x ∈ Set.Icc 0 (1/500) → y ∈ Set.Icc 0 (1/500) →
      ThreeRecords.shortfall true true x y ≤ 0) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover) →
      let W (j : Fin 3) := (R j).val.witness
      commonFraction W ≤ 1/500 → pairOnlyFraction W ≤ 1/500 →
      G+3*b₂-e k ≤ (coverPrice R:ℝ) := by
  obtain ⟨eLoss,hLoss,hLosses⟩ := uniform_three_full_loss_comparison
  obtain ⟨eHit,hHit,hHits⟩ := uniform_jointHit_and_near_limit (ι := Fin 3) 3
  obtain ⟨eNet,hNet,hNets⟩ := uniform_selected_net_credit
  let e (k : ℕ) := 3*|(Schedule.opening k:ℝ)-opening|+3*|(Schedule.c k:ℝ)-c|+
    |(finiteNominalRebate k:ℝ)-(3*(Z+dbar)+6*H)|+eHit k+eLoss k+210/k+6/(k:ℝ)^2+eNet k
  refine ⟨e,?_,?_⟩
  · have h₁ := (Schedule.tendsto_opening.sub_const opening).abs.const_mul (3:ℝ)
    have h₂ := (c_limit.sub_const c).abs.const_mul (3:ℝ)
    have h₃ := (nominal_rebate_limit.sub_const (3*(Z+dbar)+6*H)).abs
    have hInv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h₄ := hInv.const_mul (210:ℝ)
    have h₅ := (hInv.pow 2).const_mul (6:ℝ)
    simpa [e,div_eq_mul_inv,inv_pow] using
      (((((((h₁.add h₂).add h₃).add hHit).add hLoss).add h₄).add h₅).add hNet)
  · filter_upwards [hLosses,hHits,hNets,Schedule.eventually_slice_parameters,eventually_ge_atTop 500]
      with k hLo hHi hNet hp hk q R hcover
    have hk₀ : 0<k := by omega
    let W (j : Fin 3) := (R j).val.witness
    change commonFraction W ≤ 1/500 → pairOnlyFraction W ≤ 1/500 → _
    intro hx hy
    have hh := (abs_le.mp (hHi q univ W univ_nonempty (by simp)).1).1
    rw [three_exponential_jointHit hk₀] at hh
    have hhit : -eHit k ≤ (inventoryMass (jointHitGoods univ W):ℝ)-(c^3+hitExcess W) := by
      unfold hitExcess
      linarith only [hh]
    have hFin := (Rat.cast_le (K := ℝ)).mpr (finite_selected_cover_bound hk hp.2.1 hp.2.2 R hcover)
    have hFin' : 3*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+(inventoryMass (jointHitGoods univ W):ℝ)+
        (finiteNominalRebate k:ℝ)-(finiteFullLoss true true W:ℝ)-(210/(k:ℝ)+6/(k:ℝ)^2)+
        (asynchronousCredit hk W:ℝ)-(inventoryMass (soleTripleGoods W (chosenTriples hk W)):ℝ)-
        (∑ j : Fin 3, (dateAverage univ (slotClipping hk W j):ℝ)) ≤ (coverPrice R:ℝ) := by
      push_cast at hFin ⊢
      exact hFin
    have ho := neg_abs_le ((Schedule.opening k:ℝ)-opening)
    have hc := le_abs_self ((Schedule.c k:ℝ)-c)
    have hn := neg_abs_le ((finiteNominalRebate k:ℝ)-(3*(Z+dbar)+6*H))
    have hShort := ideal_three_loss_le_checked_flags hk₀ W true true
    have hStep := hLo q W true true
    simp only [if_true] at hShort hStep
    obtain ⟨hx₀,hy₀,_⟩ := empirical_fractions_triangle (W := W) hk₀
    have hEnd := hcheck _ _ ⟨hx₀,hx⟩ ⟨hy₀,hy⟩
    have hCredit := hNet hk q W hx hy
    push_cast at hCredit
    have hNom := nominal_three_at_opening
    unfold nominalThreeBudget at hNom
    unfold e
    linarith only [hFin',ho,hc,hn,hhit,hShort,hStep,hEnd,hCredit,hNom]

theorem uniform_full_three_of_shortfall
    (houtside : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → (1/500<x ∨ 1/500<y) →
      ∃ sync rec : Bool, ThreeRecords.AdmissibleFlags sync rec x y ∧ ThreeRecords.shortfall sync rec x y ≤ -beta)
    (hsmall : ∀ x y : ℝ, x ∈ Set.Icc 0 (1/500) → y ∈ Set.Icc 0 (1/500) →
      ThreeRecords.shortfall true true x y ≤ 0) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover) →
      G+3*b₂-e k ≤ (coverPrice R:ℝ) := by
  obtain ⟨a,ha,hA⟩ := uniform_full_three_outside_of_shortfall houtside
  obtain ⟨b,hb,hB⟩ := uniform_full_three_small_of_shortfall hsmall
  refine ⟨fun k => max (a k) (b k),by simpa only [max_self] using ha.max hb,?_⟩
  filter_upwards [hA,hB] with k hA hB q R hcover
  let W (j : Fin 3) := (R j).val.witness
  by_cases h : 1/500<commonFraction W ∨ 1/500<pairOnlyFraction W
  · exact (sub_le_sub_left (le_max_left _ _) _).trans (hA q R hcover h)
  · have hx : commonFraction W ≤ 1/500 := not_lt.mp (fun hx => h (Or.inl hx))
    have hy : pairOnlyFraction W ≤ 1/500 := not_lt.mp (fun hy => h (Or.inr hy))
    exact (sub_le_sub_left (le_max_right _ _) _).trans (hB q R hcover hx hy)

end
end SubadditiveProphet.Budgets.ThreeInventory
