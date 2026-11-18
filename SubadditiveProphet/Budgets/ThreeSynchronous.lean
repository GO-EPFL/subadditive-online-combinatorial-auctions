import SubadditiveProphet.Budgets.ThreeInventory
import SubadditiveProphet.Construction.SynchronousEnvelope

/-! Synchronous rebates and the one-sale return for three records. -/
namespace SubadditiveProphet.Budgets.ThreeInventory
open Finset Filter Topology Construction ThreeAnalytic CommonPartition
open scoped BigOperators
noncomputable section

attribute [local instance 10] Classical.propDecidable

variable {k q : ℕ}

def earlyBoost (i : Fin k) : ℚ := if Schedule.early i then Schedule.boost k else 0

private theorem boost_nonneg (hk : 1 < k) : 0 ≤ Schedule.boost k := by
  have hw := (Schedule.w_pos hk).le
  have hw' := (Schedule.w_lt_one (show 0 < k by omega)).le
  have he : Schedule.expT k ≤ 1 := pow_le_one₀ hw hw'
  have he' : 0 ≤ Schedule.expT k := pow_nonneg hw _
  have hc := Schedule.c_nonneg (show 0 < k by omega)
  unfold Schedule.boost Schedule.r
  exact mul_nonneg (by positivity) (sub_nonneg.mpr he)

private theorem earlyBoost_nonneg (hk : 1 < k) (i : Fin k) : 0 ≤ earlyBoost i := by
  unfold earlyBoost
  split_ifs
  · exact boost_nonneg hk
  · rfl

private theorem earlyBoost_le_j (hk : 1 < k) (i : Fin k) : earlyBoost i ≤ Schedule.j i := by
  have hu := sub_nonneg.mpr (Schedule.u_le_one hk i)
  have hu' : 0 ≤ Schedule.u i := pow_nonneg (Schedule.w_pos hk).le _
  have hr : 0 ≤ Schedule.r k := pow_nonneg (Schedule.w_pos hk).le _
  have hc := Schedule.c_nonneg (show 0 < k by omega)
  unfold earlyBoost Schedule.j
  exact le_add_of_nonneg_left (by positivity)

/-- A lower bound on discounted mass can use the small linear segment
when the actual mass extends past that segment. -/
theorem synchronous_capped_rebate (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (i : Fin k) {mass target err : ℚ} (herr : 0 ≤ err)
    (hlo : Schedule.r k*(Schedule.lam i*Schedule.a i) ≤ target)
    (hhi : target ≤ Schedule.lam i*Schedule.a i) (hm : target-err ≤ Schedule.lam i*mass) :
    (2 * Schedule.a i-(Schedule.a i)^2)*target+Schedule.r k*earlyBoost i-err ≤
      Schedule.rebate i mass := by
  have hl := Schedule.lam_pos hk i
  have ha := Schedule.a_pos hk i
  have hla := mul_pos hl ha
  have hr₀ : 0 ≤ Schedule.r k := pow_nonneg (Schedule.w_pos hk).le _
  have ht : 0 ≤ target := (mul_nonneg hr₀ hla.le).trans hlo
  have hsmall : target/Schedule.lam i ≤ Schedule.a i := (div_le_iff₀ hl).mpr (by simpa only [mul_comm] using hhi)
  have hmass : target/Schedule.lam i-err/Schedule.lam i ≤ mass := by
    rw [← sub_div]
    exact (div_le_iff₀ hl).mpr (by simpa only [mul_comm] using hm)
  have hb := Schedule.rebate_lower_after_mass_error hk hr hT i (div_nonneg herr hl.le) hmass
  rw [mul_comm (Schedule.lam i),div_mul_cancel₀ _ hl.ne'] at hb
  have heq : Schedule.rebate i (target/Schedule.lam i) =
      (2*Schedule.a i-(Schedule.a i)^2)*target+(target/(Schedule.lam i*Schedule.a i))*Schedule.j i := by
    simp only [Schedule.rebate,hsmall,if_true,Schedule.z]
    field_simp [hl.ne',ha.ne']
  have hratio : Schedule.r k ≤ target/(Schedule.lam i*Schedule.a i) := (le_div_iff₀ hla).mpr hlo
  have hj : Schedule.r k*earlyBoost i ≤ target/(Schedule.lam i*Schedule.a i)*Schedule.j i :=
    (mul_le_mul_of_nonneg_right hratio (earlyBoost_nonneg hk i)).trans
      (mul_le_mul_of_nonneg_left (earlyBoost_le_j hk i) (div_nonneg ht hla.le))
  linarith only [hb,heq,hj]

private def rotated (j : Fin 3) : Fin 3 → Fin 3 := ![j,(rivals j).1,(rivals j).2]

private theorem rotated_surjective (j : Fin 3) : Function.Surjective (rotated j) :=
  (by decide : ∀ j : Fin 3, Function.Surjective (rotated j)) j

private theorem rotated_witness (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    (![W j,W (rivals j).1,W (rivals j).2] : Fin 3 → Construction.Path k q) = W ∘ rotated j := by
  funext l
  fin_cases l <;> rfl

private theorem rotated_overlap (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    overlapTestCount univ (W ∘ rotated j) = overlapTestCount univ W := by
  have he (i : Fin k) : (univ : Finset (Fin 3)).image (fun l => W (rotated j l) i) = univ.image (fun l => W l i) := by
    change univ.image ((fun l => W l i) ∘ rotated j) = _
    rw [← image_image]
    exact congrArg (Finset.image (fun l => W l i)) (image_univ_of_surjective (rotated_surjective j))
  unfold overlapTestCount
  exact sum_congr rfl (fun i _ => congrArg Finset.card (he i))

private theorem synchronous_dates_eq (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    synchronousOverlapDates (W j) (W (rivals j).1) (W (rivals j).2) = commonDates W ∪ pairDates W := by
  ext i
  simp only [synchronousOverlapDates,commonDates,pairDates,mem_union,mem_filter,mem_univ,true_and,allSame,pairOnly]
  fin_cases j <;> simp [rivals,eq_comm] <;> tauto

def synchronousTarget (W : Fin 3 → Construction.Path k q) : ℚ :=
  (Schedule.w k)^(3*k-(commonDates W).card-1)

def synchronousRate (W : Fin 3 → Construction.Path k q) : ℚ :=
  (Schedule.w k)^(overlapTestCount univ W-1)

private theorem envelope_exponent (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k)
    (hi : i ∈ commonDates W) :
    synchronousEnvelopeCount (W j) (W (rivals j).1) (W (rivals j).2) i+1 = overlapTestCount univ W := by
  rw [synchronousEnvelopeCount_eq_overlap _ _ _ i (common_agreement W i hi _ _) (common_agreement W i hi _ _),
    rotated_witness,rotated_overlap]

private theorem target_exponent (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k)
    (hi : i ∈ commonDates W) :
    synchronousEnvelopeCount (W j) (W (rivals j).1) (W (rivals j).2) i+
       (synchronousOverlapDates (W j) (W (rivals j).1) (W (rivals j).2)).card = 3*k-(commonDates W).card-1 := by
  have h := envelope_exponent W j i hi
  have hE := all_test_count W
  have hN : overlapTestCount univ W+2*(commonDates W).card+(pairDates W).card=3*k := by
    exact_mod_cast (show (overlapTestCount univ W:ℝ)+2*(commonDates W).card+(pairDates W).card=3*k by linarith only [hE])
  rw [synchronous_dates_eq,card_union_of_disjoint (common_pair_disjoint W)]
  omega

private theorem target_bracket (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    Schedule.r k*(Schedule.lam i*Schedule.a i) ≤ synchronousTarget W ∧
      synchronousTarget W ≤ Schedule.lam i*Schedule.a i := by
  have h := i.isLt
  have hCard : (commonDates W).card ≤ k := by simpa using card_le_univ (commonDates W)
  have he : Schedule.lam i*Schedule.a i = (Schedule.w k)^(2*k-1) := by
    unfold Schedule.lam Schedule.a Schedule.r Schedule.u
    simp only [← pow_add]
    congr 1
    omega
  rw [he,Schedule.r,← pow_add]
  unfold synchronousTarget
  exact ⟨pow_le_pow_of_le_one (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le (by omega),
    pow_le_pow_of_le_one (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le (by omega)⟩

theorem synchronous_record_slot (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k)
    (hi : i ∈ commonDates (fun l => (R l).val.witness)) :
    let W (l : Fin 3) := (R l).val.witness
    (2*Schedule.a i-(Schedule.a i)^2)*synchronousTarget W+Schedule.r k*earlyBoost i-12/(k:ℚ) ≤
      basicRebate (R j).val i (.synchronous (W (rivals j).1) (W (rivals j).2)) := by
  let W (l : Fin 3) := (R l).val.witness
  let A := basicPiece (R j).val i (.synchronous (W (rivals j).1) (W (rivals j).2))
  have hA := basicPiece_realizes (R j).val i (.synchronous (W (rivals j).1) (W (rivals j).2))
  have hsub : A ⊆ CommonPartition.slice (W j i) i := fun x hx => CommonPartition.mem_slice.mpr ((hA x).mp hx).1
  have hm := (synchronous_lambda_mass_bounds (R j).val (W (rivals j).1) (W (rivals j).2) i hk A hA).1
  change (Schedule.w k)^(synchronousEnvelopeCount (W j) (W (rivals j).1) (W (rivals j).2) i)*
    (Schedule.w k)^(synchronousOverlapDates (W j) (W (rivals j).1) (W (rivals j).2)).card-12/(k:ℚ) ≤ _ at hm
  rw [← pow_add,target_exponent W j i hi] at hm
  change synchronousTarget W-12/(k:ℚ) ≤ _ at hm
  change _ ≤ effectiveInventoryRebate i (W j i) A
  rw [effectiveInventoryRebate_eq_schedule hk hr hT i _ A hsub]
  exact synchronous_capped_rebate hk hr hT i (by positivity) (target_bracket hk W i).1 (target_bracket hk W i).2 hm

private theorem envelope_independent (W : Fin 3 → Construction.Path k q) (i : Fin k)
    (hi : i ∈ commonDates W) (j : Fin 3) :
    synchronousEnvelope (W j) (W (rivals j).1) (W (rivals j).2) i =
      synchronousEnvelope (W 0) (W 1) (W 2) i := by
  ext x
  have hc (j : Fin 3) : W j i = W 0 i := common_agreement W i hi _ _
  simp only [synchronousEnvelope,mem_filter,CommonPartition.mem_slice,hc]
  fin_cases j <;> simp [rivals] <;> tauto

theorem mass_subset {A B : Finset (Good k q)} (h : A ⊆ B) : inventoryMass A ≤ inventoryMass B :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (Nat.cast_nonneg _)

private theorem mass_biUnion_le {ι : Type} (J : Finset ι) (A : ι → Finset (Good k q)) :
    inventoryMass (J.biUnion A) ≤ ∑ j ∈ J, inventoryMass (A j) := by
  classical
  unfold inventoryMass
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (Nat.cast_nonneg _)

theorem envelope_return_upper (hk : 1 < k) (W : Fin 3 → Construction.Path k q) :
    inventoryMass ((commonDates W).biUnion (fun i => synchronousEnvelope (W 0) (W 1) (W 2) i)) ≤
      synchronousRate W*dateDensity (commonDates W)+12/(k:ℚ) := by
  classical
  let E := commonDates W
  let S := fun i => synchronousEnvelope (W 0) (W 1) (W 2) i
  let f := synchronousRate W
  have hi (i : Fin k) (hi : i∈E) : inventoryMass (S i) ≤ (f+12/(k:ℚ))/(k:ℚ) := by
    rw [inventoryMass_eq_sliceMass_div i (W 0 i)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := (abs_le.mp (synchronousEnvelope_mass_approx (W 0) (W 1) (W 2) i
      (common_agreement W i hi 1 0) (common_agreement W i hi 2 0))).2
    have hh := envelope_exponent W 0 i hi
    change synchronousEnvelopeCount (W 0) (W 1) (W 2) i+1 = _ at hh
    have hx : synchronousEnvelopeCount (W 0) (W 1) (W 2) i = overlapTestCount univ W-1 := by omega
    rw [hx] at h
    unfold f synchronousRate
    linarith only [h]
  have hcard : (E.card:ℚ) ≤ k := by exact_mod_cast (show E.card ≤ k by simpa using card_le_univ E)
  have hkq : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have herr : 0 ≤ 12/(k:ℚ) := by positivity
  calc
    _ ≤ ∑ i ∈ E, inventoryMass (S i) := mass_biUnion_le E S
    _ ≤ ∑ _i ∈ E, (f+12/(k:ℚ))/(k:ℚ) := sum_le_sum hi
    _ = f*dateDensity E + (12/(k:ℚ))*dateDensity E := by
      unfold dateDensity
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hd : dateDensity E ≤ 1 := (div_le_one hkq).mpr hcard
      linarith only [mul_le_of_le_one_right herr hd]

private theorem best_zero_on_common (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k)
    (hi : i ∈ commonDates (fun l => (R l).val.witness)) : bestBasicRebate univ R j i = 0 := by
  classical
  have hempty : basicRivals univ R j i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact (mem_filter.mp hl).2 (common_agreement (fun l => (R l).val.witness) i hi l j)
  simp [bestBasicRebate,basicOptions,basicPairs,hempty]

def synchronousSlot (W : Fin 3 → Construction.Path k q) (i : Fin k) : ℚ :=
  (2*Schedule.a i-(Schedule.a i)^2)*synchronousTarget W+Schedule.r k*earlyBoost i

theorem returned_subset_of_synchronous (R : Fin 3 → RegularRecord k q) (X : Finset (Good k q))
    (B : ∀ j, InventoryPieces (R j).val)
    (hsync : let W (j : Fin 3) := (R j).val.witness; ∀ j i, i ∈ commonDates W →
      RealizesInventoryPiece (R j).val i (.synchronous (W (rivals j).1) (W (rivals j).2)) ((B j).piece i))
    (hother : let W (j : Fin 3) := (R j).val.witness; ∀ j i, i ∉ commonDates W →
      ∀ x ∈ (B j).chargeAt i, (∀ l : Fin 3, x ∈ opportunities (R l).val) → x ∈ X) :
    let W (j : Fin 3) := (R j).val.witness
    allHitReturned univ (fun j => (R j).val) B ⊆
      ((commonDates W).biUnion (fun i => synchronousEnvelope (W 0) (W 1) (W 2) i)) ∪ X := by
  classical
  let W (j : Fin 3) := (R j).val.witness
  change allHitReturned univ (fun j => (R j).val) B ⊆ _
  intro x hx
  unfold allHitReturned at hx
  simp only [Finset.mem_filter,mem_univ,true_and,true_implies] at hx
  obtain ⟨hall,hused⟩ := hx
  obtain ⟨j,hj⟩ := hused
  obtain ⟨i,_,hp⟩ := mem_biUnion.mp hj
  by_cases hi : i ∈ commonDates W
  · apply mem_union_left
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rw [← envelope_independent W i hi j]
    exact synchronousCharge_subset_envelope (R j).val _ _ i
      (common_agreement W i hi _ _) (common_agreement W i hi _ _) (B j) (hsync j i hi) hp
  · exact mem_union_right _ (hother j i hi x hp hall)

/-- Total signed credit of the synchronous pieces. The estimate subtracts
the union of goods for which the full-cover argument returns one sale. -/
theorem synchronous_cover_price (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 3 → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover)) :
    let W (j : Fin 3) := (R j).val.witness
    3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+
      (∑ j, averageBasicRebate univ R j)+3*dateAverage (commonDates W) (synchronousSlot W)-
      synchronousRate W*dateDensity (commonDates W)-(102/(k:ℚ)+6/(k:ℚ)^2) ≤
      ∑ j : Fin 3, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  let W (j : Fin 3) := (R j).val.witness
  let E := commonDates W
  let p (j : Fin 3) := RivalPiece.synchronous (W (rivals j).1) (W (rivals j).2)
  choose A hAavail hAprev hAreal hAmiss hAval using fun j i => best_basic_attained hk univ R j i
  let M (j : Fin 3) (i : Fin k) := if i∈E then basicPiece (R j).val i (p j) else A j i
  have hsync (j : Fin 3) (i : Fin k) (hi : i∈E) : RealizesInventoryPiece (R j).val i (p j) (M j i) := by
    simpa only [M,if_pos hi] using basicPiece_realizes (R j).val i (p j)
  let B (j : Fin 3) : InventoryPieces (R j).val :=
    { piece := M j
      available := by
        intro i
        by_cases hi : i∈E
        · exact Or.inr ⟨W j,p j,rfl,⟨common_agreement W i hi _ _,common_agreement W i hi _ _⟩,hsync j i hi⟩
        · simpa only [M,if_neg hi] using hAavail j i
      earlier := by
        intro i x hx
        by_cases hi : i∈E
        · exact (((hsync j i hi) x).mp hx).2.1
        · exact hAprev j i x (by simpa only [M,if_neg hi] using hx) }
  have hparts (j : Fin 3) (i : Fin k) : (B j).piece i = ∅ ∨
      ∃ a, RealizesInventoryPiece (R j).val i a ((B j).piece i) := by
    by_cases hi : i∈E
    · exact Or.inr ⟨p j,hsync j i hi⟩
    · simpa only [B,M,if_neg hi] using hAreal j i
  have h := full_inventory_price_ge_rival_budget hk univ R B hcover (fun j _ i => hparts j i)
  have hret' := returned_subset_of_synchronous R ∅ B hsync (by
    dsimp only
    intro j i hi x hp hall
    change i ∉ E at hi
    have hm : x ∈ A j i := by
      simpa only [B,M,if_neg hi] using (mem_sdiff.mp (mem_filter.mp hp).1).1
    obtain ⟨l,_,hmiss⟩ := hAmiss j i x hm
    exact False.elim ((not_mem_opportunities_iff_misses _ _).mpr hmiss (hall l)))
  have hret : allHitReturned univ (fun j => (R j).val) B ⊆
      E.biUnion (fun i => synchronousEnvelope (W 0) (W 1) (W 2) i) := by
    simpa only [union_empty] using hret'
  have hreturns := (mass_subset hret).trans (envelope_return_upper hk W)
  have hslot (j : Fin 3) (i : Fin k) :
      bestBasicRebate univ R j i+(if i∈E then synchronousSlot W i else 0)-12/(k:ℚ) ≤
        effectiveInventoryRebate i (W j i) ((B j).piece i) := by
    by_cases hi : i∈E
    · rw [best_zero_on_common R j i hi,if_pos hi,zero_add]
      simpa only [synchronousSlot,B,M,if_pos hi,basicRebate] using synchronous_record_slot hk hr hT R j i hi
    · rw [if_neg hi,add_zero]
      exact (sub_le_self _ (by positivity)).trans_eq (by simpa only [B,M,if_neg hi] using (hAval j i).symm)
  have hkq : (k:ℚ) ≠ 0 := by positivity
  have hrow (j : Fin 3) :
      averageBasicRebate univ R j+dateAverage E (synchronousSlot W)-12/(k:ℚ) ≤
        ∑ i, effectiveInventoryRebate i (W j i) ((B j).piece i)/(k:ℚ) := by
    have hs := div_le_div_of_nonneg_right (sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => hslot j i)
      (Nat.cast_nonneg k : (0:ℚ) ≤ k)
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_of_subset (subset_univ E),
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,add_div] at hs
    simpa only [averageBasicRebate,dateAverage,sum_div,mul_comm (k:ℚ),mul_div_cancel_right₀ _ hkq] using hs
  have hsum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => hrow j)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hsum
  rw [← jointHitGoods_eq_allHitGoods] at h
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  change 3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+
    (∑ j, ∑ i, effectiveInventoryRebate i (W j i) ((B j).piece i)/(k:ℚ))-
    3*(18/(k:ℚ)+2/(k:ℚ)^2)-inventoryMass (allHitReturned univ (fun j => (R j).val) B) ≤ _ at h
  have hErr : 3*(12/(k:ℚ))+3*(18/(k:ℚ)+2/(k:ℚ)^2)+12/(k:ℚ)=102/(k:ℚ)+6/(k:ℚ)^2 := by ring
  change 3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+
      (∑ j, averageBasicRebate univ R j)+3*dateAverage E (synchronousSlot W)-
      synchronousRate W*dateDensity E-(102/(k:ℚ)+6/(k:ℚ)^2) ≤ _
  linarith only [h,hreturns,hsum,hErr]

def finiteSynchronousCredit (W : Fin 3 → Construction.Path k q) : ℚ :=
  3*synchronousTarget W*(2*Schedule.r k*finiteFirstMoment (commonDates W)-
    (Schedule.r k)^2*finiteSecondMoment (commonDates W)) - synchronousRate W*dateDensity (commonDates W)

def finiteEarlyRecovery (W : Fin 3 → Construction.Path k q) : ℚ :=
  3*Schedule.r k*Schedule.boost k*dateDensity (commonDates W)

theorem sync_slot_average (W : Fin 3 → Construction.Path k q) :
    3*dateAverage (commonDates W) (synchronousSlot W)-synchronousRate W*dateDensity (commonDates W) =
      finiteSynchronousCredit W+3*Schedule.r k*dateAverage (commonDates W) earlyBoost := by
  unfold dateAverage synchronousSlot finiteSynchronousCredit finiteFirstMoment finiteSecondMoment
  unfold dateAverage Schedule.a
  rw [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib]
  simp_rw [mul_pow,←mul_assoc,←mul_sum]
  ring

theorem common_loss_after_recovery (hk : 1 < k) (W : Fin 3 → Construction.Path k q) :
    rawCommonLoss W-3*Schedule.r k*dateAverage (commonDates W) earlyBoost ≤
      finiteCommonLoss W-finiteEarlyRecovery W := by
  let E := commonDates W
  let R := Schedule.r k
  have hf (i : Fin k) : Schedule.j i = R^3*Schedule.c k/2*(Schedule.u i-(Schedule.u i)^2)+earlyBoost i := by
    unfold Schedule.j earlyBoost R
    ring
  have hJ : dateAverage E Schedule.j = R^3*Schedule.c k/2*(finiteFirstMoment E-finiteSecondMoment E)+
      dateAverage E earlyBoost := by
    unfold finiteFirstMoment finiteSecondMoment dateAverage
    simp_rw [hf,sum_add_distrib,←mul_sum,sum_sub_distrib]
    ring
  have hUpper : dateAverage E earlyBoost ≤ Schedule.boost k*dateDensity E := by
    have h (i : Fin k) : earlyBoost i ≤ Schedule.boost k := by
      unfold earlyBoost
      split_ifs
      · rfl
      · exact boost_nonneg hk
    unfold dateAverage dateDensity
    calc
      _ ≤ (∑ _i ∈ E, Schedule.boost k)/(k:ℚ) :=
        div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have hR : R ≤ 1 := pow_le_one₀ (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le
  have hb := mul_le_mul_of_nonneg_left hUpper (show 0 ≤ 6-3*R by linarith only [hR])
  unfold rawCommonLoss
  change 3*dateAverage E (fun i => Schedule.z i+Schedule.premium i)+6*dateAverage E Schedule.j-
    3*R*dateAverage E earlyBoost ≤ _
  rw [hJ]
  have hOld := masked_old_average hk E
  change dateAverage E (fun i => Schedule.z i+Schedule.premium i) =
    (R^3/Schedule.w k)*((3-R)*finiteFirstMoment E-R*finiteSecondMoment E) at hOld
  rw [hOld]
  unfold finiteCommonLoss finiteEarlyRecovery
  change _ ≤ (3*(R^3/Schedule.w k))*((3-R)*finiteFirstMoment E-R*finiteSecondMoment E)+
    3*R^3*Schedule.c k*(finiteFirstMoment E-finiteSecondMoment E)+6*Schedule.boost k*dateDensity E-
      3*R*Schedule.boost k*dateDensity E
  linarith only [hb]

def finiteFullLoss (sync rec : Bool) (W : Fin 3 → Construction.Path k q) : ℚ :=
  finiteCommonLoss W+finitePairLoss W+finiteOrdinaryLoss W+finiteBoostLoss W-
    (if sync then finiteSynchronousCredit W else 0)-(if rec then finiteEarlyRecovery W else 0)

theorem finite_synchronous_cover_bound (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (R : Fin 3 → RegularRecord k q) (sync rec : Bool) (hflags : rec = true → sync = true)
    (hcover : (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover)) :
    let W (j : Fin 3) := (R j).val.witness
    3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+finiteNominalRebate k-
      finiteFullLoss sync rec W-(210/(k:ℚ)+6/(k:ℚ)^2) ≤
      ∑ j : Fin 3, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  let W (j : Fin 3) := (R j).val.witness
  have hk' : 0 < k := by omega
  have hB := cover_price_ge_basicBudget hk (univ : Finset (Fin 3)) R hcover
  unfold basicBudget deletionBudget at hB
  rw [wholeHitProbability_inventory hk' univ univ W Subset.rfl] at hB
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hB
  have hS := synchronous_cover_price hk hr hT R hcover
  have hSumSync := sync_slot_average W
  have hRaw := finite_rebate_comparison_raw hk hr hT R
  have hFull := finite_rebate_comparison hk hr hT R
  have hRecovery := common_loss_after_recovery hk W
  have hExtra : 0 ≤ 3*Schedule.r k*dateAverage (commonDates W) earlyBoost :=
    mul_nonneg (by positivity [pow_nonneg (Schedule.w_pos hk).le k])
      (div_nonneg (sum_nonneg fun i _ => earlyBoost_nonneg hk i) (Nat.cast_nonneg _))
  have hErr : (0:ℚ) ≤ 48/(k:ℚ) := by positivity
  change 3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+
      (∑ j, averageBasicRebate univ R j)+3*dateAverage (commonDates W) (synchronousSlot W)-
      synchronousRate W*dateDensity (commonDates W)-(102/(k:ℚ)+6/(k:ℚ)^2) ≤ _ at hS
  change finiteNominalRebate k-rawCommonLoss W-finitePairLoss W-finiteOrdinaryLoss W-finiteBoostLoss W-
    108/(k:ℚ) ≤ _ at hRaw
  change finiteNominalRebate k-finiteCommonLoss W-finitePairLoss W-finiteOrdinaryLoss W-finiteBoostLoss W-
    108/(k:ℚ) ≤ _ at hFull
  change 3*(Schedule.opening k-Schedule.c k)+inventoryMass (jointHitGoods univ W)+finiteNominalRebate k-
      finiteFullLoss sync rec W-(210/(k:ℚ)+6/(k:ℚ)^2) ≤ _
  have hErrB : 3*(18/(k:ℚ)+2/(k:ℚ)^2)+108/(k:ℚ)+48/(k:ℚ)=210/(k:ℚ)+6/(k:ℚ)^2 := by ring
  have hErrS : 102/(k:ℚ)+6/(k:ℚ)^2+108/(k:ℚ)=210/(k:ℚ)+6/(k:ℚ)^2 := by ring
  cases sync
  · have hrec : rec = false := Bool.eq_false_iff.mpr (fun h => by simpa using hflags h)
    subst rec
    unfold finiteFullLoss
    simp only [Bool.false_eq_true,if_false,sub_zero]
    linarith only [hB,hFull,hErr,hErrB]
  · cases rec
    · unfold finiteFullLoss
      simp only [if_true,Bool.false_eq_true,if_false,sub_zero]
      linarith only [hS,hFull,hExtra,hSumSync,hErrS]
    · unfold finiteFullLoss
      simp only [if_true]
      linarith only [hS,hRaw,hRecovery,hSumSync,hErrS]

private theorem power_with_one_omitted (hk : 1 < k) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (h : |(Schedule.w k:ℝ)^n-Real.exp (-(n:ℝ)/k)| ≤ δ) :
    |(Schedule.w k:ℝ)^(n-1)-Real.exp (-(n:ℝ)/k)| ≤ δ+1/k := by
  let w : ℝ := Schedule.w k
  have hw : 0 ≤ w := by change 0 ≤ (Schedule.w k:ℝ); exact_mod_cast (Schedule.w_pos hk).le
  have hw' : w ≤ 1 := by change (Schedule.w k:ℝ) ≤ 1; exact_mod_cast (Schedule.w_lt_one (show 0 < k by omega)).le
  have he : 1-w = 1/(k:ℝ) := by unfold w Schedule.w; push_cast; ring
  have hp : w^n = w^(n-1)*w := by rw [←pow_succ]; congr 1; omega
  have hd : |w^(n-1)-w^n| ≤ 1/k := by
    rw [hp,←mul_one_sub,he,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hw hw')
  exact (abs_sub_le _ (w^n) _).trans ((add_le_add hd h).trans_eq (add_comm _ _))

private theorem sync_exp_limits (hk : 1 < k) (W : Fin 3 → Construction.Path k q) :
    Real.exp (-(↑(3*k-(commonDates W).card):ℝ)/k) = r^3*Real.exp (commonFraction W) ∧
      Real.exp (-(overlapTestCount univ W:ℝ)/k) =
        r^3*Real.exp (2*commonFraction W+pairOnlyFraction W) := by
  have hC : (commonDates W).card ≤ k := by simpa using card_le_univ (commonDates W)
  have h₃ : (commonDates W).card ≤ 3*k := by omega
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  constructor
  · unfold r commonFraction
    rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_sub h₃]
    congr 1
    push_cast
    field_simp
    ring
  · unfold r commonFraction pairOnlyFraction
    rw [← Real.exp_nat_mul,← Real.exp_add,all_test_count]
    congr 1
    field_simp
    ring

private def syncFinite (W : Fin 3 → Construction.Path k q) : Fin 6 → ℝ :=
  ![(Schedule.r k:ℝ),(synchronousTarget W:ℝ),(synchronousRate W:ℝ),
    (finiteFirstMoment (commonDates W):ℝ),(finiteSecondMoment (commonDates W):ℝ),commonFraction W]

private def syncIdeal (W : Fin 3 → Construction.Path k q) : Fin 6 → ℝ :=
  ![r,r^3*Real.exp (commonFraction W),r^3*Real.exp (2*commonFraction W+pairOnlyFraction W),
    firstMoment (dateSet (commonDates W)),secondMoment (dateSet (commonDates W)),commonFraction W]

private def syncFunction (v : Fin 6 → ℝ) : ℝ :=
  3*v 1*(2*v 0*v 3-(v 0)^2*v 4)-v 2*v 5

private def syncCube : Set (Fin 6 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-2:ℝ) 2)

private theorem sync_finite_bounded (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (i : Fin 6) :
    0 ≤ syncFinite W i ∧ syncFinite W i ≤ 1 := by
  have hk' : 0 < k := by omega
  have hw : 0 ≤ Schedule.w k := (Schedule.w_pos hk).le
  have hw' : Schedule.w k ≤ 1 := (Schedule.w_lt_one hk').le
  have hp (n : ℕ) : 0 ≤ (Schedule.w k)^n ∧ (Schedule.w k)^n ≤ 1 :=
    ⟨pow_nonneg hw _,pow_le_one₀ hw hw'⟩
  have hu (i : Fin k) : 0 ≤ Schedule.u i ∧ Schedule.u i ≤ 1 := hp i.val
  have hM := date_average_in_unit hk' (commonDates W) Schedule.u hu
  have hM' := date_average_in_unit hk' (commonDates W) (fun i => (Schedule.u i)^2)
    (fun i => ⟨sq_nonneg _,pow_le_one₀ (hu i).1 (hu i).2⟩)
  obtain ⟨hx,hy,hxy⟩ := empirical_fractions_triangle (W := W) hk'
  fin_cases i <;> simp only [syncFinite,Matrix.cons_val_zero',Matrix.cons_val_succ']
  · exact ⟨by exact_mod_cast (hp k).1,by exact_mod_cast (hp k).2⟩
  · exact ⟨by exact_mod_cast (hp (3*k-(commonDates W).card-1)).1,
      by exact_mod_cast (hp (3*k-(commonDates W).card-1)).2⟩
  · exact ⟨by exact_mod_cast (hp (overlapTestCount univ W-1)).1,
      by exact_mod_cast (hp (overlapTestCount univ W-1)).2⟩
  · exact ⟨by exact_mod_cast hM.1,by exact_mod_cast hM.2⟩
  · exact ⟨by exact_mod_cast hM'.1,by exact_mod_cast hM'.2⟩
  · exact ⟨hx,by linarith only [hy,hxy]⟩

private theorem uniform_sync_inputs :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
      syncFinite W ∈ syncCube ∧ syncIdeal W ∈ syncCube ∧ dist (syncFinite W) (syncIdeal W) ≤ a k := by
  obtain ⟨d,hd,hD⟩ := Schedule.uniform_survival_limit 3
  let s (k : ℕ) := max 0 (d k)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (0:ℝ))).max hd
  let a (k : ℕ) := |(Schedule.r k:ℝ)-r|+s k+2/k
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := ((Schedule.tendsto_r.sub_const r).abs.add hs).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (2:ℝ))
    simpa [a,div_eq_mul_inv] using h
  refine ⟨a,ha,?_⟩
  filter_upwards [hD,eventually_ge_atTop 2,ha.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hkD hk ha₁ q W
  have hk₁ : 1 < k := hk
  have hk₀ : 0 < k := by omega
  have hs₀ : 0 ≤ s k := le_max_left _ _
  have hR (n : ℕ) (hn : n ≤ 3*k) : |(Schedule.w k:ℝ)^n-Real.exp (-(n:ℝ)/k)| ≤ s k :=
    (hkD n hn).trans (le_max_right _ _)
  have hC : (commonDates W).card ≤ k := by simpa using card_le_univ (commonDates W)
  have hCP : (commonDates W).card+(pairDates W).card ≤ k := by
    have h := card_le_univ (commonDates W ∪ pairDates W)
    rw [card_union_of_disjoint (common_pair_disjoint W),Fintype.card_fin] at h
    exact h
  obtain ⟨ht',hf'⟩ := sync_exp_limits hk₁ W
  have ht := power_with_one_omitted hk₁ (n := 3*k-(commonDates W).card) (by omega)
    (hR _ (Nat.sub_le _ _))
  rw [ht'] at ht
  have hc := all_test_count W
  have hcnt : overlapTestCount univ W+2*(commonDates W).card+(pairDates W).card=3*k := by
    exact_mod_cast (show (overlapTestCount univ W:ℝ)+2*(commonDates W).card+(pairDates W).card=3*k by linarith only [hc])
  have hf := power_with_one_omitted hk₁ (n := overlapTestCount univ W) (by omega) (hR _ (by omega))
  rw [hf'] at hf
  have hT : |(synchronousTarget W:ℝ)-r^3*Real.exp (commonFraction W)| ≤ s k+1/k := by
    simpa only [synchronousTarget,Rat.cast_pow] using ht
  have hF : |(synchronousRate W:ℝ)-r^3*Real.exp (2*commonFraction W+pairOnlyFraction W)| ≤ s k+1/k := by
    simpa only [synchronousRate,Rat.cast_pow] using hf
  obtain ⟨hM,hM'⟩ := grid_moment_differences hk₀ (commonDates W) hs₀ (fun n hn => hR n (by omega))
  have ha₀ : 0 ≤ a k := by unfold a; positivity
  have hI (i : Fin 6) : |syncFinite W i-syncIdeal W i| ≤ a k := by
    fin_cases i <;>
      simp only [syncFinite,syncIdeal,Matrix.cons_val_zero',Matrix.cons_val_succ',sub_self,abs_zero] <;>
      unfold a <;> linarith only [hT,hF,hM,hM',hs₀,abs_nonneg ((Schedule.r k:ℝ)-r),
        (show (0:ℝ)≤1/k by positivity), (show (2:ℝ)/k=2*(1/k) by ring)]
  refine ⟨?_,?_,(dist_pi_le_iff ha₀).mpr (fun i => by simpa only [Real.dist_eq] using hI i)⟩
  · intro i _
    have hh := sync_finite_bounded hk₁ W i
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · intro i _
    have hh := sync_finite_bounded hk₁ W i
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hI i)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem uniform_synchronous_credit :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
      |(finiteSynchronousCredit W:ℝ)-idealSynchronousCredit W| ≤ e k := by
  obtain ⟨a,ha,hI⟩ := uniform_sync_inputs
  have hK : IsCompact syncCube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hF : Continuous syncFunction := by unfold syncFunction; fun_prop
  obtain ⟨e,he,hE⟩ := compact_modulus hK hF.continuousOn ha
  refine ⟨e,he,?_⟩
  filter_upwards [hI,hE] with k hInput hMod q W
  obtain ⟨hf,hi,hd⟩ := hInput q W
  have hef : syncFunction (syncFinite W) = (finiteSynchronousCredit W:ℝ) := by
    unfold syncFunction finiteSynchronousCredit dateDensity
    push_cast
    simp [syncFinite,commonFraction]
  have hei : syncFunction (syncIdeal W) = idealSynchronousCredit W := by
    unfold idealSynchronousCredit syncMomentDeduction syncFunction
    simp [syncIdeal]
    ring
  simpa only [hef,hei] using hMod (syncFinite W) hf (syncIdeal W) hi hd

theorem uniform_early_recovery :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
      |(finiteEarlyRecovery W:ℝ)-idealEarlyRecovery W| ≤ e k := by
  let e (k : ℕ) := |3*(Schedule.r k:ℝ)*(Schedule.boost k:ℝ)-3*r*boost|
  refine ⟨e,?_,?_⟩
  · have h := ((Schedule.tendsto_r.const_mul (3:ℝ)).mul boost_limit).sub_const (3*r*boost) |>.abs
    simpa [e] using h
  · filter_upwards [eventually_ge_atTop 1] with k hk q W
    obtain ⟨hx,hy,hxy⟩ := empirical_fractions_triangle (W := W) (show 0<k by omega)
    have he : (finiteEarlyRecovery W:ℝ)-idealEarlyRecovery W =
        (3*(Schedule.r k:ℝ)*(Schedule.boost k:ℝ)-3*r*boost)*commonFraction W := by
      unfold finiteEarlyRecovery idealEarlyRecovery dateDensity commonFraction
      push_cast
      ring
    rw [he,abs_mul,abs_of_nonneg hx]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hy,hxy])

theorem uniform_three_full_loss_comparison :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
      ∀ sync rec : Bool, (finiteFullLoss sync rec W:ℝ)-hitExcess W ≤
        idealThreeLoss W-(if sync then idealSynchronousCredit W else 0)-
          (if rec then idealEarlyRecovery W else 0)+e k := by
  obtain ⟨a,ha,hA⟩ := uniform_three_loss_comparison
  obtain ⟨b,hb,hB⟩ := uniform_synchronous_credit
  obtain ⟨d,hd,hD⟩ := uniform_early_recovery
  refine ⟨fun k => a k+b k+d k,by simpa only [add_zero] using (ha.add hb).add hd,?_⟩
  filter_upwards [hA,hB,hD] with k h1 h2 h3 q W sync rec
  have hOld := h1 q W
  push_cast at hOld
  have hSync := (abs_le.mp (h2 q W)).1
  have hRec := (abs_le.mp (h3 q W)).1
  have hb₀ := (abs_nonneg _).trans (h2 q W)
  have hd₀ := (abs_nonneg _).trans (h3 q W)
  unfold finiteFullLoss
  cases sync <;> cases rec <;>
    simp only [Bool.false_eq_true,if_false,if_true,sub_zero] <;> push_cast <;>
    linarith only [hOld,hSync,hRec,hb₀,hd₀]

def coverPrice (R : Fin 3 → RegularRecord k q) : ℚ :=
  ∑ j, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q)

/-- Full-cover payment using the synchronous and early-recovery choices
specified by the two flags, before applying any checker bounds. -/
theorem uniform_full_three_budget :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover) →
      ∀ sync rec : Bool, (rec = true → sync = true) →
      let W (j : Fin 3) := (R j).val.witness
      nominalThreeBudget opening-ThreeRecords.shortfall sync rec (commonFraction W) (pairOnlyFraction W)-e k ≤
        (coverPrice R:ℝ) := by
  obtain ⟨eLoss,hLoss,hLosses⟩ := uniform_three_full_loss_comparison
  obtain ⟨eHit,hHit,hHits⟩ := uniform_jointHit_and_near_limit (ι := Fin 3) 3
  let e (k : ℕ) := 3*|(Schedule.opening k:ℝ)-opening|+3*|(Schedule.c k:ℝ)-c|+
    |(finiteNominalRebate k:ℝ)-(3*(Z+dbar)+6*H)|+eHit k+eLoss k+210/k+6/(k:ℝ)^2
  refine ⟨e,?_,?_⟩
  · have h₁ := (Schedule.tendsto_opening.sub_const opening).abs.const_mul (3:ℝ)
    have h₂ := (c_limit.sub_const c).abs.const_mul (3:ℝ)
    have h₃ := (nominal_rebate_limit.sub_const (3*(Z+dbar)+6*H)).abs
    have hInv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h₄ := hInv.const_mul (210:ℝ)
    have h₅ := (hInv.pow 2).const_mul (6:ℝ)
    simpa [e,div_eq_mul_inv,inv_pow] using ((((((h₁.add h₂).add h₃).add hHit).add hLoss).add h₄).add h₅)
  · filter_upwards [hLosses,hHits,Schedule.eventually_slice_parameters] with k hLo hHi hp q R hcover sync rec hflags
    have hk : 0<k := by omega
    let W (j : Fin 3) := (R j).val.witness
    have hh := (abs_le.mp (hHi q univ W univ_nonempty (by simp)).1).1
    rw [three_exponential_jointHit hk] at hh
    have hhit : -eHit k ≤ (inventoryMass (jointHitGoods univ W):ℝ)-(c^3+hitExcess W) := by
      unfold hitExcess
      linarith only [hh]
    have hFin := (Rat.cast_le (K := ℝ)).mpr (finite_synchronous_cover_bound hp.1 hp.2.1 hp.2.2 R sync rec hflags hcover)
    change _ ≤ (coverPrice R:ℝ) at hFin
    push_cast at hFin
    have ho := neg_abs_le ((Schedule.opening k:ℝ)-opening)
    have hc := le_abs_self ((Schedule.c k:ℝ)-c)
    have hn := neg_abs_le ((finiteNominalRebate k:ℝ)-(3*(Z+dbar)+6*H))
    have hShort := ideal_three_loss_le_checked_flags hk W sync rec
    have hStep := hLo q W sync rec
    change nominalThreeBudget opening-ThreeRecords.shortfall sync rec (commonFraction W) (pairOnlyFraction W)-e k ≤ _
    unfold nominalThreeBudget e
    linarith only [hFin,ho,hc,hn,hhit,hShort,hStep]

theorem uniform_full_three_outside_of_shortfall
    (hcheck : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 → (1/500<x ∨ 1/500<y) →
      ∃ sync rec : Bool, ThreeRecords.AdmissibleFlags sync rec x y ∧ ThreeRecords.shortfall sync rec x y ≤ -beta) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ (univ : Finset (Fin 3)).biUnion (fun j => (R j).val.leftover) →
      let W (j : Fin 3) := (R j).val.witness
      (1/500<commonFraction W ∨ 1/500<pairOnlyFraction W) →
      G+3*b₂-e k ≤ (coverPrice R:ℝ) := by
  obtain ⟨e,he,hE⟩ := uniform_full_three_budget
  refine ⟨e,he,?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hB hk q R hcov
  let W (j : Fin 3) := (R j).val.witness
  change (1/500<commonFraction W ∨ 1/500<pairOnlyFraction W) → _
  intro ho
  obtain ⟨hx,hy,hxy⟩ := empirical_fractions_triangle (W := W) (show 0 < k by omega)
  obtain ⟨sync,rec,hflags,hshort⟩ := hcheck _ _ hx hy hxy ho
  have h := hB q R hcov sync rec (fun hr => (hflags.2 hr).1)
  dsimp only at h
  rw [nominal_three_at_opening] at h
  linarith only [h,hshort]

end
end SubadditiveProphet.Budgets.ThreeInventory
