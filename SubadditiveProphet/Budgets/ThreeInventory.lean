import SubadditiveProphet.Budgets.BasicChoices
import SubadditiveProphet.Budgets.BaseAverages
import SubadditiveProphet.Budgets.BaseUniform
import SubadditiveProphet.Budgets.ThreeAnalytic
import SubadditiveProphet.Construction.PrefixRebate
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Empirical three-record overlap profiles and their finite inventory budgets. -/
namespace SubadditiveProphet.Budgets.ThreeInventory
open Finset Filter Topology Construction ThreeAnalytic
open scoped BigOperators
noncomputable section

attribute [local instance 10] Classical.propDecidable

variable {k q : ℕ}

def rivals : Fin 3 → Fin 3 × Fin 3 := ![(1,2),(0,2),(0,1)]

@[simp] private theorem rivals_zero : rivals 0 = (1,2) := rfl
@[simp] private theorem rivals_one : rivals 1 = (0,2) := rfl
@[simp] private theorem rivals_two : rivals 2 = (0,1) := rfl

def rivalPair (j : Fin 3) : Finset (Fin 3) := {(rivals j).1,(rivals j).2}

def allSame (W : Fin 3 → Construction.Path k q) (i : Fin k) : Prop := W 0 i = W 1 i ∧ W 0 i = W 2 i

def pairOnly (W : Fin 3 → Construction.Path k q) (i : Fin k) : Prop :=
  ¬allSame W i ∧ (W 0 i = W 1 i ∨ W 0 i = W 2 i ∨ W 1 i = W 2 i)

def commonDates (W : Fin 3 → Construction.Path k q) : Finset (Fin k) := by
  classical
  exact univ.filter (allSame W)

def pairDates (W : Fin 3 → Construction.Path k q) : Finset (Fin k) := by
  classical
  exact univ.filter (pairOnly W)

def pairAgreement (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : Prop :=
  W (rivals j).1 i = W (rivals j).2 i

def bothEligible (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : Prop :=
  W (rivals j).1 i ≠ W j i ∧ W (rivals j).2 i ≠ W j i

def commonFraction (W : Fin 3 → Construction.Path k q) : ℝ := ((commonDates W).card:ℝ)/k

def pairOnlyFraction (W : Fin 3 → Construction.Path k q) : ℝ := ((pairDates W).card:ℝ)/k

def pairFraction (W : Fin 3 → Construction.Path k q) (j : Fin 3) : ℝ :=
  (pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ:ℝ)/k

def priorCommon (W : Fin 3 → Construction.Path k q) (i : Fin k) : ℕ := ((commonDates W) ∩ Iio i).card

private theorem mem_commonDates (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    i ∈ commonDates W ↔ allSame W i := by simp [commonDates]

private theorem mem_pairDates (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    i ∈ pairDates W ↔ pairOnly W i := by simp [pairDates]

theorem common_pair_disjoint (W : Fin 3 → Construction.Path k q) : Disjoint (commonDates W) (pairDates W) := by
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact ((mem_pairDates W i).mp hj).1 ((mem_commonDates W i).mp hi)

theorem empirical_fractions_triangle {W : Fin 3 → Construction.Path k q} (hk : 0 < k) :
    0 ≤ commonFraction W ∧ 0 ≤ pairOnlyFraction W ∧ commonFraction W+pairOnlyFraction W ≤ 1 := by
  have h := card_le_univ (commonDates W ∪ pairDates W)
  rw [card_union_of_disjoint (common_pair_disjoint W),Fintype.card_fin] at h
  unfold commonFraction pairOnlyFraction
  refine ⟨by positivity,by positivity,?_⟩
  rw [← add_div]
  exact (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast h)

theorem common_agreement (W : Fin 3 → Construction.Path k q) (i : Fin k) (hi : i ∈ commonDates W) :
    ∀ a b, W a i = W b i := by
  have he := (mem_commonDates W i).mp hi
  have h (a : Fin 3) : W a i = W 0 i := by fin_cases a; exact rfl; exact he.1.symm; exact he.2.symm
  exact fun a b => (h a).trans (h b).symm

theorem prior_common_count_eq_triple (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    priorCommon W i = tripleCoincidenceCount (W j) (W (rivals j).1) (W (rivals j).2) (Iio i) := by
  classical
  unfold priorCommon tripleCoincidenceCount
  congr 1
  ext h
  simp only [mem_inter,mem_commonDates,mem_filter,allSame]
  constructor
  · rintro ⟨hh,hi⟩
    have h := common_agreement W h ((mem_commonDates W h).mpr hh)
    exact ⟨hi,h _ _,h _ _⟩
  · rintro ⟨hi,h₁,h₂⟩
    refine ⟨?_,hi⟩
    fin_cases j <;> simp [rivals] at h₁ h₂ ⊢
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₁.symm,h₁.symm.trans h₂⟩
    · exact ⟨h₁.symm.trans h₂,h₁.symm⟩

theorem pair_fraction_bounds {W : Fin 3 → Construction.Path k q} (j : Fin 3) :
    commonFraction W ≤ pairFraction W j ∧ pairFraction W j ≤ 1 := by
  classical
  have he : (commonDates W).card ≤ pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ := by
    unfold pairCoincidenceCount
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,common_agreement W i hi _ _⟩
  have hu : pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ ≤ k :=
    (card_filter_le _ _).trans_eq (by simp)
  unfold commonFraction pairFraction
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast he) (Nat.cast_nonneg _),?_⟩
  by_cases hk : k=0
  · simp [hk]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))).mpr (by exact_mod_cast hu)

private theorem agreement_incidence (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    (∑ j : Fin 3, if pairAgreement W j i then (1:ℕ) else 0) =
      (if allSame W i then 3 else 0)+(if pairOnly W i then 1 else 0) := by
  classical
  simp only [Fin.sum_univ_three,pairAgreement,rivals_zero,rivals_one,rivals_two,allSame,pairOnly]
  by_cases h01 : W 0 i = W 1 i <;> by_cases h02 : W 0 i = W 2 i <;> by_cases h12 : W 1 i = W 2 i <;>
    simp_all

private theorem missing_both_incidence (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    (∑ j : Fin 3, if bothEligible W j i then (0:ℕ) else 1) =
      (if allSame W i then 3 else 0)+(if pairOnly W i then 2 else 0) := by
  classical
  simp only [Fin.sum_univ_three,bothEligible,rivals_zero,rivals_one,rivals_two,allSame,pairOnly]
  by_cases h01 : W 0 i = W 1 i <;> by_cases h02 : W 0 i = W 2 i <;> by_cases h12 : W 1 i = W 2 i <;>
    simp_all [eq_comm]

theorem pair_count_sum (W : Fin 3 → Construction.Path k q) :
    (∑ j : Fin 3, pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ) =
      3*(commonDates W).card+(pairDates W).card := by
  classical
  simp only [pairCoincidenceCount,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  have h (i : Fin k) : (∑ j : Fin 3, if W (rivals j).1 i = W (rivals j).2 i then (1:ℕ) else 0) =
      (if allSame W i then 3 else 0)+(if pairOnly W i then 1 else 0) := by
    convert agreement_incidence W i using 2
    simp [pairAgreement]
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  simp [commonDates,pairDates,Nat.mul_comm]

theorem pair_fraction_sum (W : Fin 3 → Construction.Path k q) :
    (∑ j : Fin 3, pairFraction W j) = 3*commonFraction W+pairOnlyFraction W := by
  unfold pairFraction commonFraction pairOnlyFraction
  rw [← sum_div]
  have h := congrArg (fun n : ℕ => (n:ℝ)) (pair_count_sum W)
  push_cast at h
  rw [h]
  ring

private def pairSubsets : Finset (Finset (Fin 3)) := univ.image rivalPair
private def singletonSubsets : Finset (Finset (Fin 3)) := univ.image singleton

private theorem sum_three_subsets (f : Finset (Fin 3) → ℝ) :
    ∑ s ∈ (univ : Finset (Fin 3)).powerset, f s = f ∅ + (∑ j : Fin 3, f {j}) +
      (∑ j : Fin 3, f (rivalPair j)) + f univ := by
  have hs : (univ : Finset (Fin 3)).powerset = insert ∅ (singletonSubsets ∪ (pairSubsets ∪ {univ})) := by decide
  have hn : (∅ : Finset (Fin 3)) ∉ singletonSubsets ∪ (pairSubsets ∪ {univ}) := by decide
  have hd : Disjoint singletonSubsets (pairSubsets ∪ {univ}) := by decide
  have hd' : Disjoint pairSubsets ({univ} : Finset (Finset (Fin 3))) := by decide
  have hi : Function.Injective rivalPair := by decide
  rw [hs,sum_insert hn,sum_union hd,sum_union hd',sum_singleton]
  unfold singletonSubsets pairSubsets
  rw [sum_image singleton_injective.injOn,sum_image hi.injOn]
  ring

private theorem empty_miss (W : Fin 3 → Construction.Path k q) : exponentialMiss ∅ W = 1 := by
  simp [exponentialMiss,overlapFrequency,overlapTestCount]

private theorem single_miss (hk : 0 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    exponentialMiss {j} W = r := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [exponentialMiss,overlapFrequency,overlapTestCount,hk']

private theorem pair_miss (hk : 0 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    exponentialMiss (rivalPair j) W = r^2*Real.exp (pairFraction W j) := by
  classical
  let a := (rivals j).1
  let b := (rivals j).2
  have hd : a ≠ b := (by decide : ∀ l : Fin 3, (rivals l).1 ≠ (rivals l).2) j
  have hcard : (rivalPair j).card = 2 := card_pair hd
  have hcount : (overlapTestCount (rivalPair j) W:ℝ) = 2*k-(pairCoincidenceCount (W a) (W b) univ:ℝ) := by
    unfold overlapTestCount pairCoincidenceCount
    push_cast
    have ht (i : Fin k) : (((rivalPair j).image (fun x => W x i)).card:ℝ) =
        (2:ℝ)-(if W a i=W b i then 1 else 0) := by
      change ((({a,b}:Finset (Fin 3)).image (fun x => W x i)).card:ℝ) = _
      simp only [image_insert,image_singleton]
      by_cases he : W a i = W b i
      · norm_num [he]
      · norm_num [he,card_pair he]
    simp_rw [ht]
    rw [sum_sub_distrib,← sum_filter]
    simp [nsmul_eq_mul,mul_comm]
  unfold exponentialMiss overlapFrequency pairFraction
  rw [hcard,hcount]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : (2:ℝ)-(2*k-(pairCoincidenceCount (W a) (W b) univ:ℝ))/k =
      (pairCoincidenceCount (W a) (W b) univ:ℝ)/k := by field_simp [hk']; ring
  exact congrArg (fun x : ℝ => r^2*Real.exp x) he

theorem all_test_count (W : Fin 3 → Construction.Path k q) :
    (overlapTestCount univ W:ℝ) = 3*k-2*(commonDates W).card-(pairDates W).card := by
  classical
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  have ht (i : Fin k) : (((univ : Finset (Fin 3)).image (fun j => W j i)).card:ℝ) =
      3-(if allSame W i then 2 else 0)-(if pairOnly W i then 1 else 0) := by
    rw [hu]
    simp only [image_insert,image_singleton,allSame,pairOnly]
    by_cases h01 : W 0 i = W 1 i <;> by_cases h02 : W 0 i = W 2 i <;> by_cases h12 : W 1 i = W 2 i <;>
      simp_all [card_insert_of_notMem,eq_comm] <;> grind
  unfold overlapTestCount
  push_cast
  simp_rw [ht]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter]
  simp [commonDates,pairDates,nsmul_eq_mul,mul_comm]

private theorem all_miss (hk : 0 < k) (W : Fin 3 → Construction.Path k q) :
    exponentialMiss univ W = r^3*Real.exp (2*commonFraction W+pairOnlyFraction W) := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold exponentialMiss overlapFrequency commonFraction pairOnlyFraction
  rw [all_test_count]
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat]
  have he : (3:ℝ)-(3*k-2*(commonDates W).card-(pairDates W).card)/k =
      2*((commonDates W).card:ℝ)/k+((pairDates W).card:ℝ)/k := by field_simp [hk']; ring
  rw [he, mul_div_assoc]

theorem three_exponential_jointHit (hk : 0 < k) (W : Fin 3 → Construction.Path k q) :
    exponentialJointHit univ W = c^3+r^2*((∑ j, Real.exp (pairFraction W j))-3)-
      r^3*(Real.exp (2*commonFraction W+pairOnlyFraction W)-1) := by
  unfold exponentialJointHit
  rw [sum_three_subsets]
  simp only [card_empty,pow_zero,one_mul,empty_miss,card_singleton,pow_one,single_miss hk,neg_one_mul,
    show ∀ j, (rivalPair j).card=2 by decide, neg_sq,one_pow, pair_miss hk,card_univ,Fintype.card_fin, all_miss hk]
  unfold c
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,←mul_sum]
  ring

private abbrev w (k : ℕ) := Schedule.w k
private abbrev Rk (k : ℕ) := Schedule.r k
private abbrev Ck (k : ℕ) := Schedule.c k

def finiteOrdinaryScale (k : ℕ) : ℚ := (Rk k)^3 / w k

def outsideSurvival (W : Fin 3 → Construction.Path k q) (i : Fin k) : ℚ := (w k)^(i.val-priorCommon W i)

def rivalSurvival (W : Fin 3 → Construction.Path k q) (j : Fin 3) : ℚ :=
  (w k)^(k-pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ)

def ordinarySlotLoss (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : ℚ :=
  (1+Ck k/2)*finiteOrdinaryScale k*(Schedule.u i*rivalSurvival W j-Rk k*outsideSurvival W i)

def boostSlotLoss (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : ℚ :=
  if Schedule.early i then (7/25)*(Rk k)^3*(1-Schedule.expT k)*Schedule.u i*(rivalSurvival W j-Rk k)
  else 0

private theorem w_mem (hk : 1 < k) : 0 < w k ∧ w k ≤ 1 :=
  ⟨Schedule.w_pos hk,(Schedule.w_lt_one (by omega)).le⟩

private theorem rk_mem (hk : 1 < k) : 0 < Rk k ∧ Rk k ≤ 1 :=
  ⟨pow_pos (w_mem hk).1 _,pow_le_one₀ (w_mem hk).1.le (w_mem hk).2⟩

private theorem u_mem (hk : 1 < k) (i : Fin k) : 0 < Schedule.u i ∧ Schedule.u i ≤ 1 :=
  ⟨pow_pos (w_mem hk).1 _,Schedule.u_le_one hk i⟩

private theorem prior_common_le_date (W : Fin 3 → Construction.Path k q) (i : Fin k) : priorCommon W i ≤ i.val := by
  unfold priorCommon
  exact (card_le_card inter_subset_right).trans_eq (Fin.card_Iio i)

private theorem prior_common_le_rivals (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    priorCommon W i ≤ pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ := by
  classical
  unfold priorCommon pairCoincidenceCount
  apply card_le_card
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,common_agreement W t (mem_inter.mp ht).1 _ _⟩

private theorem rival_count_le (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) univ ≤ k := by
  unfold pairCoincidenceCount
  exact (card_filter_le _ _).trans_eq (by simp)

private theorem u_mul_prefix_tail (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    Schedule.u i * (w k)^(k-priorCommon W i) = Rk k*outsideSurvival W i := by
  have hi := prior_common_le_date W i
  have hi' := i.isLt
  change (w k)^i.val*(w k)^(k-priorCommon W i) = (w k)^k*(w k)^(i.val-priorCommon W i)
  rw [← pow_add,← pow_add]
  congr 1
  omega

private theorem rivalSurvival_le_one (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    rivalSurvival W j ≤ 1 := pow_le_one₀ (w_mem hk).1.le (w_mem hk).2

private theorem rk_le_rivalSurvival (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) :
    Rk k ≤ rivalSurvival W j := pow_le_pow_of_le_one (w_mem hk).1.le (w_mem hk).2 (Nat.sub_le _ _)

private theorem prefix_tail_le_rivals (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    (w k)^(k-priorCommon W i) ≤ rivalSurvival W j :=
  pow_le_pow_of_le_one (w_mem hk).1.le (w_mem hk).2 (Nat.sub_le_sub_left (prior_common_le_rivals W j i) _)

private theorem u_le_outsideSurvival (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (i : Fin k) :
    Schedule.u i ≤ outsideSurvival W i := pow_le_pow_of_le_one (w_mem hk).1.le (w_mem hk).2 (Nat.sub_le _ _)

private theorem lam_a_sq_eq (hk : 1 < k) (i : Fin k) :
    Schedule.lam i*(Schedule.a i)^2 = finiteOrdinaryScale k*Schedule.u i := by
  have h := Schedule.lam_mul_u_mul_w i
  unfold finiteOrdinaryScale Schedule.a
  field_simp [(w_mem hk).1.ne']
  linear_combination (Rk k)^2*Schedule.u i*h

private theorem old_slope_mul_a (hk : 1 < k) (i : Fin k) :
    Schedule.oldRebateSlope i*Schedule.a i = Schedule.lam i*(Schedule.a i)^2+Schedule.j i/Ck k := by
  unfold Schedule.oldRebateSlope Schedule.normalizedBump Schedule.premium
  field_simp [(Schedule.lam_pos hk i).ne',(Schedule.a_pos hk i).ne',(Schedule.c_pos hk).ne']

private theorem old_slope_nominal_premium (hk : 1 < k) (i : Fin k) :
    Schedule.oldRebateSlope i*(Schedule.A i-Schedule.a i) = Schedule.premium i+Schedule.j i := by
  rw [show Schedule.A i-Schedule.a i=Schedule.a i*Ck k by unfold Schedule.A; ring,← mul_assoc,old_slope_mul_a hk]
  unfold Schedule.premium
  field_simp [(Schedule.c_pos hk).ne']

private theorem slot_losses_nonneg (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    0 ≤ ordinarySlotLoss W j i ∧ 0 ≤ boostSlotLoss W j i := by
  have hgap := mul_le_mul_of_nonneg_left (prefix_tail_le_rivals hk W j i) (u_mem hk i).1.le
  rw [u_mul_prefix_tail] at hgap
  have he : Schedule.expT k ≤ 1 := pow_le_one₀ (w_mem hk).1.le (w_mem hk).2
  have hC : 0 ≤ Ck k := (Schedule.c_pos hk).le
  have hR := (rk_mem hk).1.le
  have hU := (u_mem hk i).1.le
  have hD : 0 ≤ finiteOrdinaryScale k := div_nonneg (pow_nonneg hR _) (w_mem hk).1.le
  refine ⟨mul_nonneg (mul_nonneg (by positivity) hD) (sub_nonneg.mpr hgap),?_⟩
  unfold boostSlotLoss
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr he)) hU)
      (sub_nonneg.mpr (rk_le_rivalSurvival hk W j))
  · rfl

private theorem clipped_target_gap (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    Schedule.A i-min (Rk k*outsideSurvival W i*(2-rivalSurvival W j)) (Schedule.A i) ≤
      Schedule.a i*(rivalSurvival W j-(w k)^(k-priorCommon W i)) := by
  let x := Schedule.u i
  let p := outsideSurvival W i
  let v := rivalSurvival W j
  let o := (w k)^(k-priorCommon W i)
  let r := Rk k
  let A := Schedule.A i
  have hUV := u_mul_prefix_tail W i
  change x*o = r*p at hUV
  have h₂ : 0 ≤ 2-r-v := by linarith only [(rk_mem hk).2,rivalSurvival_le_one hk W j]
  have hn := mul_nonneg (rk_mem hk).1.le (mul_nonneg (sub_nonneg.mpr (u_le_outsideSurvival hk W i)) h₂)
  change A-min (r*p*(2-v)) A ≤ Schedule.a i*(v-o)
  by_cases he : r*p*(2-v) ≤ A
  · rw [min_eq_left he]
    change (1+(1-r))*(r*x)-r*p*(2-v) ≤ (r*x)*(v-o)
    have heq : (1+(1-r))*(r*x)-r*p*(2-v) - (r*x)*(v-o) = -r*(p-x)*(2-r-v) := by
      linear_combination r*hUV
    nlinarith only [heq,hn]
  · rw [min_eq_right (le_of_not_ge he),sub_self]
    exact mul_nonneg (Schedule.a_pos hk i).le (sub_nonneg.mpr (prefix_tail_le_rivals hk W j i))

private theorem slot_shortfall_charge (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    (Schedule.oldRebateSlope i*Schedule.a i)*(rivalSurvival W j-(w k)^(k-priorCommon W i)) ≤
      ordinarySlotLoss W j i+boostSlotLoss W j i := by
  let r := Rk k
  let c := Ck k
  let u := Schedule.u i
  let v := rivalSurvival W j
  let o := (w k)^(k-priorCommon W i)
  let D := finiteOrdinaryScale k
  have hC := Schedule.c_pos hk
  have hu := u_mem hk i
  have hR := rk_mem hk
  have heT : 0 < Schedule.expT k ∧ Schedule.expT k ≤ 1 :=
    ⟨pow_pos (w_mem hk).1 _,pow_le_one₀ (w_mem hk).1.le (w_mem hk).2⟩
  have hD : 0 ≤ D := div_nonneg (pow_nonneg hR.1.le _) (w_mem hk).1.le
  have hvo : 0 ≤ v-o := sub_nonneg.mpr (prefix_tail_le_rivals hk W j i)
  have hvr : v-o ≤ v-r := sub_le_sub_left
    (pow_le_pow_of_le_one (w_mem hk).1.le (w_mem hk).2 (Nat.sub_le _ _)) _
  have hw : r^3 ≤ D := (le_div_iff₀ (w_mem hk).1).mpr
    (mul_le_of_le_one_right (pow_nonneg hR.1.le _) (w_mem hk).2)
  have hSmooth : r^3/2*u*(1-u) ≤ (c/2)*D*u := by
    have h : 1-u ≤ c := sub_le_sub_left (Schedule.r_le_u hk i) _
    have h' := mul_le_mul h hw (pow_nonneg hR.1.le _) hC.le
    nlinarith only [mul_le_mul_of_nonneg_right h' hu.1.le]
  have hJ : Schedule.j i/c = r^3/2*u*(1-u)+
      (if Schedule.early i then Schedule.boost k/c else 0) := by
    have hcn : c ≠ 0 := hC.ne'
    unfold Schedule.j
    split_ifs <;> field_simp [hcn] <;> dsimp [r,c,u] <;> ring
  rw [old_slope_mul_a hk,lam_a_sq_eq hk,hJ]
  change (D*u+(r^3/2*u*(1-u)+(if Schedule.early i then Schedule.boost k/c else 0)))*(v-o) ≤ _
  have hOrd : (D*u+r^3/2*u*(1-u))*(v-o) ≤ ordinarySlotLoss W j i := by
    unfold ordinarySlotLoss
    have he := u_mul_prefix_tail W i
    change _ ≤ (1+c/2)*D*(u*v-r*outsideSurvival W i)
    rw [← he]
    nlinarith only [mul_le_mul_of_nonneg_right hSmooth hvo]
  have hBoost : (if Schedule.early i then Schedule.boost k/c else 0)*(v-o) ≤ boostSlotLoss W j i := by
    unfold boostSlotLoss
    split_ifs with he
    · have huT : Schedule.expT k ≤ u := Schedule.expT_le_u_of_early hk i he
      have hb : Schedule.boost k/c = (7/25)*r^3*(1-Schedule.expT k)*Schedule.expT k := by
        have hcn : c ≠ 0 := hC.ne'
        unfold Schedule.boost
        field_simp [hcn]
        dsimp [c,r]
        ring
      rw [hb]
      have hcoef : 0 ≤ (7/25:ℚ)*r^3*(1-Schedule.expT k) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hR.1.le _)) (sub_nonneg.mpr heT.2)
      have h := mul_le_mul huT hvr hvo hu.1.le
      nlinarith only [mul_le_mul_of_nonneg_left h hcoef]
    · simp
  nlinarith only [hOrd,hBoost]

private theorem best_nonneg (J : Finset (Fin 3)) (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k) :
    0 ≤ bestBasicRebate J R j i := le_max' _ _ (mem_insert_self ..)

private theorem one_in_options (R : Fin 3 → RegularRecord k q) (j h : Fin 3) (i : Fin k)
    (hcol : (R h).val.witness i ≠ (R j).val.witness i) :
    basicRebate (R j).val i (.one (R h).val.witness) ≤ bestBasicRebate univ R j i := by
  classical
  apply le_max'
  exact mem_insert_of_mem <| mem_union_left _ <| mem_image.mpr
    ⟨h, mem_filter.mpr ⟨mem_univ _,hcol⟩,rfl⟩

private theorem two_in_options (R : Fin 3 → RegularRecord k q) (j h l : Fin 3) (i : Fin k)
    (hcol : (R h).val.witness i ≠ (R j).val.witness i)
    (lcol : (R l).val.witness i ≠ (R j).val.witness i) (hne : h≠l) :
    basicRebate (R j).val i (.two (R h).val.witness (R l).val.witness) ≤ bestBasicRebate univ R j i := by
  classical
  have hp : (h,l) ∈ basicPairs univ R j i := by
    unfold basicPairs basicRivals
    simp [hcol,lcol,hne]
  apply le_max'
  exact mem_insert_of_mem <| mem_union_right _ <| mem_image.mpr ⟨(h,l),hp,rfl⟩

private theorem two_rival_slot_lower (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k)
    (he : bothEligible (fun l => (R l).val.witness) j i) :
    let W (l : Fin 3) := (R l).val.witness
    Schedule.z i+Schedule.j i+(Schedule.premium i+Schedule.j i)-ordinarySlotLoss W j i-boostSlotLoss W j i-
      36/(k:ℚ) ≤ bestBasicRebate univ R j i := by
  let W (l : Fin 3) := (R l).val.witness
  let h := (rivals j).1
  let l := (rivals j).2
  let p := RivalPiece.two (W h) (W l)
  let t := Rk k*outsideSurvival W i*(2-rivalSurvival W j)
  have hne : h≠l := (by decide : ∀ l : Fin 3, (rivals l).1≠(rivals l).2) j
  have he' := twoRival_stage_rebate_priorTriple_lower hk hr hT (R j).val (W h) (W l) i he.1 he.2
    (basicPiece (R j).val i p) (basicPiece_realizes (R j).val i p)
  dsimp only at he'
  have heq : (w k)^(k+i.val-tripleCoincidenceCount (W j) (W h) (W l) (Iio i)) *
      (2-(w k)^(k-pairCoincidenceCount (W h) (W l) univ)) = t := by
    have hP := prior_common_le_date W i
    unfold t Rk outsideSurvival rivalSurvival Schedule.r
    rw [← prior_common_count_eq_triple W j i,← pow_add, Nat.add_sub_assoc hP]
  have hslope : 0 ≤ Schedule.oldRebateSlope i := by
    have hy := (Schedule.normalizedBump_bounds hk hr hT i).1
    unfold Schedule.oldRebateSlope
    exact mul_nonneg (mul_nonneg (Schedule.lam_pos hk i).le (Schedule.a_pos hk i).le) (by positivity)
  have hg := mul_le_mul_of_nonneg_left (clipped_target_gap hk W j i) hslope
  rw [← mul_assoc] at hg
  have hLoss := hg.trans (slot_shortfall_charge hk W j i)
  have hE := old_slope_nominal_premium hk i
  have hOpt := two_in_options R j h l i he.1 he.2 hne
  change _ ≤ bestBasicRebate univ R j i
  change _ ≤ basicRebate (R j).val i p at he'
  rw [heq] at he'
  nlinarith only [he',hLoss,hE,hOpt]

/-- The retained base rebate and the portion of the two-rival premium used
in the cover argument at a finite slot. -/
def baselineSlot (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : ℚ :=
  (if i ∈ commonDates W then 0 else Schedule.z i+Schedule.j i)+
      (if bothEligible W j i then Schedule.premium i+Schedule.j i else 0)-
      (if i ∈ commonDates W then 0 else ordinarySlotLoss W j i)-
      boostSlotLoss W j i-36/(k:ℚ)

/-- Outside the common dates the base is always available. The extra
premium is claimed only for the slots with two rivals. -/
theorem basic_slot_rebate_lower (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k) :
    let W (l : Fin 3) := (R l).val.witness
    baselineSlot W j i ≤ bestBasicRebate univ R j i := by
  classical
  let W (l : Fin 3) := (R l).val.witness
  change (if i ∈ commonDates W then 0 else Schedule.z i+Schedule.j i)+
      (if bothEligible W j i then Schedule.premium i+Schedule.j i else 0)-
      (if i ∈ commonDates W then 0 else ordinarySlotLoss W j i)-
      boostSlotLoss W j i-36/(k:ℚ) ≤ _
  have hLoss := slot_losses_nonneg hk W j i
  have hErr : (0:ℚ) ≤ 36/(k:ℚ) := by positivity
  by_cases hc : i ∈ commonDates W
  · have hn : ¬bothEligible W j i := fun h => h.1 (common_agreement W i hc _ _)
    rw [if_pos hc,if_pos hc,if_neg hn]
    linarith only [best_nonneg univ R j i,hLoss.2,hErr]
  · rw [if_neg hc,if_neg hc]
    by_cases hb : bothEligible W j i
    · rw [if_pos hb]
      exact two_rival_slot_lower hk hr hT R j i hb
    · rw [if_neg hb]
      have he : ∃ t : Fin 3, W t i ≠ W j i := by
        by_contra! he
        exact hc ((mem_commonDates W i).mpr ⟨(he 0).trans (he 1).symm,(he 0).trans (he 2).symm⟩)
      obtain ⟨t,ht⟩ := he
      let p := RivalPiece.one (W t)
      have hbase := oneRival_prefix_rebate_lower hk hr hT (R j).val (W t) i ht
        (basicPiece (R j).val i p) (basicPiece_realizes (R j).val i p)
      have hopt := one_in_options R j t i ht
      change _ ≤ basicRebate (R j).val i p at hbase
      have h12 : Schedule.lam i*(12/(k:ℚ)) ≤ 36/(k:ℚ) :=
        (mul_le_of_le_one_left (by positivity) (Schedule.lam_mem i).2).trans
          (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
      have hP : 0 ≤ Schedule.premium i*priorCoincidenceFraction (W j) (W t) i := by
        have hc := Schedule.c_pos hk
        have hl := Schedule.lam_pos hk i
        unfold Schedule.premium priorCoincidenceFraction
        positivity
      linarith only [hbase,hopt,h12,hLoss.1,hLoss.2,hP]

theorem baseline_nonpos_of_common (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k)
    (hi : i ∈ commonDates W) : baselineSlot W j i ≤ 0 := by
  have hn : ¬bothEligible W j i := fun h => h.1 (common_agreement W i hi _ _)
  unfold baselineSlot
  simp only [if_pos hi,if_neg hn,add_zero,sub_zero]
  have he : (0:ℚ) ≤ 36/(k:ℚ) := by positivity
  linarith only [(slot_losses_nonneg hk W j i).2,he]

def clippedRivalTarget (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) : ℚ :=
  min (Rk k*outsideSurvival W i*(2-rivalSurvival W j)) (Schedule.A i)

theorem clipped_rival_comparison (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) (hE : bothEligible W j i) :
    Schedule.a i ≤ clippedRivalTarget W j i ∧ clippedRivalTarget W j i ≤ Schedule.A i ∧
      baselineSlot W j i+36/(k:ℚ) ≤ Schedule.z i+Schedule.j i+
        Schedule.oldRebateSlope i*(clippedRivalTarget W j i-Schedule.a i) := by
  have hs := mul_le_mul_of_nonneg_left (u_le_outsideSurvival hk W i) (rk_mem hk).1.le
  have hu : 0 ≤ Rk k*outsideSurvival W i := mul_nonneg (rk_mem hk).1.le (pow_nonneg (w_mem hk).1.le _)
  have ht := le_mul_of_one_le_right hu (by linarith only [rivalSurvival_le_one hk W j] : 1 ≤ 2-rivalSurvival W j)
  have ha : Schedule.a i ≤ Schedule.A i := by
    unfold Schedule.A
    exact le_mul_of_one_le_left (Schedule.a_pos hk i).le (by linarith only [Schedule.c_nonneg (by omega : 0<k)])
  refine ⟨le_min (hs.trans ht) ha,min_le_right _ _,?_⟩
  have hslope : 0 ≤ Schedule.oldRebateSlope i := by
    have h := (Schedule.normalizedBump_bounds hk hr hT i).1
    unfold Schedule.oldRebateSlope
    exact mul_nonneg (mul_nonneg (Schedule.lam_pos hk i).le (Schedule.a_pos hk i).le) (by positivity)
  have hg := mul_le_mul_of_nonneg_left (clipped_target_gap hk W j i) hslope
  rw [← mul_assoc] at hg
  have hLoss := hg.trans (slot_shortfall_charge hk W j i)
  have he := old_slope_nominal_premium hk i
  have hn : i ∉ commonDates W := fun hc => hE.1 (common_agreement W i hc _ _)
  unfold baselineSlot clippedRivalTarget
  simp only [if_neg hn,if_pos hE]
  nlinarith only [hLoss,he]

theorem clipped_rival_mass_lower (hk : 1 < k)
    (R : Fin 3 → RegularRecord k q) (j : Fin 3) (i : Fin k)
    (hE : bothEligible (fun l => (R l).val.witness) j i) :
    let W (l : Fin 3) := (R l).val.witness
    clippedRivalTarget W j i-36/(k:ℚ) ≤ sliceMass i (W j i)
      (basicPiece (R j).val i (.two (W (rivals j).1) (W (rivals j).2))) := by
  let W (l : Fin 3) := (R l).val.witness
  let a := (rivals j).1
  let b := (rivals j).2
  let S := basicPiece (R j).val i (.two (W a) (W b))
  have h := twoRival_mass_lower_from_priorTriple hk (R j).val (W a) (W b) i hE.1 hE.2 S
    (basicPiece_realizes (R j).val i (.two (W a) (W b)))
  have he : (w k)^(k+i.val-tripleCoincidenceCount (W j) (W a) (W b) (Iio i)) *
      (2-(w k)^(k-pairCoincidenceCount (W a) (W b) univ)) = Rk k*outsideSurvival W i*(2-rivalSurvival W j) := by
    have hp := prior_common_le_date W i
    unfold Rk outsideSurvival rivalSurvival Schedule.r
    rw [←prior_common_count_eq_triple W j i,←pow_add,Nat.add_sub_assoc hp]
  change (w k)^(k+i.val-tripleCoincidenceCount (W j) (W a) (W b) (Iio i)) *
      (2-(w k)^(k-pairCoincidenceCount (W a) (W b) univ))-36/(k:ℚ) ≤ _ at h
  rw [he] at h
  exact (sub_le_sub_right (min_le_left _ _) _).trans h

def dateAverage (E : Finset (Fin k)) (f : Fin k → ℚ) : ℚ := (∑ i ∈ E, f i)/(k:ℚ)

private theorem dateAverage_add (E : Finset (Fin k)) (f g : Fin k → ℚ) :
    dateAverage E (f+g) = dateAverage E f+dateAverage E g := by
  simp only [dateAverage,Pi.add_apply,sum_add_distrib,add_div]

private theorem dateAverage_sub (E : Finset (Fin k)) (f g : Fin k → ℚ) :
    dateAverage E (f-g) = dateAverage E f-dateAverage E g := by
  simp only [dateAverage,Pi.sub_apply,sum_sub_distrib,sub_div]

private theorem dateAverage_scale (E : Finset (Fin k)) (a : ℚ) (f : Fin k → ℚ) :
    dateAverage E (fun i => a*f i) = a*dateAverage E f := by
  rw [dateAverage,dateAverage,← mul_sum,mul_div_assoc]

def finiteFirstMoment (E : Finset (Fin k)) : ℚ := dateAverage E Schedule.u

def finiteSecondMoment (E : Finset (Fin k)) : ℚ := dateAverage E (fun i => (Schedule.u i)^2)

def dateDensity (E : Finset (Fin k)) : ℚ := E.card/(k:ℚ)

private theorem dateAverage_const (E : Finset (Fin k)) (a : ℚ) : dateAverage E (fun _ => a) = a*dateDensity E := by
  unfold dateAverage dateDensity
  rw [sum_const,nsmul_eq_mul,mul_comm (E.card:ℚ),mul_div_assoc]

private theorem dateAverage_const_univ (hk : 0 < k) (a : ℚ) :
    dateAverage (univ : Finset (Fin k)) (fun _ => a) = a := by
  rw [dateAverage_const,dateDensity,card_univ,Fintype.card_fin,div_self (by positivity),mul_one]

private theorem outside_first_moment (W : Fin 3 → Construction.Path k q) :
    finiteFirstMoment (univ \ commonDates W) = Ck k-finiteFirstMoment (commonDates W) := by
  unfold finiteFirstMoment dateAverage
  have h := congrArg (fun a : ℚ => a/(k:ℚ))
    (sum_sdiff (f := fun i : Fin k => Schedule.u i) (subset_univ (commonDates W)))
  rw [add_div,Schedule.average_u] at h
  exact eq_sub_of_add_eq h

private theorem outside_survival_average (W : Fin 3 → Construction.Path k q) :
    dateAverage (univ \ commonDates W) (outsideSurvival W) = 1-(w k)^(k-(commonDates W).card) := by
  classical
  let E := commonDates W
  let S : Finset (Fin k) := univ \ E
  let N := S.map Fin.valEmbedding
  have hprefix (i : Fin k) : precedingCount N i.val = i.val-priorCommon W i := by
    have ht : (N.filter (fun j => j < i.val)) = ((Iio i \ E).map Fin.valEmbedding) := by
      ext j
      simp only [N,S,mem_filter,Finset.mem_map,Finset.mem_sdiff,mem_univ,true_and,mem_Iio,Fin.valEmbedding_apply]
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,hzi⟩
        exact ⟨z,⟨hzi,hz⟩,rfl⟩
      · rintro ⟨z,⟨hzi,hz⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,hzi⟩
    unfold precedingCount priorCommon
    rw [ht,card_map,card_sdiff,Fin.card_Iio,inter_comm]
  have h := outside_prefix_survival (w k:ℝ) N
  have hc : N.card = k-E.card := by
    dsimp only [N,S]
    rw [card_map,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rw [hc] at h
  dsimp only [N] at h
  rw [sum_map] at h
  have hp (i : Fin k) : precedingCount (S.map Fin.valEmbedding) i.val = i.val-priorCommon W i := hprefix i
  have h' : (∑ i ∈ S, (1-w k)*(w k)^(i.val-priorCommon W i)) = 1-(w k)^(k-E.card) := by
    apply (Rat.cast_inj (α := ℝ)).mp
    push_cast
    simpa only [Fin.valEmbedding_apply,hp] using h
  rw [show 1-w k = 1/(k:ℚ) by change 1-(1-1/(k:ℚ)) = _; ring,
    ← mul_sum,mul_comm,mul_one_div] at h'
  exact h'

private theorem early_survival_average (k : ℕ) :
    dateAverage (univ.filter fun i : Fin k => Schedule.early i) Schedule.u = 1-Schedule.expT k := by
  let m := 91*k/500
  have hm : m ≤ k := by dsimp [m]; omega
  have he : (univ.filter fun i : Fin k => Schedule.early i) = univ \ lateDates k m := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    simp [lateDates,Schedule.early,m]
    omega
  have h := congrArg (fun a : ℚ => a/(k:ℚ))
    (sum_sdiff (f := fun i : Fin k => Schedule.u i) (subset_univ (lateDates k m)))
  rw [add_div,Schedule.average_u,late_survival_average hm] at h
  rw [he,dateAverage]
  change _ = 1-(w k)^m
  unfold Schedule.c at h
  linarith only [h]

theorem masked_old_average (hk : 1 < k) (E : Finset (Fin k)) :
    dateAverage E (fun i => Schedule.z i+Schedule.premium i) =
      finiteOrdinaryScale k*((3-Rk k)*finiteFirstMoment E-Rk k*finiteSecondMoment E) := by
  have h (i : Fin k) : Schedule.z i+Schedule.premium i =
    finiteOrdinaryScale k*((3-Rk k)*Schedule.u i-Rk k*(Schedule.u i)^2) := by
    unfold Schedule.z Schedule.premium
    rw [lam_a_sq_eq hk]
    unfold Schedule.a Schedule.c
    ring
  unfold finiteFirstMoment finiteSecondMoment dateAverage
  simp_rw [h]
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum]
  ring

private theorem masked_premium_average (hk : 1 < k) (E : Finset (Fin k)) :
    dateAverage E Schedule.premium = finiteOrdinaryScale k*Ck k*finiteFirstMoment E := by
  have h (i : Fin k) : Schedule.premium i = finiteOrdinaryScale k*Ck k*Schedule.u i := by
    unfold Schedule.premium
    rw [lam_a_sq_eq hk]
    ring
  rw [show (Schedule.premium : Fin k → ℚ) = fun i => finiteOrdinaryScale k*Ck k*Schedule.u i from funext h]
  exact dateAverage_scale E _ _

private theorem masked_bump_average (hk : 1 < k) (E : Finset (Fin k)) :
    dateAverage E Schedule.j ≤ (Rk k)^3*Ck k/2*(finiteFirstMoment E-finiteSecondMoment E)+Schedule.boost k*dateDensity E := by
  have hB : 0 ≤ Schedule.boost k := by
    have hR := (rk_mem hk).1
    have hC := Schedule.c_pos hk
    have heT : 0 ≤ Schedule.expT k := pow_nonneg (w_mem hk).1.le _
    have heT' : Schedule.expT k ≤ 1 := pow_le_one₀ (w_mem hk).1.le (w_mem hk).2
    unfold Schedule.boost
    positivity
  have h (i : Fin k) : Schedule.j i ≤
      (Rk k)^3*Ck k/2*(Schedule.u i-(Schedule.u i)^2)+Schedule.boost k := by
    unfold Schedule.j
    split_ifs <;> nlinarith only [hB]
  have hs := sum_le_sum (s := E) (fun i _ => h i)
  unfold finiteFirstMoment finiteSecondMoment dateAverage dateDensity
  apply (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib, sum_const,nsmul_eq_mul]
  ring

def finiteOrdinaryLoss (W : Fin 3 → Construction.Path k q) : ℚ :=
  (1+Ck k/2)*finiteOrdinaryScale k*((Ck k-finiteFirstMoment (commonDates W))*(∑ j, rivalSurvival W j)-
    3*Rk k*(1-(w k)^(k-(commonDates W).card)))

def finiteBoostLoss (W : Fin 3 → Construction.Path k q) : ℚ :=
  (7/25)*(Rk k)^3*(1-Schedule.expT k)^2*((∑ j, rivalSurvival W j)-3*Rk k)

private theorem ordinary_slot_sum (W : Fin 3 → Construction.Path k q) :
    (∑ j : Fin 3, dateAverage (univ \ commonDates W) (ordinarySlotLoss W j)) = finiteOrdinaryLoss W := by
  have he (j : Fin 3) : dateAverage (univ \ commonDates W) (ordinarySlotLoss W j) =
      (1+Ck k/2)*finiteOrdinaryScale k*((Ck k-finiteFirstMoment (commonDates W))*rivalSurvival W j-
        Rk k*(1-(w k)^(k-(commonDates W).card))) := by
    unfold ordinarySlotLoss
    rw [dateAverage_scale]
    have h : dateAverage (univ \ commonDates W) (fun i => Schedule.u i*rivalSurvival W j-Rk k*outsideSurvival W i) =
        (Ck k-finiteFirstMoment (commonDates W))*rivalSurvival W j-
          Rk k*(1-(w k)^(k-(commonDates W).card)) := by
      rw [show (fun i : Fin k => Schedule.u i*rivalSurvival W j-Rk k*outsideSurvival W i) =
        (fun i => rivalSurvival W j*Schedule.u i)-(fun i => Rk k*outsideSurvival W i) from by
          funext i; simp only [Pi.sub_apply]; ring]
      rw [dateAverage_sub,dateAverage_scale,dateAverage_scale,outside_survival_average,←finiteFirstMoment,outside_first_moment]
      ring
    rw [h]
  unfold finiteOrdinaryLoss
  simp_rw [he,← mul_sum,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem boost_slot_sum (W : Fin 3 → Construction.Path k q) :
    (∑ j : Fin 3, dateAverage univ (boostSlotLoss W j)) = finiteBoostLoss W := by
  have he (j : Fin 3) : dateAverage univ (boostSlotLoss W j) =
      (7/25)*(Rk k)^3*(1-Schedule.expT k)^2*(rivalSurvival W j-Rk k) := by
    unfold dateAverage boostSlotLoss
    rw [← sum_filter]
    let a := (7/25:ℚ)*(Rk k)^3*(1-Schedule.expT k)
    let b := rivalSurvival W j-Rk k
    change (∑ i ∈ univ.filter (fun i : Fin k => Schedule.early i), a*Schedule.u i*b)/(k:ℚ) = _
    rw [← sum_mul,← mul_sum]
    calc
      _ = a*b*dateAverage (univ.filter (fun i : Fin k => Schedule.early i)) Schedule.u := by unfold dateAverage; ring
      _ = _ := by rw [early_survival_average]; unfold a b; ring
  unfold finiteBoostLoss
  simp_rw [he,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

def rawCommonLoss (W : Fin 3 → Construction.Path k q) : ℚ :=
  3*dateAverage (commonDates W) (fun i => Schedule.z i+Schedule.premium i)+
    6*dateAverage (commonDates W) Schedule.j

def finiteCommonLoss (W : Fin 3 → Construction.Path k q) : ℚ :=
  (3*finiteOrdinaryScale k)*((3-Rk k)*finiteFirstMoment (commonDates W)-Rk k*finiteSecondMoment (commonDates W))+
    3*(Rk k)^3*Ck k*(finiteFirstMoment (commonDates W)-finiteSecondMoment (commonDates W))+
    6*Schedule.boost k*dateDensity (commonDates W)

def finitePairLoss (W : Fin 3 → Construction.Path k q) : ℚ :=
  2*finiteOrdinaryScale k*Ck k*finiteFirstMoment (pairDates W)+
    (Rk k)^3*Ck k*(finiteFirstMoment (pairDates W)-finiteSecondMoment (pairDates W))+
    2*Schedule.boost k*dateDensity (pairDates W)

theorem common_loss_upper (hk : 1 < k) (W : Fin 3 → Construction.Path k q) :
    rawCommonLoss W ≤ finiteCommonLoss W := by
  unfold rawCommonLoss
  rw [masked_old_average hk]
  have h := masked_bump_average hk (commonDates W)
  unfold finiteCommonLoss
  linarith only [h]

private theorem pair_loss_upper (hk : 1 < k) (W : Fin 3 → Construction.Path k q) :
    2*dateAverage (pairDates W) Schedule.premium+2*dateAverage (pairDates W) Schedule.j ≤ finitePairLoss W := by
  rw [masked_premium_average hk]
  have h := masked_bump_average hk (pairDates W)
  unfold finitePairLoss
  linarith only [h]

private theorem eligible_incidence_weighted (W : Fin 3 → Construction.Path k q) (i : Fin k) (v : ℚ) :
    (∑ j : Fin 3, if bothEligible W j i then v else 0) = 3*v-
      (if i ∈ commonDates W then 3*v else 0)-(if i ∈ pairDates W then 2*v else 0) := by
  classical
  have he (j : Fin 3) : (if bothEligible W j i then v else 0) = v-v*(if bothEligible W j i then 0 else 1) := by
    split_ifs <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := congrArg (fun a : ℕ => (a:ℚ)) (missing_both_incidence W i)
  push_cast at h
  rw [h]
  simp only [mem_commonDates,mem_pairDates]
  split_ifs <;> ring

def finiteNominalRebate (k : ℕ) : ℚ :=
  3*dateAverage (univ : Finset (Fin k)) (fun i => Schedule.z i+Schedule.premium i+2*Schedule.j i)

def finiteBaseline (W : Fin 3 → Construction.Path k q) : ℚ :=
  ∑ j, dateAverage univ (baselineSlot W j)

/-- Aggregate finite rebate bound, before any passage to the continuum.
All overlap losses are expressed using only mask moments and survival factors. -/
theorem finite_baseline_comparison (hk : 1 < k) (W : Fin 3 → Construction.Path k q) :
    finiteNominalRebate k-rawCommonLoss W-finitePairLoss W-finiteOrdinaryLoss W-finiteBoostLoss W-108/(k:ℚ) ≤
      finiteBaseline W := by
  classical
  let E := commonDates W
  let P := pairDates W
  let z := fun i : Fin k => Schedule.z i
  let d := fun i : Fin k => Schedule.premium i
  let h := fun i : Fin k => Schedule.j i
  let err : ℚ := 36/k
  let e := fun i : Fin k => if i ∈ E then 0 else z i+h i
  let r := fun j i => if bothEligible W j i then d i+h i else 0
  let o := fun j i => if i ∈ E then 0 else ordinarySlotLoss W j i
  let b := boostSlotLoss W
  have he : dateAverage univ e = dateAverage univ (z+h)-dateAverage E (z+h) := by
    unfold dateAverage e
    have hI (i : Fin k) : (if i ∈ E then 0 else z i+h i) = (if i∉E then z i+h i else 0) := by split_ifs <;> simp_all
    simp_rw [hI]
    rw [← sum_filter]
    have ht : (univ.filter fun i : Fin k => i∉E) = univ \ E := by ext i; simp
    rw [ht, sum_sdiff_eq_sub (subset_univ E),sub_div]
    rfl
  have hr' : (∑ j : Fin 3, dateAverage univ (r j)) =
      3*dateAverage univ (d+h)-3*dateAverage E (d+h)-2*dateAverage P (d+h) := by
    unfold dateAverage r
    rw [← sum_div,sum_comm]
    simp_rw [eligible_incidence_weighted W]
    change (∑ i : Fin k, (3*(d i+h i)-(if i∈E then 3*(d i+h i) else 0)-(if i∈P then 2*(d i+h i) else 0)))/k = _
    rw [sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum,← mul_sum]
    simp only [filter_mem_eq_of_subset (subset_univ _),Pi.add_apply]
    ring
  have ho : (∑ j : Fin 3, dateAverage univ (o j)) = finiteOrdinaryLoss W := by
    rw [← ordinary_slot_sum W]
    apply sum_congr rfl
    intro j _
    unfold dateAverage o
    have hI (i : Fin k) : (if i∈E then 0 else ordinarySlotLoss W j i) =
        (if i∉E then ordinarySlotLoss W j i else 0) := by split_ifs <;> simp_all
    simp_rw [hI,← sum_filter]
    have hh : (univ.filter fun i => i∉E) = univ \ E := by ext i; simp
    rw [hh]
  have hbase : 3*dateAverage univ (z+h)+3*dateAverage univ (d+h) = finiteNominalRebate k := by
    unfold finiteNominalRebate
    rw [← mul_add,← dateAverage_add]
    have heq : (z+h)+(d+h) = fun i => Schedule.z i+Schedule.premium i+2*Schedule.j i := by
      funext i
      simp only [Pi.add_apply,z,d,h]
      ring
    rw [heq]
  have hPair := pair_loss_upper hk W
  have hCommon : rawCommonLoss W = 3*dateAverage E (z+d)+6*dateAverage E h := rfl
  change 2*dateAverage P d+2*dateAverage P h ≤ finitePairLoss W at hPair
  rw [dateAverage_add] at hCommon
  have hErrEq : 3*err=108/(k:ℚ) := by unfold err; ring
  have hs' : (∑ j : Fin 3, (dateAverage univ e+dateAverage univ (r j)-dateAverage univ (o j)-
      dateAverage univ (b j)-err)) = finiteBaseline W := by
    unfold finiteBaseline
    apply sum_congr rfl
    intro j _
    change dateAverage univ e+dateAverage univ (r j)-dateAverage univ (o j)-dateAverage univ (b j)-err =
      dateAverage univ ((((e+r j)-o j)-b j)-(fun _ => err))
    rw [dateAverage_sub,dateAverage_sub,dateAverage_sub,dateAverage_add,dateAverage_const_univ (by omega)]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,ho,hr',boost_slot_sum W,
    sum_const,sum_const,card_univ,Fintype.card_fin,he] at hs'
  simp only [nsmul_eq_mul,Nat.cast_ofNat,dateAverage_add,hErrEq] at hs' hbase
  change finiteNominalRebate k-rawCommonLoss W-finitePairLoss W-finiteOrdinaryLoss W-finiteBoostLoss W-108/(k:ℚ) ≤ _
  linarith only [hs',hCommon,hPair,hbase]

theorem finite_rebate_comparison_raw (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 3 → RegularRecord k q) :
    let W (j : Fin 3) := (R j).val.witness
    finiteNominalRebate k-rawCommonLoss W-finitePairLoss W-finiteOrdinaryLoss W-finiteBoostLoss W-108/(k:ℚ) ≤
      ∑ j, averageBasicRebate univ R j := by
  let W (j : Fin 3) := (R j).val.witness
  apply (finite_baseline_comparison hk W).trans
  unfold finiteBaseline averageBasicRebate dateAverage
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => basic_slot_rebate_lower hk hr hT R j i) (Nat.cast_nonneg _)

theorem finite_rebate_comparison (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 3 → RegularRecord k q) :
    let W (j : Fin 3) := (R j).val.witness
    finiteNominalRebate k-finiteCommonLoss W-finitePairLoss W-finiteOrdinaryLoss W-finiteBoostLoss W-108/(k:ℚ) ≤
      ∑ j, averageBasicRebate univ R j := by
  dsimp only
  linarith only [finite_rebate_comparison_raw hk hr hT R,common_loss_upper hk (fun j => (R j).val.witness)]

private theorem w_limit : Tendsto (fun k => (w k:ℝ)) atTop (𝓝 1) := by
  simpa [Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)

theorem c_limit : Tendsto (fun k => (Ck k:ℝ)) atTop (𝓝 c) := by
  simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)

theorem boost_limit : Tendsto (fun k => (Schedule.boost k:ℝ)) atTop (𝓝 boost) := by
  have h := (((Schedule.tendsto_r.pow 3).const_mul (7/25:ℝ)).mul c_limit).mul
    (Schedule.tendsto_expT.mul (Schedule.tendsto_expT.const_sub (1:ℝ)))
  convert h using 1
  · funext k
    simp [Schedule.boost]
    ring
  · congr 1
    unfold boost
    ring

theorem nominal_rebate_limit :
    Tendsto (fun k => (finiteNominalRebate k:ℝ)) atTop (𝓝 (3*(Z+dbar)+6*H)) := by
  let ordinary (k : ℕ) : ℝ := (finiteOrdinaryScale k:ℝ)*((3-(Rk k:ℝ))*(Ck k:ℝ)-
    (Rk k:ℝ)*(1-(Rk k:ℝ)^2)/(1+(w k:ℝ)))
  have hA : Tendsto (fun k => (finiteOrdinaryScale k:ℝ)) atTop (𝓝 (r^3)) := by
    simpa [finiteOrdinaryScale,Pi.div_def] using (Schedule.tendsto_r.pow 3).div w_limit one_ne_zero
  have hS : Tendsto (fun k => (1-(Rk k:ℝ)^2)/(1+(w k:ℝ))) atTop (𝓝 ((1-r^2)/2)) := by
    simpa only [Pi.div_def,one_add_one_eq_two] using (Schedule.tendsto_r.pow 2).const_sub (1:ℝ) |>.div
      (w_limit.const_add (1:ℝ)) (by norm_num)
  have ht : Tendsto ordinary atTop (𝓝 (Z+dbar)) := by
    have h := hA.mul (((Schedule.tendsto_r.const_sub (3:ℝ)).mul c_limit).sub (Schedule.tendsto_r.mul hS))
    convert h using 1
    · funext k
      dsimp [ordinary,Pi.div_def]
      ring
    · congr 1
      unfold Z dbar c
      ring
  have ht' := (ht.const_mul (3:ℝ)).add (bumpAverage_limit.const_mul (6:ℝ))
  apply ht'.congr'
  filter_upwards [Schedule.eventually_slice_parameters] with k hk
  have hDec : finiteNominalRebate k =
      3*dateAverage (univ : Finset (Fin k)) (fun i => Schedule.z i+Schedule.premium i)+6*bumpAverage k := by
    unfold finiteNominalRebate dateAverage
    rw [sum_add_distrib,add_div,← mul_sum]
    have h : (∑ i : Fin k, Schedule.j i)/(k:ℚ) = bumpAverage k := bump_average_eq hk.1
    rw [mul_div_assoc,h]
    ring
  rw [hDec,masked_old_average hk.1]
  unfold finiteFirstMoment finiteSecondMoment dateAverage
  rw [Schedule.average_u, Schedule.average_u_sq k hk.1]
  push_cast
  unfold ordinary
  ring

private theorem average_uniform_difference {k : ℕ} (hk : 0 < k) (E : Finset (Fin k))
    (f : Fin k → ℚ) (g : Fin k → ℝ) {D : ℝ} (hD : 0 ≤ D) (h : ∀ i ∈ E, |(f i:ℝ)-g i| ≤ D) :
    |(dateAverage E f:ℝ)-(∑ i ∈ E, g i)/k| ≤ D := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hcard : (E.card:ℝ) ≤ k := by exact_mod_cast (by simpa using card_le_univ E : E.card ≤ k)
  unfold dateAverage
  push_cast
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hk']
  have hs : |∑ i ∈ E, ((f i:ℝ)-g i)| ≤ (E.card:ℝ)*D :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by simp [nsmul_eq_mul]))
  apply (div_le_div_of_nonneg_right hs hk'.le).trans
  exact (div_le_iff₀ hk').mpr (by simpa only [mul_comm D] using mul_le_mul_of_nonneg_right hcard hD)

theorem grid_moment_differences {k : ℕ} (hk : 0 < k) (E : Finset (Fin k)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hc : ∀ n ≤ 2*k, |(w k:ℝ)^n-Real.exp (-(n:ℝ)/k)| ≤ δ) :
    |(finiteFirstMoment E:ℝ)-firstMoment (dateSet E)| ≤ δ+2/k ∧
    |(finiteSecondMoment E:ℝ)-secondMoment (dateSet E)| ≤ δ+2/k := by
  have h1 := average_uniform_difference hk E Schedule.u (fun i => Real.exp (-(i.val:ℝ)/k)) hδ
    (fun i _ => by simpa [Schedule.u] using hc i.val (by have := i.isLt; omega))
  have h2 := average_uniform_difference hk E (fun i => (Schedule.u i)^2)
    (fun i => Real.exp (-(2:ℝ)*((i.val:ℝ)/k))) hδ (fun i _ => by
      have hh := hc (2*i.val) (Nat.mul_le_mul_left _ i.isLt.le)
      rw [Nat.cast_mul] at hh
      have he : -(↑(2:ℕ)*(i.val:ℝ))/k = -(2:ℝ)*((i.val:ℝ)/k) := by push_cast; ring
      rw [he,mul_comm (2:ℕ),pow_mul] at hh
      simpa [Schedule.u] using hh)
  have hg1 := dateSet_exponential_error hk E (by norm_num : 0 ≤ (1:ℝ))
  have hg2 := dateSet_exponential_error hk E (by norm_num : 0 ≤ (2:ℝ))
  change |(∫ s in dateSet E, Real.exp (-(1:ℝ)*s))-(∑ i ∈ E, Real.exp (-(1:ℝ)*((i.val:ℝ)/k)))/k| ≤ _ at hg1
  have harg (x : ℝ) : -(x/k)= -x/k := by ring
  simp only [neg_one_mul,harg] at hg1
  have he (s : ℝ) : Real.exp (-(2:ℝ)*s) = (Real.exp (-s))^2 := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  change |(∫ s in dateSet E, Real.exp (-(2:ℝ)*s))-(∑ i ∈ E, Real.exp (-(2:ℝ)*((i.val:ℝ)/k)))/k| ≤ _ at hg2
  simp_rw [he] at hg2
  simp_rw [he] at h2
  have hkR : (0:ℝ) ≤ k := Nat.cast_nonneg _
  constructor
  · have hF : |(∑ i ∈ E, Real.exp (-(i.val:ℝ)/k))/k-firstMoment (dateSet E)| ≤ 1/k := by
      simpa only [abs_sub_comm,firstMoment] using hg1
    have h12 : (1:ℝ)/k ≤ 2/k := div_le_div_of_nonneg_right (by norm_num) hkR
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 hF).trans (add_le_add le_rfl h12))
  · exact (abs_sub_le _ _ _).trans (add_le_add h2 (by simpa only [abs_sub_comm,secondMoment] using hg2))

private theorem r_mul_exp_fraction_eq {k n : ℕ} (hk : 0 < k) (hn : n ≤ k) :
    Real.exp (-(↑(k-n):ℝ)/k) = r*Real.exp ((n:ℝ)/k) := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [r,← Real.exp_add,Nat.cast_sub hn]
  congr 1
  field_simp
  ring

/-- A common shrinking error for a continuous expression evaluated on two
compactly bounded input vectors with uniformly vanishing discrepancies. -/
theorem compact_modulus {α : Type} [PseudoMetricSpace α] {K : Set α} (hK : IsCompact K)
    {F : α → ℝ} (hF : ContinuousOn F K) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ a k → |F x-F y| ≤ e k := by
  classical
  have hu := Metric.uniformContinuousOn_iff_le.mp (hK.uniformContinuousOn_of_continuous hF)
  obtain ⟨d,hd,hBound⟩ := hu 1 (by norm_num)
  let S (k : ℕ) : Set ℝ := insert 0 {v | ∃ x ∈ K, ∃ y ∈ K, dist x y ≤ a k ∧ |F x-F y|=v}
  let e (k : ℕ) := sSup (S k)
  have hS (k : ℕ) : (S k).Nonempty := ⟨0,by simp [S]⟩
  have hSmall (d' : ℝ) (hd' : 0 < d') : ∀ᶠ k in atTop, a k ≤ d' :=
    (ha.eventually_lt_const hd').mono fun _ h => h.le
  have hbound (k : ℕ) (hk : a k ≤ d) : BddAbove (S k) := by
    refine ⟨1,?_⟩
    intro v hv
    rcases hv with rfl | ⟨x,hx,y,hy,hdist,rfl⟩
    · norm_num
    · simpa only [Real.dist_eq] using hBound x hx y hy (hdist.trans hk)
  refine ⟨e,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨d',hd',hmod⟩ := hu (ε/2) (by positivity)
    filter_upwards [hSmall d hd,hSmall d' hd'] with k hk hk'
    have he0 : 0 ≤ e k := le_csSup (hbound k hk) (by simp [S])
    rw [Real.dist_eq,sub_zero,abs_of_nonneg he0]
    have hε' : e k ≤ ε/2 := by
      apply csSup_le (hS k)
      intro v hv
      rcases hv with rfl | ⟨x,hx,y,hy,hdist,rfl⟩
      · positivity
      · simpa only [Real.dist_eq] using hmod x hx y hy (hdist.trans hk')
    exact hε'.trans_lt (half_lt_self hε)
  · filter_upwards [hSmall d hd] with k hk x hx y hy hdist
    exact le_csSup (hbound k hk) (Set.mem_insert_of_mem _ ⟨x,hx,y,hy,hdist,rfl⟩)

private def lossCube : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-4:ℝ) 4)

private def lossEvaluator (v : Fin 12 → ℝ) : ℝ :=
  let R := v 0
  let C := 1-R
  let D := R^3/max (1/2) (v 1)
  let b := v 2
  let et := v 3
  let e₁ := v 4
  let e₂ := v 5
  let p₁ := v 6
  let p₂ := v 7
  let vs := v 8
  let tail := v 9
  let x := v 10
  let y := v 11
  (3*D)*((3-R)*e₁-R*e₂)+3*R^3*C*(e₁-e₂)+6*b*x +
    2*D*C*p₁+R^3*C*(p₁-p₂)+2*b*y +
    (1+C/2)*D*((C-e₁)*vs-3*R*(1-tail)) +
    (7/25)*R^3*(1-et)^2*(vs-3*R)

private theorem lossEvaluator_continuous : Continuous lossEvaluator := by
  unfold lossEvaluator
  dsimp only
  have hd (v : Fin 12 → ℝ) : max (1/2 : ℝ) (v 1) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _)).ne'
  fun_prop

private def finiteLossInputs (W : Fin 3 → Construction.Path k q) : Fin 12 → ℝ :=
  ![(Rk k:ℝ),(w k:ℝ),(Schedule.boost k:ℝ),(Schedule.expT k:ℝ),
    (finiteFirstMoment (commonDates W):ℝ),(finiteSecondMoment (commonDates W):ℝ),
    (finiteFirstMoment (pairDates W):ℝ),(finiteSecondMoment (pairDates W):ℝ),
    (∑ j : Fin 3, (rivalSurvival W j:ℝ)),((w k:ℝ)^(k-(commonDates W).card)),
    commonFraction W,pairOnlyFraction W]

private def idealLossInputs (W : Fin 3 → Construction.Path k q) : Fin 12 → ℝ :=
  ![r,1,boost,earlyExp,
    firstMoment (dateSet (commonDates W)),secondMoment (dateSet (commonDates W)),
    firstMoment (dateSet (pairDates W)),secondMoment (dateSet (pairDates W)),
    r*(∑ j, Real.exp (pairFraction W j)),r*Real.exp (commonFraction W),
    commonFraction W,pairOnlyFraction W]

private theorem finite_evaluation (W : Fin 3 → Construction.Path k q) (hw : (1/2:ℝ) ≤ (w k:ℝ)) :
    lossEvaluator (finiteLossInputs W) =
      (finiteCommonLoss W+finitePairLoss W+finiteOrdinaryLoss W+finiteBoostLoss W:ℚ) := by
  unfold lossEvaluator finiteCommonLoss finitePairLoss finiteOrdinaryLoss finiteBoostLoss finiteOrdinaryScale dateDensity
  push_cast
  have hw' : max ((2:ℝ)⁻¹) (w k:ℝ) = (w k:ℝ) := max_eq_right (by simpa using hw)
  simp [finiteLossInputs,hw',Schedule.c,commonFraction,pairOnlyFraction]
  ring

def hitExcess (W : Fin 3 → Construction.Path k q) : ℝ :=
  r^2*((∑ j, Real.exp (pairFraction W j))-3)-r^3*(Real.exp (2*commonFraction W+pairOnlyFraction W)-1)

def idealBoostLoss (W : Fin 3 → Construction.Path k q) : ℝ :=
  6*boost*commonFraction W+2*boost*pairOnlyFraction W+
    (7/25)*(1-earlyExp)^2*r^4*((∑ j, Real.exp (pairFraction W j))-3)

def idealThreeLoss (W : Fin 3 → Construction.Path k q) : ℝ :=
  rawOldSmooth (commonFraction W) (pairOnlyFraction W) (∑ j, Real.exp (pairFraction W j))
    (firstMoment (dateSet (commonDates W))) (secondMoment (dateSet (commonDates W)))
    (firstMoment (dateSet (pairDates W))) (secondMoment (dateSet (pairDates W))) + idealBoostLoss W

private theorem ideal_evaluation (W : Fin 3 → Construction.Path k q) :
    lossEvaluator (idealLossInputs W)-hitExcess W = idealThreeLoss W := by
  unfold lossEvaluator idealThreeLoss rawOldSmooth idealBoostLoss hitExcess smoothK
  have hmax : max ((2:ℝ)⁻¹) 1 = 1 := max_eq_right (by norm_num)
  simp [idealLossInputs,hmax,c]
  ring

theorem date_average_in_unit (hk : 0 < k) (E : Finset (Fin k)) (f : Fin k → ℚ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) : 0 ≤ dateAverage E f ∧ dateAverage E f ≤ 1 := by
  have hk' : 0 < (k:ℚ) := by exact_mod_cast hk
  refine ⟨div_nonneg (sum_nonneg (fun i _ => (hf i).1)) hk'.le,?_⟩
  apply (div_le_one hk').mpr
  have h : (∑ i ∈ E, f i) ≤ (E.card:ℚ) :=
    (sum_le_sum fun i _ => (hf i).2).trans_eq (by simp [nsmul_eq_mul])
  exact h.trans (by exact_mod_cast (by simpa using card_le_univ E : E.card ≤ k))

private theorem finite_inputs_bounded (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (i : Fin 12) :
    0 ≤ finiteLossInputs W i ∧ finiteLossInputs W i ≤ 3 := by
  have hR : 0 ≤ (Rk k:ℝ) ∧ (Rk k:ℝ) ≤ 1 :=
    ⟨by exact_mod_cast (rk_mem hk).1.le,by exact_mod_cast (rk_mem hk).2⟩
  have hW : 0 ≤ (w k:ℝ) ∧ (w k:ℝ) ≤ 1 :=
    ⟨by exact_mod_cast (w_mem hk).1.le,by exact_mod_cast (w_mem hk).2⟩
  have hT : 0 ≤ (Schedule.expT k:ℝ) ∧ (Schedule.expT k:ℝ) ≤ 1 := by
    unfold Schedule.expT
    push_cast
    exact ⟨pow_nonneg hW.1 _,pow_le_one₀ hW.1 hW.2⟩
  have hB : 0 ≤ (Schedule.boost k:ℝ) ∧ (Schedule.boost k:ℝ) ≤ 1 := by
    have hC : 0 ≤ (Ck k:ℝ) ∧ (Ck k:ℝ) ≤ 1 := by
      change 0 ≤ ((Schedule.c k:ℚ):ℝ) ∧ ((Schedule.c k:ℚ):ℝ) ≤ 1
      unfold Schedule.c
      push_cast
      exact ⟨sub_nonneg.mpr hR.2,sub_le_self _ hR.1⟩
    have hmul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
        0 ≤ a*b ∧ a*b ≤ 1 := ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
    unfold Schedule.boost
    push_cast
    exact hmul (hmul (hmul (hmul (by norm_num) ⟨pow_nonneg hR.1 _,pow_le_one₀ hR.1 hR.2⟩) hC) hT)
      ⟨sub_nonneg.mpr hT.2,sub_le_self _ hT.1⟩
  have hM1 (E : Finset (Fin k)) : 0 ≤ (finiteFirstMoment E:ℝ) ∧ (finiteFirstMoment E:ℝ) ≤ 1 := by
    have h := date_average_in_unit (show 0<k by omega) E Schedule.u (fun i => ⟨(u_mem hk i).1.le,(u_mem hk i).2⟩)
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have hM2 (E : Finset (Fin k)) : 0 ≤ (finiteSecondMoment E:ℝ) ∧ (finiteSecondMoment E:ℝ) ≤ 1 := by
    have h := date_average_in_unit (show 0<k by omega) E (fun i => (Schedule.u i)^2)
      (fun i => ⟨sq_nonneg _,pow_le_one₀ (u_mem hk i).1.le (u_mem hk i).2⟩)
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  have hVS : 0 ≤ (∑ j : Fin 3, (rivalSurvival W j:ℝ)) ∧ (∑ j : Fin 3, (rivalSurvival W j:ℝ)) ≤ 3 := by
    constructor
    · exact sum_nonneg fun j _ => by
        exact_mod_cast (pow_nonneg (w_mem hk).1.le _ : (0:ℚ) ≤ rivalSurvival W j)
    · exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => by exact_mod_cast rivalSurvival_le_one hk W j)).trans_eq (by simp)
  have hTail : 0 ≤ (w k:ℝ)^(k-(commonDates W).card) ∧ (w k:ℝ)^(k-(commonDates W).card) ≤ 1 :=
    ⟨pow_nonneg hW.1 _,pow_le_one₀ hW.1 hW.2⟩
  obtain ⟨hx,hy,hxy⟩ := empirical_fractions_triangle (W := W) (show 0<k by omega)
  have hx' : commonFraction W ≤ 1 := by linarith
  have hy' : pairOnlyFraction W ≤ 1 := by linarith
  have hEc := hM1 (commonDates W)
  have hEc' := hM2 (commonDates W)
  have hPc := hM1 (pairDates W)
  have hPc' := hM2 (pairDates W)
  fin_cases i
  · exact ⟨hR.1,hR.2.trans (by norm_num)⟩
  · exact ⟨hW.1,hW.2.trans (by norm_num)⟩
  · exact ⟨hB.1,hB.2.trans (by norm_num)⟩
  · exact ⟨hT.1,hT.2.trans (by norm_num)⟩
  · exact ⟨hEc.1,hEc.2.trans (by norm_num)⟩
  · exact ⟨hEc'.1,hEc'.2.trans (by norm_num)⟩
  · exact ⟨hPc.1,hPc.2.trans (by norm_num)⟩
  · exact ⟨hPc'.1,hPc'.2.trans (by norm_num)⟩
  · exact hVS
  · exact ⟨hTail.1,hTail.2.trans (by norm_num)⟩
  · exact ⟨hx,hx'.trans (by norm_num)⟩
  · exact ⟨hy,hy'.trans (by norm_num)⟩

private theorem uniform_loss_input :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
      finiteLossInputs W ∈ lossCube ∧ idealLossInputs W ∈ lossCube ∧
      dist (finiteLossInputs W) (idealLossInputs W) ≤ e k := by
  obtain ⟨surv,ht,h⟩ := Schedule.uniform_survival_limit 2
  let s (k : ℕ) := max 0 (surv k)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_const_nhds (x := (0:ℝ))).max ht
  let e (k : ℕ) := |(Rk k:ℝ)-r|+|(w k:ℝ)-1|+|(Schedule.boost k:ℝ)-boost|+
    |(Schedule.expT k:ℝ)-earlyExp|+3*s k+2/k
  have he : Tendsto e atTop (𝓝 0) := by
    have h₁ := (Schedule.tendsto_r.sub_const r).abs
    have h₂ := (w_limit.sub_const (1:ℝ)).abs
    have h₃ := (boost_limit.sub_const boost).abs
    have h₄ := (Schedule.tendsto_expT.sub_const earlyExp).abs
    have h₅ := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (2:ℝ)
    simpa [e,div_eq_mul_inv] using ((((h₁.add h₂).add h₃).add h₄).add (hs.const_mul (3:ℝ))).add h₅
  refine ⟨e,he,?_⟩
  filter_upwards [h,eventually_ge_atTop 2,he.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hkS hk he1 q W
  have hk₁ : 1 < k := hk
  have hk₀ : 0 < k := by omega
  have hs₀ : 0 ≤ s k := le_max_left _ _
  have hδ : ∀ n ≤ 2*k, |(w k:ℝ)^n-Real.exp (-(n:ℝ)/k)| ≤ s k :=
    fun n hn => (hkS n hn).trans (le_max_right _ _)
  obtain ⟨hE,hE'⟩ := grid_moment_differences hk₀ (commonDates W) hs₀ hδ
  obtain ⟨hP,hP'⟩ := grid_moment_differences hk₀ (pairDates W) hs₀ hδ
  have ht (n : ℕ) (hn : n ≤ k) : |(w k:ℝ)^(k-n)-r*Real.exp ((n:ℝ)/k)| ≤ s k := by
    have h := hδ (k-n) (by omega)
    rwa [r_mul_exp_fraction_eq hk₀ hn] at h
  have hVj (j : Fin 3) : |(rivalSurvival W j:ℝ)-r*Real.exp (pairFraction W j)| ≤ s k := by
    unfold rivalSurvival pairFraction
    push_cast
    exact ht _ (rival_count_le W j)
  have hV : |(∑ j : Fin 3, (rivalSurvival W j:ℝ))-r*(∑ j, Real.exp (pairFraction W j))| ≤ 3*s k := by
    rw [mul_sum,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hVj j).trans_eq (by simp [nsmul_eq_mul]))
  have hTail : |(w k:ℝ)^(k-(commonDates W).card)-r*Real.exp (commonFraction W)| ≤ s k :=
    ht _ (by simpa using card_le_univ (commonDates W))
  have he0 : 0 ≤ e k := by unfold e; positivity
  have hCoord (i : Fin 12) : |finiteLossInputs W i-idealLossInputs W i| ≤ e k := by
    fin_cases i <;> simp only [finiteLossInputs,idealLossInputs,Matrix.cons_val_zero',Matrix.cons_val_succ',sub_self,abs_zero] <;>
      unfold e <;> linarith only [hE,hE',hP,hP',hV,hTail,hs₀,(Nat.cast_nonneg k : (0:ℝ) ≤ k),
        (show (0:ℝ)≤2/k by positivity),abs_nonneg ((Rk k:ℝ)-r),abs_nonneg ((w k:ℝ)-1),
        abs_nonneg ((Schedule.boost k:ℝ)-boost),abs_nonneg ((Schedule.expT k:ℝ)-earlyExp)]
  refine ⟨?_,?_,(dist_pi_le_iff he0).mpr (fun i => by simpa only [Real.dist_eq] using hCoord i)⟩
  · intro i _
    have hb := finite_inputs_bounded hk₁ W i
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
  · intro i _
    have hb := finite_inputs_bounded hk₁ W i
    have hh := abs_le.mp (hCoord i)
    exact ⟨by linarith [hb.1,hh.2],by linarith [hb.2,hh.1]⟩

theorem uniform_three_loss_comparison :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
      (finiteCommonLoss W+finitePairLoss W+finiteOrdinaryLoss W+finiteBoostLoss W:ℚ)-hitExcess W ≤
        idealThreeLoss W+e k := by
  obtain ⟨a,ha,hinput⟩ := uniform_loss_input
  have hK : IsCompact lossCube := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨e,he,hcomp⟩ := compact_modulus hK lossEvaluator_continuous.continuousOn ha
  refine ⟨e,he,?_⟩
  filter_upwards [hinput,hcomp,w_limit.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with k hk hC hw q W
  obtain ⟨h₁,h₂,h₃⟩ := hk q W
  have hh := (abs_le.mp (hC (finiteLossInputs W) h₁ (idealLossInputs W) h₂ h₃)).2
  rw [finite_evaluation W hw.le] at hh
  have hi := ideal_evaluation W
  linarith only [hh,hi]

def idealSynchronousCredit (W : Fin 3 → Construction.Path k q) : ℝ :=
  syncMomentDeduction (commonFraction W) (pairOnlyFraction W) (commonFraction W)
    (firstMoment (dateSet (commonDates W))) (secondMoment (dateSet (commonDates W)))

def idealEarlyRecovery (W : Fin 3 → Construction.Path k q) : ℝ := 3*r*boost*commonFraction W

theorem ideal_three_loss_le_checked_flags (hk : 0 < k) (W : Fin 3 → Construction.Path k q) (sync rec : Bool) :
    idealThreeLoss W-(if sync then idealSynchronousCredit W else 0)-(if rec then idealEarlyRecovery W else 0) ≤
      ThreeRecords.shortfall sync rec (commonFraction W) (pairOnlyFraction W) := by
  let x := commonFraction W
  let y := pairOnlyFraction W
  let a := pairFraction W 0-x
  let b := pairFraction W 1-x
  let d := pairFraction W 2-x
  let E := commonDates W
  let P := pairDates W
  obtain ⟨hx,hy,hxy⟩ := empirical_fractions_triangle (W := W) hk
  have ha : 0 ≤ a := sub_nonneg.mpr (pair_fraction_bounds (W := W) 0).1
  have hb : 0 ≤ b := sub_nonneg.mpr (pair_fraction_bounds (W := W) 1).1
  have hd : 0 ≤ d := sub_nonneg.mpr (pair_fraction_bounds (W := W) 2).1
  have hy' : y = a+b+d := by
    have h := pair_fraction_sum W
    rw [Fin.sum_univ_three] at h
    dsimp [x,y,a,b,d]
    linarith only [h]
  have hS : (∑ j, Real.exp (pairFraction W j)) =
      Real.exp (x+a)+Real.exp (x+b)+Real.exp (x+d) := by
    rw [Fin.sum_univ_three]
    have hw (t : ℝ) : x+(t-x)=t := by ring
    simp [a,b,d,hw]
  have hxy' : x+a+b+d ≤ 1 := by linarith only [hy',hxy]
  have hBo := boost_loss_bound rec (x := x) (a := a) (b := b) (d := d)
    (lostE := (if rec then 6-3*r else 6)*boost*x)
    (lostP := 2*boost*y)
    (lostPremium := (7/25)*(1-earlyExp)^2*r^4*((∑ j, Real.exp (pairFraction W j))-3))
    ha hb hd hxy' (by simp) (by rw [←hy']) (by rw [hS])
  rw [←hy'] at hBo
  have hBoost : idealBoostLoss W-(if rec then idealEarlyRecovery W else 0) ≤ boostPacked rec x y := by
    unfold idealBoostLoss idealEarlyRecovery
    change 6*boost*x+2*boost*y+7/25*(1-earlyExp)^2*r^4*((∑ j, Real.exp (pairFraction W j))-3)-
      (if rec then 3*r*boost*x else 0) ≤ _
    cases rec <;> simp only [Bool.false_eq_true,if_false,if_true,sub_zero] at hBo ⊢ <;> linarith only [hBo]
  have hAna := analytic_shortfall_bound sync rec hx ha hb hd hy' hxy
    (dateSet_measurable E) (dateSet_measurable P) (dateSet_subset E) (dateSet_subset P)
    (dateSets_disjoint (common_pair_disjoint W)) (dateSet_mass E) (dateSet_mass P) hBoost
  rw [←hS,packed_shortfall_eq_checked] at hAna
  unfold idealThreeLoss idealSynchronousCredit
  change _ + idealBoostLoss W-(if sync then _ else 0)-(if rec then _ else 0) ≤ _
  linarith only [hAna]

theorem ideal_three_loss_le_checked (hk : 0 < k) (W : Fin 3 → Construction.Path k q) :
    idealThreeLoss W ≤ ThreeRecords.shortfall false false (commonFraction W) (pairOnlyFraction W) := by
  simpa only [Bool.false_eq_true,if_false,sub_zero] using ideal_three_loss_le_checked_flags hk W false false

private theorem ideal_three_loss_upper (hshortfall : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 →
    ThreeRecords.shortfall false false x y ≤ 27/10000) (hk : 0 < k) (W : Fin 3 → Construction.Path k q) :
    idealThreeLoss W ≤ 27/10000 := by
  obtain ⟨hx,hy,hxy⟩ := empirical_fractions_triangle (W := W) hk
  exact (ideal_three_loss_le_checked hk W).trans (hshortfall _ _ hx hy hxy)

/-- The arbitrary three-record budget in the actual finite model. This is
the deletion base used by the four-record near-hit branch. -/
theorem uniform_three_basic_budget_lower_of_shortfall
    (hshortfall : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 1 →
      ThreeRecords.shortfall false false x y ≤ 27/10000) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (R : Fin 3 → RegularRecord k q),
        G-27/10000-beta-e k ≤ (basicBudget hk univ R univ:ℝ) := by
  obtain ⟨eLoss,hLoss,hLosses⟩ := uniform_three_loss_comparison
  obtain ⟨eHit,hHit,hHits⟩ := uniform_jointHit_and_near_limit (ι := Fin 3) 3
  let e (k : ℕ) := 3*|(Schedule.opening k:ℝ)-opening|+3*|(Ck k:ℝ)-c|+
    |(finiteNominalRebate k:ℝ)-(3*(Z+dbar)+6*H)|+eHit k+eLoss k+108/k
  refine ⟨e,?_,?_⟩
  · have h₁ := (Schedule.tendsto_opening.sub_const opening).abs.const_mul (3:ℝ)
    have h₂ := (c_limit.sub_const c).abs.const_mul (3:ℝ)
    have h₃ := (nominal_rebate_limit.sub_const (3*(Z+dbar)+6*H)).abs
    have h₄ := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (108:ℝ)
    simpa [e,div_eq_mul_inv] using (((((h₁.add h₂).add h₃).add hHit).add hLoss).add h₄)
  · filter_upwards [hLosses,hHits,Schedule.eventually_slice_parameters] with k hLo hHi hp hk q R
    let W (j : Fin 3) := (R j).val.witness
    have hLo' := hLo q W
    have hh := (abs_le.mp (hHi q univ W univ_nonempty (by simp)).1).1
    rw [three_exponential_jointHit hk] at hh
    have hhe : -eHit k ≤ (inventoryMass (jointHitGoods univ W):ℝ)-(c^3+hitExcess W) := by
      unfold hitExcess
      linarith only [hh]
    have hReb := (Rat.cast_le (K := ℝ)).mpr (finite_rebate_comparison hp.1 hp.2.1 hp.2.2 R)
    push_cast at hReb
    have hReb' : (finiteNominalRebate k:ℝ)-
        ((finiteCommonLoss W+finitePairLoss W+finiteOrdinaryLoss W+finiteBoostLoss W:ℚ):ℝ)-
        108/(k:ℝ) ≤ ∑ j, (averageBasicRebate univ R j:ℝ) := by
      push_cast
      change (finiteNominalRebate k:ℝ)-(finiteCommonLoss W:ℝ)-(finitePairLoss W:ℝ)-
        (finiteOrdinaryLoss W:ℝ)-(finiteBoostLoss W:ℝ)-108/(k:ℝ) ≤ _ at hReb
      linarith only [hReb]
    have ho := neg_abs_le ((Schedule.opening k:ℝ)-opening)
    have hc := le_abs_self ((Ck k:ℝ)-c)
    change (Schedule.c k:ℝ)-c ≤ _ at hc
    have hn := neg_abs_le ((finiteNominalRebate k:ℝ)-(3*(Z+dbar)+6*H))
    have hid := ideal_three_loss_upper hshortfall hk W
    unfold basicBudget deletionBudget
    rw [wholeHitProbability_inventory hk univ univ W Subset.rfl]
    push_cast
    simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat]
    have hq : (8703/(10:ℝ)^8)=b₂ := rfl
    rw [hq]
    have hN := nominal_three_at_U
    unfold nominalThreeBudget at hN
    have hu : opening = U+b₂ := rfl
    unfold e
    linarith only [hhe,hReb',hLo',ho,hc,hn,hid,hN,hu]

end
end SubadditiveProphet.Budgets.ThreeInventory
