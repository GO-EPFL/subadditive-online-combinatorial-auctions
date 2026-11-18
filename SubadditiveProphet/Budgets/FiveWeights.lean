import SubadditiveProphet.Budgets.FivePremium
import SubadditiveProphet.Budgets.BaseAverages

/-! Extremal date weights for the two five-record premiums. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction
noncomputable section

variable {ι : Type} {k q : ℕ}

private theorem survival_weight_sum_le {k : ℕ} (hk : 1 < k) (Z : Finset (Fin k)) :
    (∑ i ∈ Z, (Schedule.u i:ℝ)/(k:ℝ)) ≤ 1-(Schedule.w k:ℝ)^Z.card := by
  let f (i : Fin k) := (Schedule.u i:ℝ)/(k:ℝ)
  let T := lateDates k Z.card
  have hcard : Z.card ≤ k := by simpa using card_le_univ Z
  have hw : 0 ≤ (Schedule.w k:ℝ) := by exact_mod_cast (Schedule.w_pos hk).le
  have hw' : (Schedule.w k:ℝ) ≤ 1 := by exact_mod_cast (Schedule.w_lt_one (by omega : 0 < k)).le
  have hf : Antitone f := by
    intro i j hij
    unfold f
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [Schedule.u,Rat.cast_pow] using pow_le_pow_of_le_one hw hw' hij
  have hMax := earlyDates_max_sum Z f hf
  have hSplit := sum_sdiff (f := f) (subset_univ T)
  have hFull : ∑ i : Fin k, f i = (Schedule.c k:ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Schedule.average_u k)
    push_cast at h
    rw [sum_div] at h
    exact h
  have hTail : ∑ i ∈ T, f i = (Schedule.w k:ℝ)^Z.card-(Schedule.r k:ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (late_survival_average hcard)
    push_cast at h
    rw [sum_div] at h
    exact h
  have hc : (Schedule.c k:ℝ) = 1-(Schedule.r k:ℝ) := by simp [Schedule.c]
  change ∑ i ∈ Z, f i ≤ _
  linarith only [hMax,hSplit,hFull,hTail,hc]

/-- Every nonunanimous date contributes at least one record, and a date
outside the four-plus-one partition contributes all five. -/
theorem fiveEligibleWeight_ge (J : Finset ι) (W : ι → Construction.Path k q)
    (hJ : J.card=5) (hk : 1 < k) :
    let x := ((unanimousDates J W).card:ℝ)/k
    max ((Schedule.c k:ℝ)-x)
      (5*((Schedule.c k:ℝ)-x)-4*(1-(Schedule.w k:ℝ)^(fourOneDates J W).card)) ≤
        fiveEligibleWeight J W := by
  classical
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let f (i : Fin k) := (Schedule.u i:ℝ)/(k:ℝ)
  let C (i : Fin k) := ((eligibleAt J W i).card:ℝ)
  have hf (i : Fin k) : 0 ≤ f i := by
    have h : 0≤Schedule.u i := pow_nonneg (Schedule.w_pos hk).le i.val
    exact div_nonneg (Rat.cast_nonneg.2 h) (Nat.cast_nonneg _)
  have hC (i : Fin k) (hi : i∉E) : 1 ≤ C i := by
    have h := eligibleAt_nonunanimous W hJ i hi
    change 1≤((eligibleAt J W i).card:ℝ)
    exact_mod_cast (show 1 ≤ (eligibleAt J W i).card by omega)
  have hS₁ : (∑ i ∈ univ \ E, f i) ≤ ∑ i : Fin k, f i*C i := by
    rw [show univ \ E = univ.filter (fun i => i∉E) by ext i; simp,sum_filter]
    apply sum_le_sum
    intro i _
    by_cases hi : i∈E
    · rw [if_neg (not_not_intro hi)]
      exact mul_nonneg (hf i) (Nat.cast_nonneg _)
    · rw [if_pos hi]
      exact (mul_one (f i)).symm.le.trans (mul_le_mul_of_nonneg_left (hC i hi) (hf i))
  have hS₅ : 5*(∑ i ∈ univ \ E, f i)-4*(∑ i ∈ Z, f i) ≤ ∑ i : Fin k, f i*C i := by
    have h := sum_le_sum (s := (univ:Finset (Fin k))) (f := fun i =>
      (if i∈univ \ E then 5*f i else 0)-(if i∈Z then 4*f i else 0))
      (g := fun i => f i*C i) (fun i _ => by
        have hnonneg : 0≤f i*C i := mul_nonneg (hf i) (Nat.cast_nonneg _)
        simp only [mem_sdiff,mem_univ,true_and]
        by_cases hi : i ∈ E
        · have hni : i ∉ Z := fun hz => disjoint_left.mp (five_dates_disjoint J W hJ) hi hz
          simpa only [if_neg (not_not_intro hi),if_neg hni,sub_zero] using hnonneg
        · by_cases hz : i ∈ Z
          · rw [if_pos hi,if_pos hz]
            have hh := mul_le_mul_of_nonneg_left (hC i hi) (hf i)
            linarith only [hh]
          · rw [if_pos hi,if_neg hz,sub_zero]
            have h : C i=5 := by rw [show C i=(eligibleAt J W i).card from rfl,
              eligibleAt_all_five W hJ i hi hz,hJ]; norm_num
            rw [h,mul_comm])
    have hZ : (univ.filter fun i => i∈Z)=Z := by ext i; simp
    have hE : (univ.filter fun i => i∈univ \ E)=univ \ E := by ext i; simp
    rw [sum_sub_distrib,← sum_filter,← sum_filter,hZ,hE,← mul_sum,← mul_sum] at h
    exact h
  have hFull : ∑ i : Fin k, f i = (Schedule.c k:ℝ) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Schedule.average_u k)
    push_cast at h
    rw [sum_div] at h
    exact h
  have hE : ∑ i ∈ E, f i ≤ (E.card:ℝ)/k := by
    have h := sum_le_sum (s := E) (f := f) (g := fun _ => 1/(k:ℝ)) (fun i _ => by
      unfold f
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Schedule.u_le_one hk i)
    rw [sum_const,nsmul_eq_mul,mul_one_div] at h
    exact h
  have hComplement := sum_sdiff (f := f) (subset_univ E)
  have hRest : (Schedule.c k:ℝ)-(E.card:ℝ)/k ≤ ∑ i ∈ univ \ E, f i := by
    linarith only [hFull,hE,hComplement]
  have hZ := survival_weight_sum_le hk Z
  change ∑ i∈Z, f i ≤ _ at hZ
  dsimp only
  apply max_le
  · exact hRest.trans hS₁
  · change 5*((Schedule.c k:ℝ)-(E.card:ℝ)/k)-4*(1-(Schedule.w k:ℝ)^Z.card) ≤ ∑ i : Fin k, f i*C i
    linarith only [hRest,hZ,hS₅]

theorem fiveBonusWeight_ge (S : Finset ι) (W : ι → Construction.Path k q)
    (a b : ι) (hk : 1 < k) (hs : S.card=3) (m : ℕ)
    (hm : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card≤m) :
    (Schedule.r k:ℝ)*max 0 (((pairDates W a b).card:ℝ)/k-3*((m:ℝ)/k)) ≤
      fiveBonusWeight S W a b := by
  let B := bonusDates S W a b
  have hk' : 0 < (k:ℝ) := by positivity
  have hcard := bonusDates_card_ge S W hs a b m hm
  change _ ≤ B.card at hcard
  have hR : 0 ≤ (Schedule.r k:ℝ) := Rat.cast_nonneg.2 (pow_nonneg (Schedule.w_pos hk).le k)
  have hA : max 0 (((pairDates W a b).card:ℝ)/k-3*((m:ℝ)/k)) ≤ (B.card:ℝ)/k := by
    apply max_le
    · positivity
    · rw [← mul_div_assoc,← sub_div]
      apply div_le_div_of_nonneg_right _ hk'.le
      have hn : (pairDates W a b).card ≤ B.card+3*m := by omega
      have hnR : ((pairDates W a b).card:ℝ) ≤ (B.card:ℝ)+3*(m:ℝ) := by exact_mod_cast hn
      linarith only [hnR]
  apply (mul_le_mul_of_nonneg_left hA hR).trans
  have hS := sum_le_sum (s := B) (f := fun _ : Fin k => (Schedule.r k:ℝ)/(k:ℝ))
    (g := fun i => (Schedule.u i:ℝ)/(k:ℝ)) (fun i _ => by
      apply div_le_div_of_nonneg_right _ hk'.le
      have hw : (0:ℝ) ≤ (Schedule.w k:ℝ) := by exact_mod_cast (Schedule.w_pos hk).le
      have hw' : (Schedule.w k:ℝ)≤1 := by exact_mod_cast (Schedule.w_lt_one (by omega : 0<k)).le
      simpa only [Schedule.r,Schedule.u,Rat.cast_pow] using
        pow_le_pow_of_le_one hw hw' i.isLt.le)
  rw [sum_const,nsmul_eq_mul] at hS
  change _ ≤ ∑ i ∈ B, _
  convert hS using 1
  ring

end
end SubadditiveProphet.Budgets
