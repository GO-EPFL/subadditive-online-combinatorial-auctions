import SubadditiveProphet.Budgets.FiveGeometry
import SubadditiveProphet.Budgets.BasicCost
import SubadditiveProphet.Construction.PrefixRebate

/-! The two-rival premiums of a five-record family. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction
noncomputable section

variable {ι : Type} {k q : ℕ}

def fiveBaseAt (J : Finset ι) (W : ι → Construction.Path k q) (i : Fin k) : ℝ := by
  classical
  exact if i ∈ unanimousDates J W then 0 else (Schedule.z i:ℝ)+(Schedule.j i:ℝ)

def fiveEligibleWeight (J : Finset ι) (W : ι → Construction.Path k q) : ℝ :=
  ∑ i : Fin k, ((Schedule.u i:ℝ)/k) * ((eligibleAt J W i).card:ℝ)

def fiveBonusWeight (S : Finset ι) (W : ι → Construction.Path k q) (a b : ι) : ℝ :=
  ∑ i ∈ bonusDates S W a b, ((Schedule.u i:ℝ)/k)

private theorem absent_main_implies_eligible {J : Finset ι} (W : ι → Construction.Path k q)
    (j r₁ r₂ : ι) (i : Fin k) (h₁ : r₁∈J) (h₂ : r₂∈J) (hne : r₁≠r₂)
    (h₁' : W r₁ i ≠ W j i) (h₂' : W r₂ i ≠ W j i) (hj : j∈J) :
    j∈eligibleAt J W i := by
  classical
  have hs : ({r₁,r₂}:Finset ι) ⊆ J \ dateClass J W i j := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_sdiff.mpr ⟨h₁,fun h => h₁' (mem_filter.mp h).2⟩
    · exact mem_sdiff.mpr ⟨h₂,fun h => h₂' (mem_filter.mp h).2⟩
  have hc := card_le_card hs
  have hcd : ({r₁,r₂}:Finset ι).card=2 := by simp [hne]
  rw [hcd] at hc
  exact mem_filter.mpr ⟨hj,hc⟩

private theorem eligibleAt_not_unanimous {J : Finset ι} {W : ι → Construction.Path k q}
    {j : ι} {i : Fin k} (hj : j∈eligibleAt J W i) : i ∉ unanimousDates J W := by
  classical
  intro hi
  have h := (mem_filter.mp hj).2
  simp [dateClass_unanimous J W i hi j (mem_filter.mp hj).1] at h

private theorem eligibleAt_two_outside {J : Finset ι} {W : ι → Construction.Path k q}
    {j : ι} {i : Fin k} (hE : j∈eligibleAt J W i) :
    ∃ a∈J, ∃ b∈J, a≠b ∧ W a i≠W j i ∧ W b i≠W j i := by
  classical
  have hc := (mem_filter.mp hE).2
  obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1<(J \ dateClass J W i j).card by omega)
  have h₁ := (mem_sdiff.mp ha).1
  have h₂ := (mem_sdiff.mp hb).1
  refine ⟨a,h₁,b,h₂,hne,?_,?_⟩
  · exact fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨h₁,h⟩)
  · exact fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨h₂,h⟩)

private theorem two_rival_ge_weight (J : Finset ι) (R : ι → RegularRecord k q)
    (i : Fin k) (j a b : ι) (hk : 1<k) (hr : Schedule.r k≤2/5) (hT : 3/4≤Schedule.expT k)
    (ha : a∈J) (hb : b∈J) (hne : a≠b)
    (ha' : (R a).val.witness i ≠ (R j).val.witness i)
    (hb' : (R b).val.witness i ≠ (R j).val.witness i) {error cap : ℝ}
    (hcap : ((pairDates (fun j => (R j).val.witness) a b).card:ℝ)/k ≤ cap)
    (hFactor : ∀ o ≤ k, r^3*(Schedule.u i:ℝ)*(1-Real.exp ((o:ℝ)/k-1))-error ≤
      (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*(1-(Schedule.w k:ℝ)^(k-o))) :
    (Schedule.z i:ℝ)+(Schedule.j i:ℝ)+r^3*(Schedule.u i:ℝ)*(1-r*Real.exp cap)-
      (36/(k:ℝ)+error) ≤ (bestBasicRebate J R j i:ℝ) := by
  classical
  let W := fun j => (R j).val.witness
  let p := RivalPiece.two (W a) (W b)
  have hab : (a,b)∈basicPairs J R j i :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ha,ha'⟩,mem_filter.mpr ⟨hb,hb'⟩⟩,hne⟩
  have hh : basicRebate (R j).val i p ≤ bestBasicRebate J R j i := by
    unfold bestBasicRebate basicOptions
    apply le_max'
    apply mem_insert_of_mem
    apply mem_union_right
    exact mem_image.mpr ⟨(a,b),hab,rfl⟩
  have hSmall := (Rat.cast_le (K := ℝ)).mpr <|
    (twoRival_stage_rebate_lower hk hr hT (R j).val (W a) (W b) i ha' hb' _ (basicPiece_realizes _ _ _)).trans hh
  push_cast at hSmall
  let o := pairCoincidenceCount (W a) (W b) univ
  have hok : o ≤ k := by
    unfold o pairCoincidenceCount
    exact (card_filter_le ..).trans (by simp)
  have hF := hFactor o hok
  have he : Real.exp ((o:ℝ)/k-1) ≤ r*Real.exp cap := by
    have h := Real.exp_le_exp.2 (sub_le_sub_right hcap 1)
    change Real.exp ((o:ℝ)/k-1) ≤ Real.exp (cap-1) at h
    have he' : Real.exp (cap-1) = r*Real.exp cap := by
      unfold r
      rw [sub_eq_add_neg,Real.exp_add,mul_comm]
    exact h.trans_eq he'
  have hcoef : 0 ≤ r^3*(Schedule.u i:ℝ) := by
    have hu : 0 ≤ Schedule.u i := pow_nonneg (Schedule.w_pos hk).le _
    exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (by exact_mod_cast hu)
  have hp := mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hcoef
  linarith only [hSmall,hF,hp]

private theorem one_choice_ge_base (J : Finset ι) (R : ι → RegularRecord k q)
    (i : Fin k) (j : ι) (hk : 1<k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (hi : i∉unanimousDates J (fun j => (R j).val.witness)) :
    (Schedule.z i:ℝ)+(Schedule.j i:ℝ)-12/(k:ℝ) ≤ (bestBasicRebate J R j i:ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (best_rebate_ge_base hk hr hT J R j i hi)
  push_cast at h
  exact h

private theorem five_slot_rebate_bound [DecidableEq ι] (J S : Finset ι) (R : ι → RegularRecord k q)
    (a b : ι) (hS : S⊆J) (hS₃ : S.card=3) (hk : 1<k)
    (hr : Schedule.r k≤2/5) (hT : 3/4≤Schedule.expT k)
    (i : Fin k) (j : ι) (hj : j∈J) {σ m error : ℝ} (he : 0≤error)
    (hσ : ∀ p∈J.offDiag, ((pairDates (fun j => (R j).val.witness) p.1 p.2).card:ℝ)/k ≤ σ)
    (hm : ∀ p∈S.offDiag, ((pairDates (fun j => (R j).val.witness) p.1 p.2).card:ℝ)/k ≤ m)
    (hFactor : ∀ o ≤ k, r^3*(Schedule.u i:ℝ)*(1-Real.exp ((o:ℝ)/k-1))-error ≤
      (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*(1-(Schedule.w k:ℝ)^(k-o))) :
    let W := fun j => (R j).val.witness
    let u := (Schedule.u i:ℝ)
    fiveBaseAt J W i +
      (if j∈eligibleAt J W i then r^3*u*(1-r*Real.exp σ) else 0) +
      (if i∈bonusDates S W a b ∧ (j=a ∨ j=b) then r^4*u*(Real.exp σ-Real.exp m) else 0)-
      (36/(k:ℝ)+error) ≤ (bestBasicRebate J R j i:ℝ) := by
  classical
  let W := fun j => (R j).val.witness
  let u := (Schedule.u i:ℝ)
  dsimp only
  by_cases hbon : i∈bonusDates S W a b ∧ (j=a ∨ j=b)
  · obtain ⟨r₁,hr₁,r₂,hr₂,hne,hne₁,hne₂⟩ := bonusDates_two_eligible hS₃ hbon.1 j
    have hC := hm (r₁,r₂) (mem_offDiag.mpr ⟨hr₁,hr₂,hne⟩)
    have hE := absent_main_implies_eligible W j r₁ r₂ i (hS hr₁) (hS hr₂) hne hne₁ hne₂ hj
    have h := two_rival_ge_weight J R i j r₁ r₂ hk hr hT (hS hr₁) (hS hr₂) hne hne₁ hne₂ hC hFactor
    simp only [fiveBaseAt,if_neg (eligibleAt_not_unanimous hE),if_pos hE,if_pos hbon,W]
    exact le_trans (le_of_eq (by ring)) h
  · rw [if_neg hbon,add_zero]
    by_cases hE : j∈eligibleAt J W i
    · obtain ⟨r₁,h₁,r₂,h₂,hne,hne₁,hne₂⟩ := eligibleAt_two_outside hE
      have h := two_rival_ge_weight J R i j r₁ r₂ hk hr hT h₁ h₂ hne hne₁ hne₂
        (hσ (r₁,r₂) (mem_offDiag.mpr ⟨h₁,h₂,hne⟩)) hFactor
      simpa only [fiveBaseAt,if_neg (eligibleAt_not_unanimous hE),if_pos hE,W] using h
    · rw [if_neg hE,add_zero]
      by_cases huni : i∈unanimousDates J W
      · have h : 0≤(bestBasicRebate J R j i:ℝ) := by exact_mod_cast best_rebate_nonneg J R j i
        rw [fiveBaseAt,if_pos huni]
        linarith only [h,he,show 0≤(36:ℝ)/k by positivity]
      · have h := one_choice_ge_base J R i j hk hr hT huni
        rw [fiveBaseAt,if_neg huni]
        have h12 : (12:ℝ)/k ≤ (36:ℝ)/k := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
        linarith only [h,h12,he]

private theorem sum_member_weight [DecidableEq ι] {J S : Finset ι} (hS : S⊆J) (v : ℝ) :
    (∑ j ∈ J, if j ∈ S then v else 0) = (S.card:ℝ)*v := by
  classical
  rw [← sum_filter]
  have h : (J.filter fun j => j∈S)=S := by
    ext j
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => hS h
  rw [h,sum_const,nsmul_eq_mul]

/-- Sum the local premiums on eligible records and add the two improved
payments on dates where the main pair coincides and the outsiders split. -/
theorem five_rebates_ge_weighted_premiums [DecidableEq ι] (J S : Finset ι) (R : ι → RegularRecord k q)
    (a b : ι) (ha : a∈J) (hb : b∈J) (hne : a≠b) (hJ : J.card=5) (hS : S⊆J) (hS₃ : S.card=3)
    (hk : 1<k) (hr : Schedule.r k≤2/5) (hT : 3/4≤Schedule.expT k)
    {σ m error : ℝ} (he : 0≤error)
    (hσ : ∀ p∈J.offDiag, ((pairDates (fun j => (R j).val.witness) p.1 p.2).card:ℝ)/k ≤ σ)
    (hm : ∀ p∈S.offDiag, ((pairDates (fun j => (R j).val.witness) p.1 p.2).card:ℝ)/k ≤ m)
    (hFactor : ∀ (i : Fin k) (o : ℕ), o ≤ k → r^3*(Schedule.u i:ℝ)*(1-Real.exp ((o:ℝ)/k-1))-error ≤
      (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*(1-(Schedule.w k:ℝ)^(k-o))) :
    let W := fun j => (R j).val.witness
    5*(∑ i : Fin k, (fiveBaseAt J W i/k))+
      r^3*(1-r*Real.exp σ)*fiveEligibleWeight J W+
      2*r^4*(Real.exp σ-Real.exp m)*fiveBonusWeight S W a b-
      5*(36/(k:ℝ)+error) ≤ ∑ j ∈ J, (averageBasicRebate J R j:ℝ) := by
  classical
  let W := fun j => (R j).val.witness
  let B := bonusDates S W a b
  let u (i : Fin k) := (Schedule.u i:ℝ)
  let T₀ := r^3*(1-r*Real.exp σ)
  let T₁ := r^4*(Real.exp σ-Real.exp m)
  let e := 36/(k:ℝ)+error
  have hk' : 0 < (k:ℝ) := by positivity
  let pair : Finset ι := {a,b}
  have hp : pair ⊆ J := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  have hpc : pair.card=2 := by simp [pair,hne]
  have hrow (i : Fin k) :
      5*fiveBaseAt J W i + (eligibleAt J W i).card*T₀*u i+
        2*(if i∈B then T₁*u i else 0)-5*e ≤ ∑ j ∈ J, (bestBasicRebate J R j i:ℝ) := by
    have h := sum_le_sum (s := J) fun j hj =>
      five_slot_rebate_bound J S R a b hS hS₃ hk hr hT i j hj he hσ hm (hFactor i)
    change (∑ j∈J, (fiveBaseAt J W i+
      (if j∈eligibleAt J W i then r^3*u i*(1-r*Real.exp σ) else 0)+
      (if i∈B ∧ (j=a ∨ j=b) then r^4*u i*(Real.exp σ-Real.exp m) else 0)-e)) ≤ _ at h
    have heq (j : ι) :
        (if i∈B ∧ (j=a ∨ j=b) then r^4*u i*(Real.exp σ-Real.exp m) else 0) =
          if j∈pair then (if i∈B then T₁*u i else 0) else 0 := by
      by_cases hi : i∈B
      · simp [hi,pair,T₁,mul_right_comm]
      · simp [hi]
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib] at h
    simp_rw [heq] at h
    have hSub : eligibleAt J W i ⊆ J := filter_subset _ _
    rw [sum_member_weight hSub,sum_member_weight hp,hpc,
      sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,hJ] at h
    push_cast at h
    nlinarith only [h,show
      ((eligibleAt J W i).card:ℝ)*(r^3*u i*(1-r*Real.exp σ)) =
        ((eligibleAt J W i).card:ℝ)*T₀*u i by unfold T₀; ring]
  have HS₀ := sum_le_sum (s := (univ:Finset (Fin k))) fun i _ => hrow i
  have HS := div_le_div_of_nonneg_right HS₀ hk'.le
  rw [sum_comm (s := (univ:Finset (Fin k))) (t := J)] at HS
  dsimp only
  have hCoef : 2*r^4*(Real.exp σ-Real.exp m)=2*T₁ := by unfold T₁; ring
  rw [hCoef]
  change 5*(∑ i : Fin k, (fiveBaseAt J W i/k))+
    T₀*(∑ i, (u i/k)*((eligibleAt J W i).card:ℝ))+
    2*T₁*(∑ i∈B, u i/k)-5*e ≤ _
  simp only [averageBasicRebate]
  push_cast
  rw [← sum_div (s := J)]
  apply le_trans _ HS
  apply le_of_eq
  have hhead : (∑ i : Fin k,
      (5*fiveBaseAt J W i + (eligibleAt J W i).card*T₀*u i+
        2*(if i∈B then T₁*u i else 0)-5*e)) =
    5*(∑ i, fiveBaseAt J W i)+T₀*(∑ i, u i*((eligibleAt J W i).card:ℝ))+
      (2*T₁)*(∑ i∈B, u i)-(k:ℝ)*(5*e) := by
    have h₀ : (∑ i : Fin k, 5*fiveBaseAt J W i) = 5*(∑ i, fiveBaseAt J W i) := by
      rw [mul_sum]
    have h₁ : (∑ i : Fin k, ((eligibleAt J W i).card:ℝ)*T₀*u i) =
        T₀*(∑ i, u i*((eligibleAt J W i).card:ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have h₂ : (∑ i : Fin k, (2*(if i∈B then T₁*u i else 0))) =
        (2*T₁)*(∑ i∈B, u i) := by
      rw [← mul_sum,← sum_filter]
      have hf : (univ.filter fun i => i∈B)=B := by ext i; simp
      rw [hf,← mul_sum]
      ring
    simp only [sum_sub_distrib,sum_add_distrib,h₀,h₁,h₂,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [hhead]
  simp only [← sum_div, show ∀ i, u i/k*((eligibleAt J W i).card:ℝ) =
    (u i*((eligibleAt J W i).card:ℝ))/k by intro i; ring]
  field_simp

end
end SubadditiveProphet.Budgets
