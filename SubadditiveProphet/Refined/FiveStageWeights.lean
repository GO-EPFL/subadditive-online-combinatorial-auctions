import SubadditiveProphet.Refined.FourDateWeights
import SubadditiveProphet.Refined.FiveGeometry
import SubadditiveProphet.Refined.FiveChecker

namespace SubadditiveProphet.Refined.Five
open Finset CommonPartition Budgets
noncomputable section
variable {k q : ℕ} {ι : Type}

def eligibleWeight (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) : ℝ := by
  classical
  exact if j ∈ eligibleAt J W i then weightedCell k i.val else 0

def improvedWeight (S : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) : ℝ := by
  classical
  exact if i ∈ improvedDates S W j then 1/(k:ℝ) else 0

def mainRate (s : ℝ) : ℝ := r^3*(1-r*Real.exp s)

def bonusRate (s m : ℝ) : ℝ := r^5*(Real.exp s-Real.exp m)

private def eligibleLength (x z : ℝ) : ℝ :=
  Real.exp (-x)-r+4*max 0 (Real.exp (-x-z)-r) +
    (earlyWeight-1)*(max 0 (Real.exp (-x)-earlySurvival)+4*max 0 (Real.exp (-x-z)-earlySurvival))

private def betterLength (x z s m : ℝ) : ℝ :=
  2*max 0 (max (s-3*m+2*x) (s-x-z)) + 3*max 0 (1-2*m+x)

theorem extraPremium_eq (x z s m : ℝ) :
    extraPremium x z s m = mainRate s*eligibleLength x z+bonusRate s m*betterLength x z s m := by
  unfold extraPremium mainRate bonusRate eligibleLength betterLength
  ring

theorem eligible_weight_lower (hk : 0 < k) (J : Finset ι)
    (W : ι → Construction.Path k q) (hJ : J.card = 5) :
    let x := ((unanimousDates J W).card:ℝ)/k
    let z := ((fourOneDates J W).card:ℝ)/k
    eligibleLength x z ≤ ∑ j ∈ J, ∑ i, eligibleWeight J W j i := by
  classical
  dsimp only
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let C := (univ : Finset (Fin k)) \ E
  let D := (univ : Finset (Fin k)) \ (E ∪ Z)
  let x : ℝ := (E.card:ℝ)/k
  let z : ℝ := (Z.card:ℝ)/k
  let w (i : Fin k) := weightedCell k i.val
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hInc (i : Fin k) : (if i∈C then w i else 0)+(if i∈D then 4*w i else 0) ≤
      ∑ j ∈ J, eligibleWeight J W j i := by
    have hW : 0 ≤ w i := weightedCell_nonneg k i.val
    have hSum : (∑ j ∈ J, eligibleWeight J W j i) = ((eligibleAt J W i).card:ℝ)*w i := by
      simp only [eligibleWeight,← sum_filter,sum_const,nsmul_eq_mul]
      have h : J.filter (fun j => j ∈ eligibleAt J W i) = eligibleAt J W i := by
        ext j
        simp only [mem_filter]
        exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
      rw [h]
    rw [hSum]
    by_cases he : i ∈ E
    · simp [C,D,he]
      positivity
    · have hC : i∈C := mem_sdiff.mpr ⟨mem_univ _,he⟩
      by_cases hz : i ∈ Z
      · have hD : i∉D := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hz)
        have hEligible := eligibleAt_nonunanimous W hJ i he
        have hn : (1:ℝ) ≤ (eligibleAt J W i).card := by exact_mod_cast (show 1 ≤ (eligibleAt J W i).card by omega)
        simpa only [if_pos hC,if_neg hD,add_zero,one_mul] using mul_le_mul_of_nonneg_right hn hW
      · have hD : i∈D := by simp [D,he,hz]
        rw [if_pos hC,if_pos hD,eligibleAt_all_five W hJ i he hz,hJ]
        norm_num
        ring_nf
        exact le_rfl
  have hSum := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hInc i)
  have hC₀ : (univ.filter (· ∈ C)) = C := by ext; simp
  have hD₀ : (univ.filter (· ∈ D)) = D := by ext; simp
  rw [sum_add_distrib,← sum_filter,← sum_filter,hC₀,hD₀,← mul_sum,sum_comm] at hSum
  have hCE : C.card+E.card=k := by
    simpa [C] using card_sdiff_add_card_eq_card (subset_univ E)
  have hDZ : D.card+((E ∪ Z).card)=k := by
    simpa [D] using card_sdiff_add_card_eq_card (subset_univ (E∪Z))
  rw [card_union_of_disjoint (five_dates_disjoint J W hJ)] at hDZ
  have hCeq : ((C.card:ℝ)/k) = 1-x := by
    have h : (C.card:ℝ)+E.card=k := by exact_mod_cast hCE
    unfold x
    apply (div_eq_iff hk₀.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hk₀.ne']
    linarith only [h]
  have hDeq : ((D.card:ℝ)/k) = 1-x-z := by
    have h : (D.card:ℝ)+(E.card+Z.card:ℝ)=k := by exact_mod_cast hDZ
    unfold x z
    apply (div_eq_iff hk₀.ne').mpr
    rw [sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ hk₀.ne',div_mul_cancel₀ _ hk₀.ne']
    linarith only [h]
  have hPosD : r ≤ Real.exp (-x-z) := by
    have h : 0 ≤ 1-x-z := by rw [← hDeq]; positivity
    unfold r
    exact Real.exp_le_exp.mpr (by linarith only [h])
  have hC := sum_weighted_subset hk C
  have hD := sum_weighted_subset hk D
  rw [hCeq] at hC
  rw [hDeq] at hD
  have hU : r*Real.exp (1-x) = Real.exp (-x) := by unfold r; rw [← Real.exp_add]; congr 1; ring
  have hUZ : r*Real.exp (1-x-z) = Real.exp (-x-z) := by unfold r; rw [← Real.exp_add]; congr 1; ring
  unfold latePremium at hC hD
  rw [mul_sub, mul_one,hU] at hC
  rw [mul_sub, mul_one,hUZ] at hD
  change eligibleLength x z ≤ _
  unfold eligibleLength
  rw [max_eq_right (sub_nonneg.mpr hPosD),show earlyWeight = earlyPremiumFactor from rfl]
  linarith only [hC,hD,hSum]

private theorem improved_weight_sum (S : Finset ι) (W : ι → Construction.Path k q) (j : ι) :
    (∑ i, improvedWeight S W j i) = ((improvedDates S W j).card:ℝ)/k := by
  classical
  simp only [improvedWeight,← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
  have h : (univ : Finset (Fin k)).filter (· ∈ improvedDates S W j) = improvedDates S W j := by
    ext i
    simp
  rw [h]

theorem improved_weight_lower (hk : 0 < k) (J : Finset ι)
    (W : ι → Construction.Path k q) (hJ : J.card = 5) {a b : ι} (hp : (a,b) ∈ J.offDiag)
    (M : ℕ) (hM : ∀ p ∈ (fiveOutside J a b).offDiag, (pairDates W p.1 p.2).card ≤ M) :
    let x := ((unanimousDates J W).card:ℝ)/k
    let z := ((fourOneDates J W).card:ℝ)/k
    let s := ((pairDates W a b).card:ℝ)/k
    let m := (M:ℝ)/k
    betterLength x z s m ≤ ∑ j ∈ J, ∑ i, improvedWeight (fiveOutside J a b) W j i := by
  classical
  dsimp only
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp
  let S := fiveOutside J a b
  let U := mainImproved S W a b
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let P := pairDates W a b
  let x : ℝ := (E.card:ℝ)/k
  let z : ℝ := (Z.card:ℝ)/k
  let s : ℝ := (P.card:ℝ)/k
  let m : ℝ := (M:ℝ)/k
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  have hSub := fiveOutside_subset J a b
  have h3 := card_fiveOutside ha hb hab hJ
  have hU₁ : P.card ≤ U.card+E.card+Z.card := mainImproved_count_by_partition hJ W (b := b) ha
  have hU₂ : P.card+2*E.card ≤ U.card+3*M := mainImproved_count_by_separation hSub h3 W a b M hM
  have hU₁' : (P.card:ℝ) ≤ U.card+E.card+Z.card := by exact_mod_cast hU₁
  have hU₂' : (P.card:ℝ)+2*(E.card:ℝ) ≤ U.card+3*(M:ℝ) := by exact_mod_cast hU₂
  have hU : max 0 (max (s-3*m+2*x) (s-x-z)) ≤ (U.card:ℝ)/k := by
    refine max_le (by positivity) (max_le ?_ ?_)
    · unfold s m x
      rw [← mul_div_assoc,← sub_div,← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hU₂']) hk₀.le
    · unfold s x z
      rw [← sub_div,← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [hU₁']) hk₀.le
  let f (j : ι) : ℝ := ∑ i, improvedWeight S W j i
  have hFa : max 0 (max (s-3*m+2*x) (s-x-z)) ≤ f a := by
    unfold f
    rw [improved_weight_sum]
    have hSubA : U ⊆ improvedDates S W a := fun i hi => (mainImproved_both hi).1
    exact hU.trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hSubA) hk₀.le)
  have hFb : max 0 (max (s-3*m+2*x) (s-x-z)) ≤ f b := by
    unfold f
    rw [improved_weight_sum]
    have hSubB : U ⊆ improvedDates S W b := fun i hi => (mainImproved_both hi).2
    exact hU.trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hSubB) hk₀.le)
  have hVert (j : ι) (hj : j ∈ S) : max 0 (1-2*m+x) ≤ f j := by
    have hO := outsider_improved_count hSub h3 W j hj M hM
    have hO' : (k:ℝ)+(E.card:ℝ) ≤ ((improvedDates S W j).card:ℝ)+2*(M:ℝ) := by exact_mod_cast hO
    unfold f
    rw [improved_weight_sum]
    refine max_le (by positivity) ?_
    unfold m x
    rw [← div_self hk₀.ne',← mul_div_assoc,← sub_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hO']) hk₀.le
  have hS := sum_le_sum (s := S) hVert
  rw [sum_const,nsmul_eq_mul,h3,Nat.cast_ofNat] at hS
  have hAB : ({a,b}:Finset ι) ⊆ J := insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
  have hSplit : (∑ j ∈ S, f j) + (f a+f b) = ∑ j ∈ J, f j := by
    have h' := sum_sdiff (f := f) hAB
    rw [sum_pair hab] at h'
    exact h'
  change betterLength x z s m ≤ ∑ j ∈ J, f j
  unfold betterLength
  linarith only [hFa,hFb,hS,hSplit]

end
end SubadditiveProphet.Refined.Five
