import SubadditiveProphet.Refined.ThreeDateAreas
import SubadditiveProphet.Budgets.ThreeSelectorGrid

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Finset Filter Topology
open scoped BigOperators

set_option maxRecDepth 10000

noncomputable section

theorem normalized_chosenDates_card_le {k : ℕ} (hk : 0 < k) (D : Finset (Fin k)) :
    ((chosenDates D).card : ℝ)/(k:ℝ)^3 ≤ (boxedVolume:ℝ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hCard : ((chosenDates D).card : ℝ) ≤ ((k/bins : ℕ):ℝ)^3*(totalCount:ℝ) := by
    exact_mod_cast chosenDates_card_le D
  have h := div_le_div_of_nonneg_right hCard (show 0 ≤ (k:ℝ)^3 by positivity)
  have he : ((k/bins : ℕ):ℝ)^3*(totalCount:ℝ)/(k:ℝ)^3 = (gridRatio k)^3*(boxedVolume:ℝ) := by
    unfold gridRatio boxedVolume
    push_cast
    have hb : (bins:ℝ) ≠ 0 := by norm_num [bins]
    field_simp [hk'.ne',hb]
  rw [he] at h
  have hvol : 0 ≤ (boxedVolume:ℝ) := by unfold boxedVolume; push_cast; positivity
  exact h.trans (mul_le_of_le_one_left hvol
    (pow_le_one₀ (gridRatio_bounds hk).2.1 (gridRatio_bounds hk).2.2))

private theorem exponential_excess_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/10) :
    Real.exp z-1 ≤ Real.exp (1/10)*z := by
  have he := Real.add_one_le_exp (-z)
  have hE := mul_le_mul_of_nonneg_left he (Real.exp_pos z).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hE
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz') hz
  nlinarith only [hE,h]

/-- The weighted finite selector retains the certified net gain, with a
vanishing error and the two linear overlap deductions. -/
theorem finite_net_gain {k : ℕ} (hk : 0 < k) (D : Finset (Fin k))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 2*x+y ≤ 1/10)
    (hD : (D.card:ℝ)/k ≤ x+y) :
    (725/1000000:ℝ)-(266/10000:ℝ)*x-(182/10000:ℝ)*y-SubadditiveProphet.r^3*selectorError k <
      SubadditiveProphet.r^3 *
        (((∑ p ∈ finiteSelector D, weight p : ℕ):ℝ)/((scale:ℝ)*(k:ℝ)^3) -
          ((chosenDates D).card:ℝ)/(k:ℝ)^3*(Real.exp (2*x+y)-1)) := by
  let r := SubadditiveProphet.r
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  have hweight := normalized_finite_selector_weight hk D
  have harea := normalized_chosenDates_card_le hk D
  have hcap : 0 ≤ (maximumSectionGain:ℝ) := by unfold maximumSectionGain; push_cast; positivity
  have hv₀ : 0 ≤ ((chosenDates D).card:ℝ)/(k:ℝ)^3 := by positivity
  have he := exponential_excess_le (show 0 ≤ 2*x+y by positivity) hxy
  have hreturn := mul_le_mul harea he
    (show 0 ≤ Real.exp (2*x+y)-1 from sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    (hv₀.trans harea)
  have hD' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 3)) hcap
  rw [← mul_div_assoc] at hD'
  have hh := net_gain_lower hx hy
  dsimp only [r] at hr
  have hsafe : (boxedGain:ℝ)-3*(x+y)*(maximumSectionGain:ℝ)-
      (boxedVolume:ℝ)*Real.exp (1/10)*(2*x+y)-selectorError k ≤
      ((∑ p ∈ finiteSelector D, weight p : ℕ):ℝ)/((scale:ℝ)*(k:ℝ)^3) -
        ((chosenDates D).card:ℝ)/(k:ℝ)^3*(Real.exp (2*x+y)-1) := by
    rw [sub_right_comm _ (_ * (2*x+y)) (selectorError k)]
    apply sub_le_sub
    · exact (sub_le_sub_right (sub_le_sub_left hD' _) _).trans hweight
    · simpa only [mul_assoc] using hreturn
  have hscaled := mul_le_mul_of_nonneg_left hsafe hr
  rw [mul_sub] at hscaled
  exact (sub_lt_sub_right hh _).trans_le hscaled


/-- A lower breakpoint bound at every actual decoded stage transfers the
certificate's weights to the three physical slice rebates. -/
theorem chosenDates_weight_lower {k : ℕ} (D : Finset (Fin k)) (f : Fin k → ℝ)
    (hF : ∀ a : GridDate k, (endpointBound a.1.val:ℝ) ≤ f (decodeDate a)) :
    ((∑ p ∈ finiteSelector D, weight p : ℕ):ℝ)/(scale:ℝ) + ((chosenDates D).card:ℝ) ≤
      ∑ t ∈ chosenDates D, ∑ j : Fin 3, f (t j) := by
  classical
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have hCard : (∑ _p ∈ finiteSelector D, (1:ℝ)) = ((finiteSelector D).card:ℝ) := by simp
  rw [chosenDates,card_map,sum_map,Nat.cast_sum,sum_div,← hCard,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h : 0 < weight p := (mem_filter.mp hp).2.1
  have hW : weight p = (∑ j : Fin 3, units (p j).1)-scale := by
    simp [weight,gridWeight,binWeight,excess,Fin.sum_univ_three]
  have hS : scale ≤ ∑ j : Fin 3, units (p j).1 := by omega
  have he : (weight p:ℝ)/scale+1 = ∑ j : Fin 3, (endpointBound (p j).1.val:ℝ) := by
    rw [hW,Nat.cast_sub hS,Nat.cast_sum]
    simp only [endpointBound,Rat.cast_div,Rat.cast_natCast,←sum_div]
    field_simp [hs.ne']
    ring
  rw [he]
  exact sum_le_sum (fun j _ => hF (p j))

/-- The actual triple rebate coefficients, minus their shared all-hit fee,
inherit the certified net gain on the finite market. -/
theorem finite_stage_net_gain {k : ℕ} (hk : 0 < k) (D : Finset (Fin k)) (f : Fin k → ℝ)
    (hF : ∀ a : GridDate k, (endpointBound a.1.val:ℝ) ≤ f (decodeDate a))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 2*x+y ≤ 1/10) (hD : (D.card:ℝ)/k ≤ x+y) :
    (725/1000000:ℝ)-(266/10000:ℝ)*x-(182/10000:ℝ)*y-r^3*selectorError k <
      r^3*((∑ t ∈ chosenDates D, ∑ j : Fin 3, f (t j))/(k:ℝ)^3-
        ((chosenDates D).card:ℝ)/(k:ℝ)^3*Real.exp (2*x+y)) := by
  have h := finite_net_gain hk D hx hy hxy hD
  have hw := chosenDates_weight_lower D f hF
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hd := div_le_div_of_nonneg_right hw (pow_nonneg hkR.le 3)
  rw [add_div,div_div] at hd
  refine h.trans_le ?_
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos (-1)).le 3
  have hi := mul_le_mul_of_nonneg_left hd hr
  nlinarith only [hi]


/-- The selected section of any date is bounded by the appropriate
early or late section of the certified grid, including unmatched dates. -/
theorem selected_section_density_le {k : ℕ} (hk : 0 < k) (D : Finset (Fin k))
    (j l s : Fin 3) (i : Fin k) :
    ((SubadditiveProphet.Budgets.ThreeSelector.selectorSection (chosenDates D) j l s i).card:ℝ)/(k:ℝ)^2 ≤
      if Refined.Schedule.early i then (earlySectionArea:ℝ) else (lateSectionArea:ℝ) := by
  classical
  let Q := (chosenDates D).filter (fun p => p j=i)
  let F := SubadditiveProphet.Budgets.ThreeSelector.selectorSection (chosenDates D) j l s i
  have hArea : Q.card ≤ (k/bins)^2*(if Refined.Schedule.early i then rowCount[0]?.getD 0
      else rowCount[30]?.getD 0) := by
    by_cases hQ : Q.Nonempty
    · obtain ⟨t,ht⟩ := hQ
      obtain ⟨hChoose,hi⟩ := mem_filter.mp ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hChoose
      change decodeDate (p j)=i at hi
      subst i
      have hSect := chosenDates_section_card_le D (p j) j
      refine hSect.trans (Nat.mul_le_mul_left _ ?_)
      split_ifs with he
      · simpa only [section_area_exact] using (section_area_le (p j).1)
      · have hn : ¬(p j).1.val < 30 := fun h => he ((early_iff (p j)).2 h)
        simpa only [section_area_exact] using (section_area_le_late (p j).1 (by omega))
    · rw [not_nonempty_iff_eq_empty.mp hQ,card_empty]
      exact Nat.zero_le _
  have hFQ : F.card ≤ Q.card := card_image_le
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  let a : ℝ := if Refined.Schedule.early i then (rowCount[0]?.getD 0 : ℕ)
    else (rowCount[30]?.getD 0 : ℕ)
  have ha : 0 ≤ a := by unfold a; split_ifs <;> positivity
  have hAQ : (F.card:ℝ) ≤ (k/bins : ℕ)^2*a := by
    unfold a
    split_ifs with he
    · exact_mod_cast (hFQ.trans (by simpa only [if_pos he] using hArea))
    · exact_mod_cast (hFQ.trans (by simpa only [if_neg he] using hArea))
  have hDiv := div_le_div_of_nonneg_right hAQ (sq_nonneg (k:ℝ))
  have hScaled :
      ((k/bins : ℕ):ℝ)^2*a/(k:ℝ)^2 = (gridRatio k)^2*(a/(bins:ℝ)^2) := by
    unfold gridRatio
    have hb : (bins:ℝ) ≠ 0 := by norm_num [bins]
    field_simp [hkR.ne',hb]
  rw [hScaled] at hDiv
  have hCut := mul_le_of_le_one_left (div_nonneg ha (sq_nonneg (bins:ℝ)))
    (pow_le_one₀ (n := 2) (gridRatio_bounds hk).2.1 (gridRatio_bounds hk).2.2)
  refine hDiv.trans (hCut.trans_eq ?_)
  unfold a earlySectionArea lateSectionArea
  split_ifs <;> push_cast <;> rfl

end

end SubadditiveProphet.Refined.ThreeDateCertificate
