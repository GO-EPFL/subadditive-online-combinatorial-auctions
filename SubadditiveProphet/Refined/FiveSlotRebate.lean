import SubadditiveProphet.Refined.FourDateTransfer
import SubadditiveProphet.Refined.FourFiniteRebate
import SubadditiveProphet.Refined.FiveStageWeights
import SubadditiveProphet.Refined.UnanimousBudget

namespace SubadditiveProphet.Refined.Five

open Finset Filter Topology CommonPartition Budgets
open Construction (pairCoincidenceCount tripleCoincidenceCount)

noncomputable section

variable {k q : ℕ} {ι : Type}

private theorem not_boundary_of_aligned (hK : 16 ∣ k) (i : Fin k) : i ∉ boundaryStages k := by
  classical
  obtain ⟨m,rfl⟩ := hK
  intro hi
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hi
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hb
  have hk : (0:ℝ) < ((16*m:ℕ):ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hScale : ((b.val:ℝ)/16)*((16*m:ℕ):ℝ) = (b.val:ℝ)*m := by push_cast; ring
  have h₁' := (div_lt_iff₀ hk).mp h₁
  have h₂' := (lt_div_iff₀ hk).mp h₂
  rw [hScale] at h₁' h₂'
  have h₁n : i.val < b.val*m := by exact_mod_cast h₁'
  have h₂n : b.val*m < i.val+1 := by exact_mod_cast h₂'
  omega

private theorem prefixCount_le_stage (E : Finset (Fin k)) (i : Fin k) : prefixCount E i ≤ i.val := by
  have h := card_le_card (show E.filter (· < i) ⊆ Iio i from fun _ hx => mem_Iio.mpr (mem_filter.mp hx).2)
  simpa only [prefixCount,Fin.card_Iio] using h

private theorem prefix_triple_bound {J : Finset ι} {W : ι → Construction.Path k q}
    {j a b : ι} (hj : j ∈ J) (ha : a ∈ J) (hb : b ∈ J) (i : Fin k) :
    prefixCount (unanimousDates J W) i ≤ tripleCoincidenceCount (W j) (W a) (W b) (Iio i) := by
  classical
  apply card_le_card
  intro x hx
  obtain ⟨hE,hx⟩ := mem_filter.mp hx
  have he := (mem_filter.mp hE).2
  exact mem_filter.mpr ⟨mem_Iio.mpr hx,he j hj a ha,he j hj b hb⟩

private theorem stage_rivals {J : Finset ι} {W : ι → Construction.Path k q} {i : Fin k} {j : ι}
    (h : j ∈ eligibleAt J W i) : ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ W a i ≠ W j i ∧ W b i ≠ W j i := by
  classical
  have h₂ : 1 < (J \ dateClass J W i j).card := (mem_filter.mp h).2
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h₂
  obtain ⟨hA,hA'⟩ := mem_sdiff.mp ha
  obtain ⟨hB,hB'⟩ := mem_sdiff.mp hb
  exact ⟨a,hA,b,hB,hab,fun h => hA' (mem_filter.mpr ⟨hA,h⟩),fun h => hB' (mem_filter.mpr ⟨hB,h⟩)⟩

private theorem eligible_not_unanimous {J : Finset ι} {W : ι → Construction.Path k q} {i : Fin k} {j : ι}
    (h : j ∈ eligibleAt J W i) : i ∉ unanimousDates J W := by
  obtain ⟨a,ha,b,hb,hab,hn,hn'⟩ := stage_rivals h
  exact fun hi => hn ((mem_filter.mp hi).2 a ha j (mem_filter.mp h).1)

def baseAt (J : Finset ι) (W : ι → Construction.Path k q) (i : Fin k) : ℝ := by
  classical
  exact if i ∈ unanimousDates J W then 0 else (Schedule.overlapBasicRebate i (prefixCount (unanimousDates J W) i):ℝ)

theorem mainRate_nonneg {s : ℝ} (hs : s ≤ 1) : 0 ≤ mainRate s := by
  have h : r*Real.exp s ≤ 1 := by
    unfold r
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hs])
  exact mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (sub_nonneg.mpr h)

theorem bonusRate_nonneg {s m : ℝ} (hm : m ≤ s) : 0 ≤ bonusRate s m :=
  mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (sub_nonneg.mpr (Real.exp_le_exp.mpr hm))

private theorem local_premium_bounds (hK : 16 ∣ k) (i : Fin k) {p s m : ℝ}
    (hs : s ≤ 1) (hpm : p ≤ m) (hms : m ≤ s) :
    mainRate s * weightedCell k i.val + bonusRate s m/(k:ℝ) ≤
      r^3*fourPremiumFactor (decide (Schedule.early i))*Real.exp (-stageStart i)*(1-r*Real.exp p)/(k:ℝ) := by
  let F := fourPremiumFactor (decide (Schedule.early i))
  let v := Real.exp (-stageStart i)
  have hF : 1 ≤ F := by unfold F fourPremiumFactor; split_ifs <;> simp [earlyPremiumFactor_ge_one]
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hV : r ≤ v := by
    unfold v stageStart r
    apply Real.exp_le_exp.mpr
    have h : (i.val:ℝ)/k ≤ 1 := (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)).mpr
      (by exact_mod_cast i.isLt.le)
    linarith only [h]
  have hFV : r ≤ F*v := hV.trans (le_mul_of_one_le_left (Real.exp_pos _).le hF)
  have hW := mul_le_mul_of_nonneg_left (weightedCell_le_slot i (not_boundary_of_aligned hK i)) (mainRate_nonneg hs)
  have hExp := Real.exp_le_exp.mpr hpm
  have hExp' := Real.exp_le_exp.mpr hms
  have hMain : mainRate s*(F*v) + bonusRate s m ≤ r^3*F*v*(1-r*Real.exp p) := by
    have h₁ := mul_le_mul_of_nonneg_left hExp (mul_nonneg (pow_nonneg hr 4) (hr.trans hFV))
    have h₂ := mul_le_mul_of_nonneg_right hFV (mul_nonneg (pow_nonneg hr 4) (sub_nonneg.mpr hExp'))
    unfold mainRate bonusRate
    nlinarith only [h₁,h₂]
  have hd := div_le_div_of_nonneg_right hMain (Nat.cast_nonneg k)
  change mainRate s*weightedCell k i.val ≤ mainRate s*(F*v/(k:ℝ)) at hW
  change _ ≤ (r^3*F*v*(1-r*Real.exp p))/(k:ℝ)
  rw [add_div,mul_div_assoc] at hd
  linarith only [hW,hd]

/-- The finite pair-premium comparison credits any two eligible rivals.
A pair among the outsiders gives the additional improvement on the same piece. -/
theorem uniform_slot_premium_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, 16 ∣ k → ∀ (q : ℕ) (ι : Type) (J S : Finset ι) (W : ι → Construction.Path k q)
      (s m : ℝ), S ⊆ J → m ≤ s → s ≤ 1 →
      (∀ p ∈ J.offDiag, ((pairDates W p.1 p.2).card:ℝ)/k ≤ s) →
      (∀ p ∈ S.offDiag, ((pairDates W p.1 p.2).card:ℝ)/k ≤ m) →
      ∀ j ∈ J, ∀ i : Fin k,
        baseAt J W i/(k:ℝ)+mainRate s*eligibleWeight J W j i+bonusRate s m*improvedWeight S W j i-e k/(k:ℝ) ≤
          (bestBasicRebate J W j i:ℝ)/(k:ℝ) := by
  classical
  obtain ⟨e,he,hSlot⟩ := uniform_four_slot_rebate_lower
  have hr : r < ((3/8:ℚ):ℝ) := by push_cast; linarith only [r_coarse.2]
  refine ⟨e,he,?_⟩
  filter_upwards [hSlot,eventually_ge_atTop 2,SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hr] with k hSlot hk hr
  intro hK q ι J S W s m hS hms hs hSmax hM j hj i
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let d := prefixCount (unanimousDates J W) i
  have hErr : 0 ≤ e k := (div_nonneg (by norm_num : (0:ℝ) ≤ 12) hk₀.le).trans hSlot.1
  have hLocal {a b : ι} (ha : a ∈ J) (hb : b ∈ J) (haj : W a i ≠ W j i) (hbj : W b i ≠ W j i) :
      let p := ((pairDates W a b).card:ℝ)/k
      (Schedule.overlapBasicRebate i d:ℝ)/(k:ℝ)+
        (r^3*fourPremiumFactor (decide (Schedule.early i))*Real.exp (-stageStart i)*(1-r*Real.exp p))/(k:ℝ)-e k/(k:ℝ) ≤
          (bestBasicRebate J W j i:ℝ)/(k:ℝ) := by
    have h := (hSlot.2 q ι J W j a b i d ha hb haj hbj (prefixCount_le_stage _ i) (prefix_triple_bound hj ha hb i)).1
    have h' := div_le_div_of_nonneg_right h hk₀.le
    simpa only [pairDates,pairCoincidenceCount,stageStart,sub_div,add_div] using h'
  by_cases hElig : j ∈ eligibleAt J W i
  · have hUn := eligible_not_unanimous hElig
    by_cases hImp : i ∈ improvedDates S W j
    · obtain ⟨a,ha,b,hb,hab,haj,hbj⟩ := mem_improvedDates.mp hImp
      have hm := hM (a,b) (mem_offDiag.mpr ⟨ha,hb,hab⟩)
      have hp := hLocal (hS ha) (hS hb) haj hbj
      have hP := local_premium_bounds hK i hs hm hms
      simp only [baseAt,eligibleWeight,improvedWeight,if_neg hUn,if_pos hElig,if_pos hImp,mul_one_div]
      dsimp only at hp
      linarith only [hp,hP]
    · obtain ⟨a,ha,b,hb,hab,haj,hbj⟩ := stage_rivals hElig
      have hs' := hSmax (a,b) (mem_offDiag.mpr ⟨ha,hb,hab⟩)
      have hp := hLocal ha hb haj hbj
      have hP := local_premium_bounds hK i hs hs' le_rfl
      simp only [bonusRate,sub_self,mul_zero,zero_div,add_zero] at hP
      simp only [baseAt,eligibleWeight,improvedWeight,if_neg hUn,if_pos hElig,if_neg hImp,mul_zero,add_zero]
      dsimp only at hp
      linarith only [hp,hP]
  · have hImp : i ∉ improvedDates S W j := fun h => hElig (improvedDates_eligible hS hj h)
    simp only [baseAt,eligibleWeight,improvedWeight,if_neg hElig,if_neg hImp,mul_zero,add_zero]
    by_cases hi : i ∈ unanimousDates J W
    · simp only [if_pos hi,zero_div,zero_sub]
      have hP : (0:ℝ) ≤ bestBasicRebate J W j i := by exact_mod_cast bestBasicRebate_ge_zero J W j i
      have H : 0 ≤ (bestBasicRebate J W j i:ℝ)/(k:ℝ) := div_nonneg hP hk₀.le
      exact (neg_nonpos.mpr (div_nonneg hErr hk₀.le)).trans H
    · rw [if_neg hi]
      have h := (Rat.cast_le (K := ℝ)).mpr (best_basic_ge_overlap (by omega) (by exact_mod_cast hr.le) J W j hj i hi)
      push_cast at h
      have h' := div_le_div_of_nonneg_right h hk₀.le
      rw [sub_div] at h'
      have hErr' := div_le_div_of_nonneg_right hSlot.1 hk₀.le
      linarith only [h',hErr']

end

end SubadditiveProphet.Refined.Five
