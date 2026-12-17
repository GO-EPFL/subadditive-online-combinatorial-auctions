import SubadditiveProphet.Refined.ComplementaryRegime
import SubadditiveProphet.Refined.TwoComplementaryModel

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition
open SubadditiveProphet.Schedule (w a u lam)
noncomputable section
variable {k q : ℕ}

theorem cleanEarlyDates_card_lower (W : Fin 2 → Construction.Path k q) :
    Schedule.earlyCount k ≤ (cleanEarlyDates W).card + (synchronousDates W).card := by
  classical
  let E := univ.filter (Schedule.early : Fin k → Prop)
  let H := synchronousDates W
  have hEq : E \ H = cleanEarlyDates W := by
    ext i
    simp [E,H,synchronousDates,mem_cleanEarlyDates]
  have h := card_le_card_sdiff_add_card (s := E) (t := H)
  rw [hEq] at h
  exact (card_earlyDates k).symm.trans_le h

theorem allowedDates_card_upper (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    (allowedRivalDates W j i).card ≤ Schedule.earlyCount k := by
  rw [← card_earlyDates]
  exact card_le_card (fun d hd => mem_filter.mpr ⟨mem_univ _,(allowedRivalDates_early hd).2⟩)

theorem early_allowed_ratio_lower (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k)
    (hX : 16*(synchronousDates W).card ≤ k) (hi : Schedule.early i) :
    (249/1000:ℚ) ≤ ((allowedRivalDates W j i).card:ℚ)/((k:ℚ)-1) := by
  have h₀ := cleanEarlyDates_card_lower W
  have h₁ := cleanEarlyDates_card_le_legal W j i
  have h₂ : 16*Schedule.earlyCount k = 5*k := by
    obtain ⟨m,hm⟩ := hAlign
    unfold Schedule.earlyCount
    omega
  have hAllowed : (allowedRivalDates W j i).card = (legalEarlyDates W j i).card := by simp [allowedRivalDates,hi]
  have h₃ : k ≤ 4*(allowedRivalDates W j i).card+4 := by omega
  have h₄ : (k:ℚ) ≤ 4*((allowedRivalDates W j i).card:ℚ)+4 := by exact_mod_cast h₃
  have hb : (10^15:ℚ) ≤ k := by exact_mod_cast C.large
  have hk : (1:ℚ) < k := by exact_mod_cast C.hk
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  linarith only [h₄,hb]

theorem small_stage_mass_lower (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (i : Fin k) (j : Fin 2)
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (hD : i ∉ synchronousDates (twoPaths R)) :
    let e := Construction.sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i)
    (135/1000:ℚ) ≤ e ∧ (134/1000:ℚ) ≤ lam i*e ∧
      (Schedule.early i → (168/1000:ℚ) ≤ lam i*e) := by
  let W := twoPaths R
  let e := Construction.sliceMass i (W j i) ((baselinePieces R S j).piece i)
  let n := k+i.val-(synchronousDates W ∩ Iio i).card
  let z := ((allowedRivalDates W j i).card:ℚ)/((k:ℚ)-1)
  let f := (w k)^n
  let rk := SubadditiveProphet.Schedule.r k
  have hM := (abs_le.mp (actual_stageMass_near_ideal R j i S C.hk hD)).1
  change -(6/(k:ℚ)) ≤ e-f*(1+z) at hM
  have hw := SubadditiveProphet.Schedule.w_pos C.hk
  have hw' := SubadditiveProphet.Schedule.w_lt_one (show 0 < k by have := C.hk; omega)
  have hkQ : (1:ℚ) < k := by exact_mod_cast C.hk
  have hZ : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkQ.le)
  have ha : a i ≤ f := by
    unfold a u SubadditiveProphet.Schedule.r f
    rw [← pow_add]
    exact pow_le_pow_of_le_one hw.le hw'.le (Nat.sub_le ..)
  have hRk : 0 ≤ rk := pow_nonneg hw.le _
  have hU : rk ≤ u i := pow_le_pow_of_le_one hw.le hw'.le i.isLt.le
  have hA : rk^2 ≤ a i := by unfold a; rw [pow_two]; exact mul_le_mul_of_nonneg_left hU hRk
  have hR := SubadditiveProphet.Schedule.lam_mem i
  have hLam : lam i*a i*w k = rk^2 := by
    have he := SubadditiveProphet.Schedule.lam_mul_u_mul_w i
    unfold rk a
    linear_combination (SubadditiveProphet.Schedule.r k)*he
  have hLam' : rk^2 ≤ lam i*f := by
    calc
      _ = lam i*a i*w k := hLam.symm
      _ ≤ lam i*a i := mul_le_of_le_one_right (mul_nonneg hR.1 (mul_nonneg hRk (pow_nonneg hw.le _))) hw'.le
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hR.1
  have hErr : 6/(k:ℚ) ≤ 1/1000000 := by
    apply (div_le_iff₀ (show (0:ℚ) < k by positivity)).mpr
    have hk := (show (10^15:ℚ) ≤ k by exact_mod_cast C.large)
    linarith only [hk]
  have hMe : f*(1+z)-6/(k:ℚ) ≤ e := by linarith only [hM]
  have hf₀ : 0 ≤ f := pow_nonneg hw.le _
  have hErr' := mul_le_of_le_one_left (show 0 ≤ 6/(k:ℚ) by positivity) hR.2
  have hF := mul_le_mul_of_nonneg_left hMe hR.1
  have hSq : (13527/100000:ℚ) ≤ rk^2 := C.r_square
  change _ ≤ e ∧ _ ≤ lam i*e ∧ _
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hSq,hA,ha,hMe,hErr,mul_nonneg hf₀ hZ]
  · nlinarith only [hSq,hLam',hF,hErr,hErr',mul_nonneg (mul_nonneg hR.1 hf₀) hZ]
  · intro hi
    have hFrac := early_allowed_ratio_lower C hAlign W j i hX hi
    change (249/1000:ℚ) ≤ z at hFrac
    have hCredit := mul_le_mul hLam' (add_le_add_right hFrac 1)
      (show (0:ℚ) ≤ 1+249/1000 by norm_num) (mul_nonneg hR.1 hf₀)
    nlinarith only [hSq,hCredit,hF,hErr,hErr']

theorem small_stage_mass_upper (C : ComplementaryRegime k) (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (i : Fin k) (j : Fin 2)
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (hD : i ∉ synchronousDates (twoPaths R)) :
    Construction.sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i) ≤
      (1065/1000:ℚ)*Schedule.breakpoint i := by
  let W := twoPaths R
  let h := (synchronousDates W ∩ Iio i).card
  let f := (w k)^(k+i.val-h)
  let z := ((allowedRivalDates W j i).card:ℚ)/((k:ℚ)-1)
  let v : ℚ := if Schedule.early i then 21/16 else 1
  let r' : ℚ := 1/((k:ℚ)-1)
  have hLarge : (10^15:ℚ) ≤ k := by exact_mod_cast C.large
  have hkQ : (1:ℚ) < k := by exact_mod_cast C.hk
  have hHi : h ≤ i.val := (card_le_card inter_subset_right).trans_eq (by simp)
  have hHi' : h ≤ k/16 := by
    have hSub : h ≤ (synchronousDates W).card := card_le_card inter_subset_left
    have hX' : 16*(synchronousDates W).card ≤ k := hX
    omega
  have hw := SubadditiveProphet.Schedule.w_pos C.hk
  have hw' := SubadditiveProphet.Schedule.w_lt_one (show 0 < k by have := C.hk; omega)
  have hf : 0 ≤ f := pow_nonneg hw.le _
  have hBase : a i = f*(w k)^h := by
    unfold a u SubadditiveProphet.Schedule.r f
    rw [← pow_add,← pow_add,Nat.sub_add_cancel (by omega : h ≤ k+i.val)]
  have hF : f*(9394/10000) ≤ a i := by
    rw [hBase]
    exact mul_le_mul_of_nonneg_left (C.small_overlap.trans (pow_le_pow_of_le_one hw.le hw'.le hHi')) hf
  have hv : 0 ≤ v := by unfold v; split_ifs <;> norm_num
  have hr' : 0 ≤ r' := one_div_nonneg.mpr (sub_nonneg.mpr hkQ.le)
  have hTiny : r' ≤ 1/1000000 := (div_le_iff₀ (sub_pos.mpr hkQ)).mpr (by linarith only [hLarge])
  have hFactor : 1+z ≤ v*(1+r') := by
    by_cases he : Schedule.early i
    · have hc := allowedDates_card_upper W j i
      have hn : (16:ℚ)*((Schedule.earlyCount k:ℕ):ℚ) ≤ 5*(k:ℚ) := by
        exact_mod_cast (show 16*Schedule.earlyCount k ≤ 5*k by unfold Schedule.earlyCount; omega)
      have hh : ((allowedRivalDates W j i).card:ℚ) ≤ Schedule.earlyCount k := by exact_mod_cast hc
      have hs := div_le_div_of_nonneg_right (show ((allowedRivalDates W j i).card:ℚ) ≤ (5/16)*(k:ℚ) by
        linarith only [hn,hh]) (sub_nonneg.mpr hkQ.le)
      have heq : (5/16)*(k:ℚ)/((k:ℚ)-1) = (5/16)*(1+r') := by
        unfold r'
        field_simp [ne_of_gt (sub_pos.mpr hkQ)]
        ring
      rw [heq] at hs
      change z ≤ _ at hs
      simp only [v,if_pos he]
      linarith only [hs,hr']
    · simp only [z,v,allowedRivalDates,if_neg he,card_empty,Nat.cast_zero,zero_div,add_zero,one_mul]
      exact le_add_of_nonneg_right hr'
  have hb : Schedule.breakpoint i = a i*v := rfl
  have hIdeal : idealStageMass W j i ≤ (10646/10000:ℚ)*Schedule.breakpoint i := by
    change f*(1+z) ≤ _
    have hScale := mul_le_mul_of_nonneg_left (show 1+r' ≤ (9394/10000)*(10646/10000:ℚ) by
      linarith only [hTiny]) (mul_nonneg hf hv)
    have hF' := mul_le_mul_of_nonneg_right hF (show 0 ≤ v*(10646/10000) by positivity)
    have hStart := mul_le_mul_of_nonneg_left hFactor hf
    rw [hb]
    nlinarith only [hScale,hF',hStart]
  have hM := (abs_le.mp (actual_stageMass_near_ideal R j i S C.hk hD)).2
  have hErr : 6/(k:ℚ) ≤ 1/1000000 := (div_le_iff₀ (show (0:ℚ) < k by positivity)).mpr (by linarith only [hLarge])
  change _ - idealStageMass W j i ≤ _ at hM
  linarith only [hM,hIdeal,hErr,(C.breakpoint i).1]

end
end SubadditiveProphet.Refined.TwoBaseline
