import SubadditiveProphet.Refined.TwoLocalFinance
import SubadditiveProphet.Refined.TwoJointMass
import SubadditiveProphet.Refined.StageLabelMarginals
import SubadditiveProphet.Refined.TwoIntegralLower
import SubadditiveProphet.Refined.TwoComplementaryPrice
import SubadditiveProphet.Refined.TwoAssemble
import SubadditiveProphet.Refined.Assembly

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset Filter Topology CommonPartition ComplementaryCover
open Construction (sliceMass inventoryMass)
noncomputable section
variable {k : ℕ} {R : Fin 2 → MarketRecord k}

def cleanBulkUnion (F : ∀ j i, StageBulkCover R j i) (j : Fin 2) (i : Fin k) : Finset (Good k (k^12)) :=
  if i ∈ synchronousDates (twoPaths R) then ∅ else bulkUnion (F j i).pieces

def pairFundingError (k : ℕ) : ℚ := ((8004:ℚ)^2+2*8004)/k

theorem cleanBulkUnion_realizes (F : ∀ j i, StageBulkCover R j i) {j : Fin 2} {i : Fin k}
    (h : i ∉ synchronousDates (twoPaths R)) (x : Good k (k^12)) :
    x ∈ cleanBulkUnion F j i ↔ x (twoPaths R j i) = i ∧ (F j i).test.accepts (fun c a => x c = a) := by
  unfold cleanBulkUnion
  rw [if_neg h]
  exact (F j i).realizes x

theorem selected_pair_mass_raw (C : ComplementaryRegime k) (F : ∀ j i, StageBulkCover R j i)
    {s t : Fin k} (hp : (s,t) ∈ goodComplementaryDates (twoPaths R)) :
    let q₀ := complementaryStageMean R 0 s t (F 0 s).test (F 0 s).paths (F 0 s).path_mem
    let q₁ := complementaryStageMean R 1 t s (F 1 t).test (F 1 t).paths (F 1 t).path_mem
    (1/(k:ℚ))^2*((SubadditiveProphet.Schedule.r k)^2*q₀*q₁-pairFundingError k) ≤
      inventoryMass (outsideJointAt (twoPaths R) (cleanBulkUnion F) (s,t)) := by
  classical
  dsimp only
  let W := twoPaths R
  let B := cleanBulkUnion F
  let P₀ := (F 0 s).paths
  let P₁ := (F 1 t).paths
  let P := P₀ ∪ P₁
  have hP₀ : P₀ ⊆ P := subset_union_left
  have hP₁ : P₁ ⊆ P := subset_union_right
  have hP (j : Fin 2) : W j ∈ P := hP₀ ((F 0 s).path_mem j)
  have h₀ : (F 0 s).test.paths ⊆ P₀ := subset_union_left
  have h₁ : (F 1 t).test.paths ⊆ P₁ := subset_union_left
  obtain ⟨hp,hC⟩ := mem_sdiff.mp hp
  obtain ⟨hs,ht,_⟩ := (mem_filter.mp hp).2
  have hc : W 0 s ≠ W 1 t := fun h => hC (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h := actual_joint_mass_lower R s t C.hk hc hs ht B (F 0 s).test (F 1 t).test
    (cleanBulkUnion_realizes F hs) (cleanBulkUnion_realizes F ht) P (h₀.trans hP₀) (h₁.trans hP₁) hP
  have hp' : (1:ℚ)/k ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt s.isLt))
  have hQ₀ := stageMean_marginal R 0 s t (F 0 s).test hP₀ h₀ (F 0 s).path_mem (by positivity) hp'
  have hQ₁ := stageMean_marginal R 1 t s (F 1 t).test hP₁ h₁ (F 1 t).path_mem (by positivity) hp'
  dsimp only at hQ₀ hQ₁ h
  simp only [show (0:Fin 2).rev = 1 by decide,show (1:Fin 2).rev = 0 by decide] at hQ₀ hQ₁
  rw [hQ₀,hQ₁] at h
  have hp₀ : P₀.card ≤ 4002 := (F 0 s).path_count_bound
  have hp₁ : P₁.card ≤ 4002 := (F 1 t).path_count_bound
  have hWidth : P.card ≤ 8004 := (card_union_le P₀ P₁).trans (Nat.add_le_add hp₀ hp₁)
  have hW : (P.card:ℚ) ≤ 8004 := by exact_mod_cast hWidth
  have hErr : (P.card:ℚ)^2/k+2*P.card/k ≤ pairFundingError k := by
    have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg P.card : (0:ℚ) ≤ P.card) hW 2
    unfold pairFundingError
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hSquare,hW]) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hErr _) (sq_nonneg (1/(k:ℚ)))).trans h

def normalizedBreakpoint (i : Fin k) : ℝ := (Schedule.breakpoint i:ℝ)/k

def leftDeficit (F : ∀ j i, StageBulkCover R j i) (s t : Fin k) : ℝ :=
  (SubadditiveProphet.Schedule.r k:ℝ)^2*normalizedBreakpoint t*
    (stageShortfall R 0 s t (F 0 s).test (F 0 s).paths (F 0 s).path_mem:ℝ)/k

def rightDeficit (F : ∀ j i, StageBulkCover R j i) (s t : Fin k) : ℝ :=
  (SubadditiveProphet.Schedule.r k:ℝ)^2*normalizedBreakpoint s*
    (stageShortfall R 1 t s (F 1 t).test (F 1 t).paths (F 1 t).path_mem:ℝ)/k

theorem selected_pair_credit (C : ComplementaryRegime k) (F : ∀ j i, StageBulkCover R j i)
    {s t : Fin k} (hp : (s,t) ∈ goodComplementaryDates (twoPaths R)) :
    ((SubadditiveProphet.Schedule.r k:ℝ)*normalizedBreakpoint s)*
        ((SubadditiveProphet.Schedule.r k:ℝ)*normalizedBreakpoint t) - leftDeficit F s t - rightDeficit F s t ≤
      (inventoryMass (outsideJointAt (twoPaths R) (cleanBulkUnion F) (s,t)):ℝ)+
      (pairFundingError k:ℝ)/(k:ℝ)^2 := by
  let q₀ := complementaryStageMean R 0 s t (F 0 s).test (F 0 s).paths (F 0 s).path_mem
  let q₁ := complementaryStageMean R 1 t s (F 1 t).test (F 1 t).paths (F 1 t).path_mem
  let x := (Schedule.breakpoint s:ℝ)
  let y := (Schedule.breakpoint t:ℝ)
  let D := max 0 (x-(q₀:ℝ))
  let E := max 0 (y-(q₁:ℝ))
  have hx : 0 ≤ x := (Rat.cast_nonneg (K := ℝ)).mpr ((show (0:ℚ) ≤ 135/1000 by norm_num).trans (C.breakpoint s).1)
  have hy : 0 ≤ y := (Rat.cast_nonneg (K := ℝ)).mpr ((show (0:ℚ) ≤ 135/1000 by norm_num).trans (C.breakpoint t).1)
  have hx₀ : 0 ≤ (q₀:ℝ) := (Rat.cast_nonneg (K := ℝ)).mpr (complementaryStageMean_nonneg ..)
  have hy₀ : 0 ≤ (q₁:ℝ) := (Rat.cast_nonneg (K := ℝ)).mpr (complementaryStageMean_nonneg ..)
  have hh : x*y-y*D-x*E ≤ (q₀:ℝ)*(q₁:ℝ) :=
    joint_credit_lower hx hy hx₀ hy₀ (le_max_left ..) (le_max_left ..)
      (by have h := le_max_right 0 (x-(q₀:ℝ)); change _ ≤ D at h; linarith only [h])
      (by have h := le_max_right 0 (y-(q₁:ℝ)); change _ ≤ E at h; linarith only [h]) le_rfl
  let a := (SubadditiveProphet.Schedule.r k:ℝ)^2/(k:ℝ)^2
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA := (Rat.cast_le (K := ℝ)).mpr (selected_pair_mass_raw C F hp)
  push_cast at hA
  have hFinal := mul_le_mul_of_nonneg_left hh ha
  simp only [normalizedBreakpoint,leftDeficit,rightDeficit,stageShortfall,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  change (SubadditiveProphet.Schedule.r k:ℝ)*(x/k)*((SubadditiveProphet.Schedule.r k:ℝ)*(y/k))-
    (SubadditiveProphet.Schedule.r k:ℝ)^2*(y/k)*D/k-(SubadditiveProphet.Schedule.r k:ℝ)^2*(x/k)*E/k ≤ _
  unfold a at hFinal
  simp only [div_pow,one_pow] at hA
  ring_nf at hA hFinal ⊢
  linarith only [hA,hFinal]

def rowDates (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) : Finset (Fin k) :=
  if i ∈ synchronousDates W then ∅ else deficitRivalDates W j i

def cleanAllowance (F : ∀ j i, StageBulkCover R j i) (S : Finset (Fin k)) (j : Fin 2) (i : Fin k) : ℚ :=
  if i ∈ synchronousDates (twoPaths R) then 0 else stageAllowance R S j i (bulkUnion (F j i).pieces) (F j i).paths.card

theorem goodComplementaryDates_rows {W : Fin 2 → Construction.Path k q} {s t : Fin k}
    (hp : (s,t) ∈ goodComplementaryDates W) : t ∈ rowDates W 0 s ∧ s ∈ rowDates W 1 t := by
  have h := (mem_sdiff.mp hp).1
  obtain ⟨hs,ht,_⟩ := (mem_filter.mp h).2
  simpa only [rowDates,if_neg hs,if_neg ht] using complementaryDates_rival_mem h

theorem mass_eq_scaled_sliceMass {q : ℕ} (i : Fin k) (col : Column k q) (B : Finset (Good k q)) :
    inventoryMass B = sliceMass i col B/(k:ℚ) := by
  let m : ℚ := (slice col i).card
  let M : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hM : 0 < M := Nat.cast_pos.mpr (Construction.inventoryGoods_pos (Nat.zero_lt_of_lt i.isLt))
  have h := Construction.slice_inventoryMass i col
  change m/M = 1/(k:ℚ) at h
  change (B.card:ℚ)/M = ((B.card:ℚ)/m)/(k:ℚ)
  rw [div_eq_mul_one_div ((B.card:ℚ)/m),← h]
  field_simp [hm.ne',hM.ne']

theorem stageFundingError_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    stageFundingError k a ≤ stageFundingError k b := by
  have hq : (a:ℚ) ≤ b := by exact_mod_cast h
  have hq₂ := pow_le_pow_left₀ (Nat.cast_nonneg a : (0:ℚ) ≤ a) hq 2
  unfold stageFundingError
  exact add_le_add (div_le_div_of_nonneg_right hq₂ (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hq (Nat.cast_nonneg _))

theorem clean_stage_price_sum (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (hAvg : averageEarlyBreakpoint k+averageLateBreakpoint k ≤ 2/5)
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (F : ∀ j i, StageBulkCover R j i) :
    let S := chosenSharedDates R
    (44/1000:ℚ)*((∑ j : Fin 2, ∑ i : Fin k, inventoryMass (outsideSale R S (cleanBulkUnion F) j i))+
      ∑ j : Fin 2, ∑ i : Fin k, cleanAllowance F S j i/(k:ℚ)) ≤
      averageComplementaryGain R+2*(localFundingError k+3*stageFundingError k 4002) := by
  classical
  let S := chosenSharedDates R
  let η := localFundingError k+3*stageFundingError k 4002
  have hη : 0 ≤ η := by
    have hkQ : (1:ℚ) < k := by exact_mod_cast C.hk
    have hD : 0 ≤ 2/((k:ℚ)-1) := div_nonneg (by norm_num) (sub_nonneg.mpr hkQ.le)
    unfold η localFundingError stageFundingError sliceError
    positivity
  have hSlot (j : Fin 2) (i : Fin k) :
      (44/1000:ℚ)*(inventoryMass (outsideSale R S (cleanBulkUnion F) j i)+cleanAllowance F S j i/(k:ℚ)) ≤
        complementaryGain i (twoPaths R j i) ((baselinePieces R S j).piece i) ((R j).val.sold i)/(k:ℚ)+η/k := by
    by_cases hi : i ∈ synchronousDates (twoPaths R)
    · have hG := selected_gain_nonneg C.hk (C.r_upper.trans (by norm_num)) R j S i
      simp only [outsideSale,cleanBulkUnion,cleanAllowance,if_pos hi,empty_inter,empty_sdiff,
        inventoryMass,card_empty,Nat.cast_zero,zero_div,add_zero,mul_zero]
      positivity
    · have hA := (stage_weighted_deficits C hAlign hAvg R j i S hX hi (bulkUnion (F j i).pieces)
        (F j i).test (F j i).realizes (F j i).paths subset_union_left (F j i).path_mem).1
      have h := stage_sale_and_allowance_paid C hAlign R j i S hX hi (F j i) hA
      dsimp only at h
      have hη' := stageFundingError_mono (F j i).path_count_bound k
      have hbound : complementaryGain i (twoPaths R j i) ((baselinePieces R S j).piece i) ((R j).val.sold i)+
          localFundingError k+3*stageFundingError k (F j i).paths.card ≤
          complementaryGain i (twoPaths R j i) ((baselinePieces R S j).piece i) ((R j).val.sold i)+η := by
        unfold η
        linarith only [hη']
      have h' := div_le_div_of_nonneg_right (h.trans hbound)
        (show (0:ℚ) ≤ k by positivity)
      rw [add_div,mul_div_assoc,add_div] at h'
      rw [mass_eq_scaled_sliceMass i (twoPaths R j i)]
      simpa only [outsideSale,cleanBulkUnion,cleanAllowance,if_neg hi] using h'
  have h := sum_le_sum (s := (univ : Finset (Fin 2))) (fun j _ =>
    sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hSlot j i))
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  have hk : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := C.hk; omega)
  have hK : (k:ℚ)*(2*(η/k)) = 2*η := by field_simp
  norm_num only [Nat.cast_ofNat] at h
  rw [hK] at h
  dsimp only
  rw [show (44/1000:ℚ) = 11/250 by norm_num]
  exact h

theorem row_deficit_sum (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (hAvg : averageEarlyBreakpoint k+averageLateBreakpoint k ≤ 2/5)
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (F : ∀ j i, StageBulkCover R j i)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k) :
    (∑ t ∈ rowDates (twoPaths R) j i,
      (SubadditiveProphet.Schedule.r k:ℝ)^2*normalizedBreakpoint t*
        (stageShortfall R j i t (F j i).test (F j i).paths (F j i).path_mem:ℝ)/(k:ℝ)) ≤
      (cleanAllowance F S j i:ℝ)/k+(stageFundingError k 4002:ℝ)/k := by
  classical
  by_cases hi : i ∈ synchronousDates (twoPaths R)
  · simp only [rowDates,cleanAllowance,if_pos hi,sum_empty,Rat.cast_zero,zero_div,zero_add]
    unfold stageFundingError
    positivity
  · have h := (stage_weighted_deficits C hAlign hAvg R j i S hX hi (bulkUnion (F j i).pieces)
      (F j i).test (F j i).realizes (F j i).paths subset_union_left (F j i).path_mem).2
    have hE := stageFundingError_mono (F j i).path_count_bound k
    have h' := h.trans (add_le_add_right hE _)
    have hR := (Rat.cast_le (K := ℝ)).mpr h'
    push_cast at hR
    rw [rowDates,if_neg hi,cleanAllowance,if_neg hi,← add_div]
    have hEq : (∑ t ∈ deficitRivalDates (twoPaths R) j i,
        (SubadditiveProphet.Schedule.r k:ℝ)^2*normalizedBreakpoint t*
          (stageShortfall R j i t (F j i).test (F j i).paths (F j i).path_mem:ℝ)/(k:ℝ)) =
        (SubadditiveProphet.Schedule.r k:ℝ)^2*(∑ t ∈ deficitRivalDates (twoPaths R) j i,
          (Schedule.breakpoint t:ℝ)*(stageShortfall R j i t (F j i).test (F j i).paths (F j i).path_mem:ℝ)/(k:ℝ))/(k:ℝ) := by
      rw [← sum_div,mul_sum]
      congr 1
      apply sum_congr rfl
      intro t _
      unfold normalizedBreakpoint
      ring
    rw [hEq]
    exact div_le_div_of_nonneg_right hR (Nat.cast_nonneg _)

theorem good_pair_mass_le_sales (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (B : Fin 2 → Fin k → Finset (Good k q)) :
    (∑ p ∈ goodComplementaryDates (twoPaths R), inventoryMass (outsideJointAt (twoPaths R) B p)) ≤
      (∑ j : Fin 2, ∑ i : Fin k, inventoryMass (outsideSale R S B j i))+inventoryMass (unsoldJoint R B) := by
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun p => (outsideJointAt (twoPaths R) B p).card)
    (sdiff_subset : goodComplementaryDates (twoPaths R) ⊆ complementaryDates (twoPaths R))
    (fun _ _ _ => Nat.zero_le _)).trans (outsideJoint_card_le_sales_add_unused R S B)
  have hQ : (∑ p ∈ goodComplementaryDates (twoPaths R), ((outsideJointAt (twoPaths R) B p).card:ℚ)) ≤
      (∑ j : Fin 2, ∑ i : Fin k, ((outsideSale R S B j i).card:ℚ))+(unsoldJoint R B).card := by exact_mod_cast h
  have hQ' := div_le_div_of_nonneg_right hQ (show (0:ℚ) ≤ Fintype.card (Good k q) by positivity)
  simpa only [inventoryMass,add_div,sum_div] using hQ'

def twoExtraError (k : ℕ) : ℝ :=
  (44/1000:ℝ)*(2*(stageFundingError k 4002:ℝ)+(pairFundingError k:ℝ))+
    2*((localFundingError k:ℝ)+3*(stageFundingError k 4002:ℝ))

theorem small_overlap_gain_sum (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (hAvg : averageEarlyBreakpoint k+averageLateBreakpoint k ≤ 2/5)
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (F : ∀ j i, StageBulkCover R j i) :
    (44/1000:ℝ)*(SubadditiveProphet.Schedule.r k:ℝ)^2*(pairWeight (twoPaths R):ℝ) ≤
      (averageComplementaryGain R:ℝ)+(inventoryMass (unsoldJoint R (cleanBulkUnion F)):ℝ)+twoExtraError k := by
  classical
  let W := twoPaths R
  let B := cleanBulkUnion F
  let S := chosenSharedDates R
  let A := goodComplementaryDates W
  let r := (SubadditiveProphet.Schedule.r k:ℝ)
  let η := (stageFundingError k 4002:ℝ)
  let ε := (pairFundingError k:ℝ)
  let gain := (averageComplementaryGain R:ℝ)
  let unused := (inventoryMass (unsoldJoint R B):ℝ)
  let sales := (∑ j : Fin 2, ∑ i : Fin k, (inventoryMass (outsideSale R S B j i):ℝ))
  let allow := (∑ j : Fin 2, ∑ i : Fin k, (cleanAllowance F S j i:ℝ)/k)
  let joint := (∑ p ∈ A, (inventoryMass (outsideJointAt W B p):ℝ))
  have hh₀ : ∀ s : Fin k, ∑ t ∈ rowDates W 0 s, leftDeficit F s t ≤ (cleanAllowance F S 0 s:ℝ)/k+η/k :=
    fun s => row_deficit_sum C hAlign hAvg hX F S 0 s
  have hh₁ : ∀ t : Fin k, ∑ s ∈ rowDates W 1 t, rightDeficit F s t ≤ (cleanAllowance F S 1 t:ℝ)/k+η/k :=
    fun t => row_deficit_sum C hAlign hAvg hX F S 1 t
  have hNon (i : Fin k) : 0 ≤ normalizedBreakpoint i := by
    have hi := (Rat.cast_nonneg (K := ℝ)).mpr ((show (0:ℚ) ≤ 135/1000 by norm_num).trans (C.breakpoint i).1)
    exact div_nonneg hi (Nat.cast_nonneg _)
  have hD₀ (s t : Fin k) : 0 ≤ leftDeficit F s t := by
    unfold leftDeficit
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hNon t)) (Rat.cast_nonneg.mpr (le_max_left ..))) (Nat.cast_nonneg _)
  have hD₁ (s t : Fin k) : 0 ≤ rightDeficit F s t := by
    unfold rightDeficit
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hNon s)) (Rat.cast_nonneg.mpr (le_max_left ..))) (Nat.cast_nonneg _)
  have h := pair_weight_bound A (rowDates W 0) (rowDates W 1)
    (fun p hp => (goodComplementaryDates_rows hp).1) (fun p hp => (goodComplementaryDates_rows hp).2)
    (fun i => r*normalizedBreakpoint i) (fun p => (inventoryMass (outsideJointAt W B p):ℝ))
    (leftDeficit F) (rightDeficit F) (fun s => (cleanAllowance F S 0 s:ℝ)/k+η/k)
    (fun t => (cleanAllowance F S 1 t:ℝ)/k+η/k) (ε/(k:ℝ)^2) hD₀ hD₁ hh₀ hh₁
    (fun p hp => selected_pair_credit C F hp)
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := C.hk; omega)
  have hWeight : (∑ p ∈ A, (r*normalizedBreakpoint p.1)*(r*normalizedBreakpoint p.2)) = r^2*(pairWeight W:ℝ) := by
    unfold pairWeight
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold normalizedBreakpoint
    ring
  have hη : (k:ℝ)*(η/k) = η := by field_simp
  have hAdd (j : Fin 2) : (∑ t : Fin k, ((cleanAllowance F S j t:ℝ)/k+η/k)) =
      (∑ t : Fin k, (cleanAllowance F S j t:ℝ)/k)+η := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hη]
  have hSum : (∑ s : Fin k, ((cleanAllowance F S 0 s:ℝ)/k+η/k))+
      (∑ t : Fin k, ((cleanAllowance F S 1 t:ℝ)/k+η/k)) = allow+2*η := by
    rw [hAdd 0,hAdd 1]
    simp only [allow,Fin.sum_univ_two]
    ring
  have hCard : (A.card:ℝ) ≤ (k:ℝ)^2 := by
    have hC : A.card ≤ k^2 := by simpa [Fintype.card_prod,pow_two] using card_le_univ A
    exact_mod_cast hC
  have hε : 0 ≤ ε := by unfold ε pairFundingError; push_cast; positivity
  have hErr : (A.card:ℝ)*(ε/(k:ℝ)^2) ≤ ε := by
    have h := mul_le_mul_of_nonneg_right hCard (div_nonneg hε (sq_nonneg (k:ℝ)))
    exact h.trans_eq (by field_simp [hK])
  have hPair : r^2*(pairWeight W:ℝ) ≤ joint+allow+(2*η+ε) := by
    rw [hWeight] at h
    unfold joint
    linarith only [h,hSum,hErr]
  have hSales : joint ≤ sales+unused := by
    have h := (Rat.cast_le (K := ℝ)).mpr (good_pair_mass_le_sales R S B)
    push_cast at h
    exact h
  have hPrice : (44/1000:ℝ)*(sales+allow) ≤ gain+2*((localFundingError k:ℝ)+3*η) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (clean_stage_price_sum C hAlign hAvg hX F)
    push_cast at h
    exact h
  have hu : 0 ≤ unused := by unfold unused inventoryMass; push_cast; positivity
  have h := pair_credit_le_total_gain (by norm_num) hu hSales hPair hPrice
  change (44/1000:ℝ)*r^2*(pairWeight W:ℝ) ≤ gain+unused+
    ((44/1000)*(2*η+ε)+2*((localFundingError k:ℝ)+3*η))
  linarith only [h]

theorem twoExtraError_tendsto : Tendsto twoExtraError atTop (𝓝 0) := by
  let a : ℝ := (44/1000)*(2*(4002^2+4002)+(8004^2+2*8004)) +
    2*(9*1001*4000^2+3+3*(4002^2+4002))
  have h (k : ℕ) : twoExtraError k = a*(1/(k:ℝ))+16*(1/((k:ℝ)-1)) := by
    unfold twoExtraError localFundingError stageFundingError pairFundingError sliceError a
    push_cast
    ring
  rw [funext h]
  have hK : Tendsto (fun k : ℕ => (k:ℝ)-1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1:ℝ) tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun k : ℕ => 1/((k:ℝ)-1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hK
  simpa only [mul_zero,add_zero] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a).add (hInv.const_mul 16)

/-- The complementary correction supplies the missing price margin for
every small-overlap two-record cover on the aligned sequence. -/
theorem aligned_small_overlap_two_cover :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
        ∀ R : Fin 2 → MarketRecord k,
          overlapFraction (twoPaths R) ≤ 1/16 →
          (univ : Finset (Good k (k^12))) ⊆ univ.biUnion (fun j => (R j).val.leftover) →
          exactTwoBase R+complementaryCredit-overlapFraction (twoPaths R)/500-err n ≤
            ((∑ j : Fin 2, (finalMenu k (k^12)).price (some (R j)) / Fintype.card (Good k (k^12)):ℚ):ℝ) := by
  classical
  obtain ⟨e,he,hE⟩ := uniform_pair_weight_margin
  let k (n : ℕ) := gridIndex n+2
  have hk : Tendsto k atTop atTop := (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  let err (n : ℕ) := e (k n)+twoExtraError (k n)
  refine ⟨err,by simpa [err,Function.comp_def] using (he.comp hk).add (twoExtraError_tendsto.comp hk),?_⟩
  filter_upwards [hk.eventually eventual_complementaryRegime,hk.eventually eventual_average_breakpoint_le,hk.eventually hE]
    with n C hAvg hPair
  dsimp only
  intro R hx hCover
  change Fin 2 → MarketRecord (k n) at R
  have hAlign : 16 ∣ k n := by
    rw [show k n = 6144*(n+1) from gridIndex_stages n]
    exact (show 16 ∣ 6144 by decide).trans (dvd_mul_right 6144 (n+1))
  have hK : (0:ℝ) < k n := by exact_mod_cast (show 0 < k n by have := C.hk; omega)
  have hX : 16*(synchronousDates (twoPaths R)).card ≤ k n := by
    change ((synchronousDates (twoPaths R)).card:ℝ)/(k n:ℝ) ≤ 1/16 at hx
    have h := (div_le_iff₀ hK).mp hx
    exact_mod_cast (show (16:ℝ)*((synchronousDates (twoPaths R)).card:ℝ) ≤ k n by linarith only [h])
  let F (j : Fin 2) (i : Fin (k n)) : StageBulkCover R j i :=
    Classical.choice (StageBulkCover.exists_of_regime C hAlign R j i)
  have hGain := small_overlap_gain_sum C hAlign hAvg hX F
  have hMass := hPair ((k n)^12) (twoPaths R)
  have h := exactTwoBase_add_complementary_le_price C.hk (C.r_upper.trans (by norm_num)) R (cleanBulkUnion F) hCover
  change exactTwoBase R+complementaryCredit-((synchronousDates (twoPaths R)).card:ℝ)/(k n:ℝ)/500-err n ≤ _
  unfold err
  linarith only [hMass,hGain,h]

theorem aligned_two_cover : AlignedCoverBound (· = 2) :=
  aligned_two_cover_of_small_overlap aligned_small_overlap_two_cover

end
end SubadditiveProphet.Refined.TwoBaseline
