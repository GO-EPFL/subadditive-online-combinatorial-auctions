import SubadditiveProphet.Refined.TwoStageFunding
import SubadditiveProphet.Refined.GrantAccounting

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition ComplementaryCover
open Construction (sliceMass)
open SubadditiveProphet.Schedule (lam)
noncomputable section
variable {k : ℕ}

abbrev MarketRecord (k : ℕ) := RegularRecord k (k^12)

structure StageBulkCover (R : Fin 2 → MarketRecord k) (j : Fin 2) (i : Fin k) where
  pieces : Finset {B : Finset (Good k (k^12)) // offered i (twoPaths R j i) B}
  test : BulkHitTest i (twoPaths R j i)
  path_count : test.paths.card ≤ 4000
  realizes : ∀ x, x ∈ bulkUnion pieces ↔ x (twoPaths R j i) = i ∧ test.accepts (fun c a => x c = a)
  complement_bound :
    let col := twoPaths R j i
    let L := (R j).val.sold i
    let H := slice col i
    let err := 3*(3*sliceError k+2/((k:ℚ)-1)+1/k)
    sliceMass i col (H \ L)-normalizedBase i col (H \ L) ≤
      lam i*(Schedule.normalizedRebate i (sliceMass i col (bulkUnion pieces))-
        sliceMass i col (bulkUnion pieces ∩ L)+err)

theorem StageBulkCover.exists_of_regime (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (R : Fin 2 → MarketRecord k) (j : Fin 2) (i : Fin k) : Nonempty (StageBulkCover R j i) := by
  have hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8 :=
    ⟨(by norm_num : (1/3:ℚ) ≤ 3678/10000).trans C.r_lower,C.r_upper.trans (by norm_num)⟩
  have hk : 9000 ≤ k := by have := C.large; omega
  obtain ⟨J,hPrice,hCover⟩ := exists_complementary_union_estimate i (twoPaths R j i) hk hAlign hr ((R j).val.sold i)
  obtain ⟨d,hD,hReal⟩ := bulkUnion_test J
  have hC := bulk_count_le hk hr J hPrice
  refine ⟨⟨J,d,by omega,hReal,?_⟩⟩
  dsimp only at hCover ⊢
  unfold normalizedBase sliceMass
  rw [← sub_div]
  exact hCover

def StageBulkCover.paths {R : Fin 2 → MarketRecord k} {j : Fin 2} {i : Fin k} (C : StageBulkCover R j i) :
    Finset (Construction.Path k (k^12)) := C.test.paths ∪ {twoPaths R 0,twoPaths R 1}

theorem StageBulkCover.path_mem {R : Fin 2 → MarketRecord k} {j : Fin 2} {i : Fin k} (C : StageBulkCover R j i) (t : Fin 2) :
    twoPaths R t ∈ C.paths := by fin_cases t <;> simp [StageBulkCover.paths]

theorem StageBulkCover.path_count_bound {R : Fin 2 → MarketRecord k} {j : Fin 2} {i : Fin k} (C : StageBulkCover R j i) :
    C.paths.card ≤ 4002 := by
  have h := card_union_le C.test.paths ({twoPaths R 0,twoPaths R 1} : Finset _)
  have h₂ : ({twoPaths R 0,twoPaths R 1} : Finset (Construction.Path k (k^12))).card ≤ 2 := by
    by_cases hEq : twoPaths R 0 = twoPaths R 1 <;> simp [hEq]
  have h₁ := C.path_count
  unfold StageBulkCover.paths
  omega

def localFundingError (k : ℕ) : ℚ := 2/((k:ℚ)-1)+3*(3*sliceError k+2/((k:ℚ)-1)+1/k)

private theorem full_discount_room (C : ComplementaryRegime k) (i : Fin k) (col : Column k (k^12)) :
    1-normalizedBase i col (slice col i) ≤ lam i*(48/100) := by
  let b := Schedule.breakpoint i
  let p : ℚ := 483/1000
  have hB := C.breakpoint i
  have hb₀ : 0 ≤ b := by linarith only [hB.1]
  have hb₁ : b ≤ p := hB.2
  have hP : 0 ≤ p := by norm_num [p]
  have hPoly : 0 ≤ 3*(p+b)-2*(p^2+p*b+b^2) := by
    have h₁ := mul_nonneg (add_nonneg hP hb₀) (show 0 ≤ 3-2*(p+b) by dsimp [p] at hb₁ ⊢; linarith only [hb₁])
    nlinarith only [h₁,mul_nonneg hP hb₀]
  have hPlateau : Schedule.plateau i ≤ (477/1000:ℚ) := by
    have h := mul_nonneg (sub_nonneg.mpr hb₁) hPoly
    change b^2*(3-2*b) ≤ _
    calc
      _ ≤ p^2*(3-2*p) := by nlinarith only [h]
      _ ≤ _ := by norm_num [p]
  have hk : 9000 ≤ k := by have := C.large; omega
  have hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8 :=
    ⟨(by norm_num : (1/3:ℚ) ≤ 3678/10000).trans C.r_lower,C.r_upper.trans (by norm_num)⟩
  have hFull := finite_slice_lower hk hr i col
  rw [sliceValue_full] at hFull
  have hm : (0:ℚ) < (slice col i).card := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hFull' : 1-Schedule.sliceLoss i-sliceError k ≤ normalizedBase i col (slice col i) :=
    (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hFull)
  have hl : (3678/10000:ℚ) ≤ lam i := by
    have hw := SubadditiveProphet.Schedule.w_pos C.hk
    have hw' := SubadditiveProphet.Schedule.w_lt_one (show 0 < k by omega)
    exact C.r_lower.trans (pow_le_pow_of_le_one hw.le hw'.le (by omega))
  have he : sliceError k ≤ 1/1000 := by
    unfold sliceError
    apply (div_le_iff₀ (by positivity : (0:ℚ) < k)).mpr
    have hK := (show (10^15:ℚ) ≤ k by exact_mod_cast C.large)
    norm_num
    exact (show (16016000000:ℚ) ≤ (1/1000)*(10^15) by norm_num).trans
      (mul_le_mul_of_nonneg_left hK (by norm_num))
  have hL := mul_le_mul_of_nonneg_left hPlateau (SubadditiveProphet.Schedule.lam_mem i).1
  unfold Schedule.sliceLoss at hFull'
  nlinarith only [hFull',hL,hl,he]

theorem selected_gain_nonneg (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → MarketRecord k) (j : Fin 2) (S : Finset (Fin k)) (i : Fin k) :
    0 ≤ complementaryGain i (twoPaths R j i) ((baselinePieces R S j).piece i) ((R j).val.sold i) := by
  let P := baselinePieces R S j
  generalize he : P.rival i = o
  cases o with
  | none =>
    have hEmpty : P.piece i = ∅ := by simp [SelectedPieces.piece,he]
    change 0 ≤ complementaryGain i (twoPaths R j i) (P.piece i) ((R j).val.sold i)
    rw [hEmpty]
    have h := sliceValue_le_card i (twoPaths R j i) ((R j).val.sold i)
    have hSub : (R j).val.sold i ⊆ slice (twoPaths R j i) i := (R j).val.inSlice i
    rw [inter_eq_left.mpr hSub] at h
    have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) (slice (twoPaths R j i) i).card)
    unfold complementaryGain
    rw [effectiveRebate_empty i _ (Schedule.breakpoint_bounds hk hr i)]
    simp only [empty_sdiff,Construction.sliceMass,card_empty,Nat.cast_zero,zero_div,mul_zero,add_zero,sub_zero]
    exact sub_nonneg.mpr h'
  | some p =>
    exact complementary_gain_nonneg i (twoPaths R j i)
      ⟨twoPaths R j,p,rfl,P.admissible i p he,P.realizes he⟩ ((R j).val.inSlice i)

theorem stage_sale_and_allowance_paid (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (R : Fin 2 → MarketRecord k) (j : Fin 2) (i : Fin k) (S : Finset (Fin k))
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (hS : i ∉ synchronousDates (twoPaths R))
    (F : StageBulkCover R j i) (hAllow : 0 ≤ stageAllowance R S j i (bulkUnion F.pieces) F.paths.card) :
    let B := bulkUnion F.pieces
    let E := (baselinePieces R S j).piece i
    let col := twoPaths R j i
    let L := (R j).val.sold i
    (44/1000:ℚ)*(sliceMass i col ((B ∩ L) \ E)+stageAllowance R S j i B F.paths.card) ≤
      complementaryGain i col E L+localFundingError k+3*stageFundingError k F.paths.card := by
  classical
  dsimp only
  let W := twoPaths R
  let B := bulkUnion F.pieces
  let E := (baselinePieces R S j).piece i
  let col := W j i
  let L := (R j).val.sold i
  let H := slice col i
  let b := (Schedule.breakpoint i:ℝ)
  let e := (sliceMass i col E:ℝ)
  let w := (sliceMass i col B:ℝ)
  let lamr := (lam i:ℝ)
  let D := 1-(normalizedBase i col H:ℝ)
  let kap := e-cappedRebate b e
  let envErr := (3*(3*sliceError k+2/((k:ℚ)-1)+1/k):ℚ)
  let fullErr := 2/((k:ℚ)-1)
  let η := (stageFundingError k F.paths.card:ℝ)
  have hkQ : (1:ℚ) < k := by exact_mod_cast C.hk
  have hf₀ : 0 ≤ fullErr := div_nonneg (by norm_num) (sub_nonneg.mpr hkQ.le)
  have henv₀ : 0 ≤ envErr := by
    have h₁ : 0 ≤ sliceError k := by unfold sliceError; positivity
    change 0 ≤ 3*(3*sliceError k+fullErr+1/(k:ℚ))
    positivity
  have hη : 0 ≤ η := by unfold η stageFundingError; positivity
  have hb : b ∈ Set.Icc (135/1000) (483/1000) := by
    obtain ⟨h₀,h₁⟩ := C.breakpoint i
    exact ⟨by simpa only [b,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h₀,
      by simpa only [b,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h₁⟩
  have hMass := small_stage_mass_lower C hAlign R S i j hX hS
  have hE₀ : 0 ≤ e := by unfold e sliceMass; positivity
  have he := (Rat.cast_le (K := ℝ)).mpr (small_stage_mass_upper C R S i j hX hS)
  have hD := (Rat.cast_le (K := ℝ)).mpr (full_discount_room C i col)
  have hLow : (168/1000:ℝ) ≤ lamr*e ∨ (b ≤ 27/100 ∧ (134/1000:ℝ) ≤ lamr*e) := by
    by_cases hi : Schedule.early i
    · left
      simpa only [lamr,e,W,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr (hMass.2.2 hi)
    · right
      exact ⟨by simpa only [b,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (C.breakpoint_late i hi),
        by simpa only [lamr,e,W,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr hMass.2.1⟩
  have hL₀ : 0 ≤ lamr := (Rat.cast_nonneg (K := ℝ)).mpr (SubadditiveProphet.Schedule.lam_mem i).1
  have hL₁ : lamr ≤ 1 := by
    simpa only [lamr,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (SubadditiveProphet.Schedule.lam_mem i).2
  push_cast at he hD
  change e ≤ (1065/1000:ℝ)*b at he
  change D ≤ lamr*(48/100) at hD
  obtain ⟨hKap,hRate,hSlack,hRoom⟩ := complementary_stage_rates hb hL₀ hE₀ he hD hLow
  have hK₁ : kap ≤ 1 := by
    unfold kap
    have hE : e ≤ 1 := by linarith only [he,hb.2]
    have h := cappedRebate_nonnegative (b := b) (v := e) ⟨by linarith only [hb.1],by linarith only [hb.2]⟩ hE₀
    linarith only [h,hE]
  have hRr : SubadditiveProphet.Schedule.r k ≤ 3/8 := C.r_upper.trans (by norm_num)
  have hFull := (Rat.cast_le (K := ℝ)).mpr (finite_market_full_slice_upper i col C.hk hAlign hRr)
  change ((normalizedBase i col H:ℚ):ℝ) ≤ ((1-Schedule.sliceLoss i+lam i*fullErr:ℚ):ℝ) at hFull
  simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Schedule.sliceLoss] at hFull
  have hLower : lamr*(Schedule.plateau i:ℝ) ≤ D+lamr*(fullErr:ℝ) := by unfold D lamr; linarith only [hFull]
  have hCov := (Rat.cast_le (K := ℝ)).mpr F.complement_bound
  have hCov' : (sliceMass i col (H \ L):ℝ)-(normalizedBase i col (H \ L):ℝ) ≤
      lamr*cappedRebate b w-lamr*(sliceMass i col (B ∩ L):ℝ)+lamr*(envErr:ℝ) := by
    unfold lamr b w envErr
    push_cast at hCov
    try push_cast
    rw [cast_normalizedRebate] at hCov
    nlinarith only [hCov]
  have hOffer : offered i col E := by
    have hn : W j.rev i ≠ W j i := fun h => hS ((reverse_eq_iff j i).mp h)
    have hTest (r : RivalPiece k (k^12)) (hr : (baselinePieces R S j).rival i = some r) : offered i col E :=
      ⟨W j,r,rfl,(baselinePieces R S j).admissible i r hr,(baselinePieces R S j).realizes hr⟩
    by_cases he : Schedule.early i
    · exact hTest (.oneDate (W j.rev) (legalEarlyDates W j i)) (by simp [baselinePieces,baselineRival,W,hn,he])
    · exact hTest (.one (W j.rev)) (by simp [baselinePieces,baselineRival,W,hn,he])
  have hGain := complementary_gain_lower C.hk hOffer ((R j).val.inSlice i) (lamr*(fullErr:ℝ)) (lamr*(envErr:ℝ)) hCov' hLower hRoom
  let x := (sliceMass i col ((B ∩ L) \ E):ℝ)
  let s := (stageAllowance R S j i B F.paths.card:ℝ)
  have hX₀ : 0 ≤ x := by unfold x sliceMass; positivity
  have hs : 0 ≤ s := (Rat.cast_nonneg (K := ℝ)).mpr hAllow
  have hAdjust : x+s-3*η = (sliceMass i col (B ∩ E):ℝ)-e*w+x+(b*(2-b)-e)*max (b-w) 0 := by
    unfold s stageAllowance stageCovariance stageGap η e b w
    push_cast
    rw [max_comm (0:ℝ)]
    ring
  have hTerm : lamr*kap*(x+s-3*η) ≤ (complementaryGain i col E L:ℝ)+kap*(lamr*(fullErr:ℝ)+lamr*(envErr:ℝ)) := by
    rw [hAdjust]
    exact hGain
  have hScale := mul_le_mul_of_nonneg_right hRate.le (add_nonneg hX₀ hs)
  have hErr₀ : 0 ≤ (fullErr:ℝ)+(envErr:ℝ) := by exact_mod_cast add_nonneg hf₀ henv₀
  have hErr := mul_le_of_le_one_left hErr₀ (mul_le_of_le_one_left hL₀ hK₁ |>.trans hL₁)
  have hErr' := mul_le_of_le_one_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hη)
    (mul_le_of_le_one_left hL₀ hK₁ |>.trans hL₁)
  have hFinal : (44/1000:ℝ)*(x+s) ≤ (complementaryGain i col E L:ℝ)+(fullErr:ℝ)+(envErr:ℝ)+3*η := by
    nlinarith only [hScale,hTerm,hErr,hErr']
  change _ ≤ complementaryGain i col E L+(fullErr+envErr)+3*stageFundingError k F.paths.card
  apply (Rat.cast_le (K := ℝ)).mp
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  unfold x s η at hFinal
  linarith only [hFinal]

end
end SubadditiveProphet.Refined.TwoBaseline
