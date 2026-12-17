import SubadditiveProphet.Refined.NominalEnvelope
import SubadditiveProphet.Refined.ComplementaryRates
import SubadditiveProphet.Refined.CoverCharges

namespace SubadditiveProphet.Refined
open Finset CommonPartition ComplementaryCover
open Construction (sliceMass)
noncomputable section
variable {k q : ℕ} {i : Fin k} {col : Column k q}

/-- Paying for one offered piece and then for singletons bounds the
untransformed value of the grant and leaves its unused-piece charge. -/
theorem base_grant_le_rebate {E L : Finset (Good k q)}
    (hE : offered i col E) (hL : L ⊆ slice col i) :
    (baseSliceValue i col).value L / (slice col i).card ≤ sliceMass i col L -
      effectiveRebate i col E + SubadditiveProphet.Schedule.lam i * sliceMass i col (E \ L) := by
  classical
  let H := slice col i
  let m : ℚ := H.card
  let R := SubadditiveProphet.Schedule.lam i
  let C := localMenu i col
  let e := sliceMass i col E
  let d := min (Schedule.normalizedRebate i e) e
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hR : 0 ≤ R := (SubadditiveProphet.Schedule.lam_mem i).1
  have hPrice : C.price (.inr ⟨E,hE⟩) = e-d := by
    change max 0 (e-Schedule.normalizedRebate i e) = e-d
    unfold d
    rcases le_total (Schedule.normalizedRebate i e) e with h | h
    · simp [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    · simp [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
  have hBuy := C.value_le_piece (Sum.inr ⟨E,hE⟩) (S := L ∩ E) inter_subset_right
  rw [hPrice] at hBuy
  have hRest : C.value (L \ E) ≤ ((L \ E).card:ℚ)/m := by
    rw [div_eq_mul_inv,← one_div]
    exact Construction.singleton_bound C.valuation _ _ (fun x _ => C.value_le_piece (Sum.inl x) Subset.rfl)
  have hUnion := C.value_subadditive (L ∩ E) (L \ E)
  rw [show (L ∩ E) ∪ (L \ E) = L by ext x; simp; tauto] at hUnion
  have hCover := hUnion.trans (add_le_add hBuy hRest)
  have hCount : E.card + (L \ E).card = L.card+(E \ L).card := by
    have h₁ := card_sdiff_add_card_inter E L
    have h₂ := card_sdiff_add_card_inter L E
    rw [inter_comm L E] at h₂
    omega
  have hMass : e+(L \ E).card/m = ((L.card:ℚ)/m)+(E \ L).card/m := by
    change ((E.card:ℚ)/m)+(L \ E).card/m = _
    rw [← add_div,← add_div]
    exact congrArg (fun t : ℚ => t/m) (by exact_mod_cast hCount)
  change m*(((1-R)/m)*((L ∩ H).card:ℚ)+R*C.value (L ∩ H))/m ≤ L.card/m -R*d+R*((E \ L).card/m)
  rw [inter_eq_left.mpr hL,mul_div_cancel_left₀ _ hm.ne']
  have hC := mul_le_mul_of_nonneg_left hCover hR
  linarith only [hC,show ((1-R)/m)*(L.card:ℚ)+R*(e-d+(L \ E).card/m) =
      L.card/m-R*d+R*((E \ L).card/m) by linear_combination R*hMass]

theorem complementary_intersection_charge (B E L : Finset (Good k q)) :
    sliceMass i col (B ∩ E) + sliceMass i col ((B ∩ L) \ E) ≤
      sliceMass i col (E \ L) + sliceMass i col (B ∩ L) := by
  classical
  have hsplit : (B ∩ E).card = (B ∩ E ∩ L).card + ((B ∩ E) \ L).card := by
    linarith only [card_sdiff_add_card_inter (B ∩ E) L]
  have hsplit' : (B ∩ L).card = (B ∩ E ∩ L).card + ((B ∩ L) \ E).card := by
    have h := card_sdiff_add_card_inter (B ∩ L) E
    rw [inter_right_comm B L E] at h
    omega
  have hCard := card_le_card (sdiff_subset_sdiff (inter_subset_right : B ∩ E ⊆ E) Subset.rfl :
    (B ∩ E) \ L ⊆ E \ L)
  have h : (B ∩ E).card + ((B ∩ L) \ E).card ≤ (E \ L).card+(B ∩ L).card := by omega
  unfold sliceMass
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- Express the actual extra saving on a grant in the same units as the
local menu. The ordinary rebate and unused-piece charge are removed once. -/
def complementaryGain (i : Fin k) (col : Column k q) (E L : Finset (Good k q)) : ℚ :=
  sliceMass i col L - (sliceValue i col).value L/(slice col i).card +
    SubadditiveProphet.Schedule.lam i*sliceMass i col (E \ L)-effectiveRebate i col E

theorem complementary_gain_nonneg (i : Fin k) (col : Column k q) {E L : Finset (Good k q)}
    (hE : offered i col E) (hL : L ⊆ slice col i) : 0 ≤ complementaryGain i col E L := by
  have h := base_grant_le_rebate hE hL
  have hV := (baseSliceValue i col).proportionalValue_le (slice col i) L
  rw [inter_eq_left.mpr hL] at hV
  have hV' := div_le_div_of_nonneg_right hV (show (0:ℚ) ≤ (slice col i).card by positivity)
  change (sliceValue i col).value L/(slice col i).card ≤ _ at hV'
  unfold complementaryGain
  linarith only [h,hV']

def normalizedBase (i : Fin k) (col : Column k q) (A : Finset (Good k q)) : ℚ :=
  (baseSliceValue i col).value A/(slice col i).card

theorem normalizedBase_compl_bounds {L : Finset (Good k q)} (hL : L ⊆ slice col i) :
    normalizedBase i col (slice col i) ≤ normalizedBase i col L + normalizedBase i col (slice col i \ L) ∧
      normalizedBase i col L + normalizedBase i col (slice col i \ L) ≤ 1 := by
  classical
  let H := slice col i
  let v := baseSliceValue i col
  have hm : (0:ℚ) < H.card := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hPart : L ∪ (H \ L) = H := by ext x; have h := @hL x; simp only [mem_union,mem_sdiff]; tauto
  have hSub := v.subadditive L (H \ L)
  rw [hPart] at hSub
  refine ⟨?_,?_⟩
  · unfold normalizedBase
    rw [← add_div]
    exact div_le_div_of_nonneg_right hSub hm.le
  have h₀ := baseSliceValue_le_card i col L
  have h₁ := baseSliceValue_le_card i col (H \ L)
  rw [inter_eq_left.mpr hL] at h₀
  rw [inter_eq_left.mpr (sdiff_subset : H \ L ⊆ H)] at h₁
  unfold normalizedBase
  rw [← add_div,div_le_one hm]
  have hCard : (L.card:ℚ)+(H \ L).card = H.card := by
    exact_mod_cast (show L.card+(H \ L).card = H.card by rw [add_comm,card_sdiff_add_card_eq_card hL])
  linarith only [h₀,h₁,hCard]

theorem cast_normalizedRebate (i : Fin k) (v : ℚ) :
    (Schedule.normalizedRebate i v:ℝ) = cappedRebate (Schedule.breakpoint i:ℝ) (v:ℝ) := by
  simp [Schedule.normalizedRebate,Schedule.plateau,cappedRebate]

theorem cast_effectiveRebate {E : Finset (Good k q)} (he : 0 ≤ sliceMass i col E) :
    (effectiveRebate i col E:ℝ) =
      (SubadditiveProphet.Schedule.lam i:ℝ)*cappedRebate (Schedule.breakpoint i:ℝ) (sliceMass i col E:ℝ) := by
  have he' := (Rat.cast_nonneg (K := ℝ)).mpr he
  have h : cappedRebate (Schedule.breakpoint i:ℝ) (sliceMass i col E:ℝ) ≤ (sliceMass i col E:ℝ) := by
    refine (cappedRebate_le_tangent ..).trans (mul_le_of_le_one_left he' ?_)
    nlinarith only [sq_nonneg (1-(Schedule.breakpoint i:ℝ))]
  have hr := (Rat.cast_le (K := ℝ)).mp ((cast_normalizedRebate i (sliceMass i col E)).trans_le h)
  change ((SubadditiveProphet.Schedule.lam i*min (Schedule.normalizedRebate i (sliceMass i col E))
    (sliceMass i col E):ℚ):ℝ) = _
  rw [min_eq_left hr,Rat.cast_mul,cast_normalizedRebate]

/-- Instantiate the scalar discount estimate with the value of an actual
grant and the bulk union chosen in its complement. -/
theorem complementary_gain_lower {E L B : Finset (Good k q)}
    (hk : 1 < k) (hE : offered i col E) (hL : L ⊆ slice col i)
    (fullErr envelopeErr : ℝ)
    (hCover : let H := slice col i
      let R := (SubadditiveProphet.Schedule.lam i:ℝ)
      let b := (Schedule.breakpoint i:ℝ)
      let w := (sliceMass i col B:ℝ)
      (sliceMass i col (H \ L):ℝ)-(normalizedBase i col (H \ L):ℝ) ≤
        R*cappedRebate b w - R*(sliceMass i col (B ∩ L):ℝ)+envelopeErr)
    (hD : (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.plateau i:ℝ) ≤
      1-(normalizedBase i col (slice col i):ℝ)+fullErr)
    (hRoom : let e := (sliceMass i col E:ℝ)
      let b := (Schedule.breakpoint i:ℝ)
      1-(normalizedBase i col (slice col i):ℝ) ≤
        (SubadditiveProphet.Schedule.lam i:ℝ)*(1-(e-cappedRebate b e))) :
    let b := (Schedule.breakpoint i:ℝ)
    let e := (sliceMass i col E:ℝ)
    let w := (sliceMass i col B:ℝ)
    let κ := e-cappedRebate b e
    (SubadditiveProphet.Schedule.lam i:ℝ)*κ*
        ((sliceMass i col (B ∩ E):ℝ)-e*w+(sliceMass i col ((B ∩ L) \ E):ℝ)+
          (b*(2-b)-e)*max (b-w) 0) ≤
      (complementaryGain i col E L:ℝ)+κ*(fullErr+envelopeErr) := by
  classical
  let H := slice col i
  let R := (SubadditiveProphet.Schedule.lam i:ℝ)
  let b := (Schedule.breakpoint i:ℝ)
  let e := (sliceMass i col E:ℝ)
  let w := (sliceMass i col B:ℝ)
  let D := 1-(normalizedBase i col H:ℝ)
  let s := (sliceMass i col L:ℝ)
  let z := (normalizedBase i col L:ℝ)
  let z' := (normalizedBase i col (H \ L):ℝ)
  let delta := (sliceMass i col (E \ L):ℝ)
  let comp := (sliceMass i col (B ∩ L):ℝ)
  let overlap := (sliceMass i col (B ∩ E):ℝ)
  let sale := (sliceMass i col ((B ∩ L) \ E):ℝ)
  have hm : (0:ℚ) < H.card := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have he : 0 ≤ sliceMass i col E := by unfold sliceMass; positivity
  have hC := cast_effectiveRebate he
  have hCap := normalizedBase_compl_bounds (i := i) (col := col) hL
  have hSum : 1-D ≤ z+z' := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCap.1
    push_cast at h
    change (normalizedBase i col H:ℝ) ≤ z+z' at h
    unfold D
    linarith only [h]
  have hCap' : z+z' ≤ 1 := by unfold z z'; exact_mod_cast hCap.2
  have hz : 0 ≤ z := (Rat.cast_nonneg (K := ℝ)).mpr (div_nonneg ((baseSliceValue i col).nonneg L) hm.le)
  have hz' : 0 ≤ z' := (Rat.cast_nonneg (K := ℝ)).mpr (div_nonneg ((baseSliceValue i col).nonneg (H \ L)) hm.le)
  have hs : z ≤ s := by
    have h := baseSliceValue_le_card i col L
    rw [inter_eq_left.mpr hL] at h
    exact (Rat.cast_le (K := ℝ)).mpr (div_le_div_of_nonneg_right h hm.le)
  have hMissing : e-delta ≤ s := by
    have hCard := card_sdiff_add_card_inter E L
    have hSub := card_le_card (inter_subset_right : E ∩ L ⊆ L)
    have h' : E.card ≤ (E \ L).card+L.card := by omega
    have h := div_le_div_of_nonneg_right (show (E.card:ℚ) ≤ ((E \ L).card:ℚ)+L.card by exact_mod_cast h') hm.le
    rw [add_div] at h
    change (sliceMass i col E:ℚ) ≤ sliceMass i col (E \ L)+sliceMass i col L at h
    have h'' : e ≤ delta+s := by unfold e delta s; exact_mod_cast h
    linarith only [h'']
  have hParts : (sliceMass i col (H \ L):ℝ) = 1-s := by
    have hCard := card_sdiff_of_subset hL
    have hLcard := card_le_card hL
    have h : sliceMass i col (H \ L) = 1-sliceMass i col L := by
      unfold sliceMass
      rw [hCard,Nat.cast_sub hLcard,sub_div,div_self hm.ne']
    unfold s
    exact_mod_cast h
  dsimp only at hCover hRoom
  rw [hParts] at hCover
  change 1-s-z' ≤ R*cappedRebate b w-R*comp+envelopeErr at hCover
  have hBasic : 0 ≤ s-z+R*delta-R*cappedRebate b e := by
    have h := (Rat.cast_le (K := ℝ)).mpr (base_grant_le_rebate hE hL)
    simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul] at h
    rw [hC] at h
    change z ≤ s-R*cappedRebate b e+R*delta at h
    linarith only [h]
  have hκ : 0 ≤ e-cappedRebate b e := by
    have hb := cappedRebate_le_tangent b e
    have h := mul_nonneg ((Rat.cast_nonneg (K := ℝ)).mpr he) (sq_nonneg (1-b))
    nlinarith only [hb,h]
  have hSep : overlap+sale ≤ delta+comp := by
    unfold overlap sale delta comp
    exact_mod_cast complementary_intersection_charge (i := i) (col := col) B E L
  have hR : 0 < R := (Rat.cast_pos (K := ℝ)).mpr (SubadditiveProphet.Schedule.lam_pos hk i)
  have hR' : R ≤ 1 := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (SubadditiveProphet.Schedule.lam_mem i).2
  have hD' : R*(b^2*(3-2*b)) ≤ D+fullErr := by
    simpa only [R,b,D,Schedule.plateau,Rat.cast_pow,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] using hD
  have h := complementary_grant_saving hR hR' ((Rat.cast_nonneg (K := ℝ)).mpr he)
    hz hz' hs hCap' hSum hD' hMissing hCover hSep hBasic hκ hRoom
  have hLoss := (baseSliceValue i col).proportional_loss H L
  rw [inter_eq_left.mpr hL] at hLoss
  change (baseSliceValue i col).value L - (sliceValue i col).value L = _ at hLoss
  have hShare : (baseSliceValue i col).value L / ((baseSliceValue i col).value L + (baseSliceValue i col).value (H \ L)) =
      normalizedBase i col L/(normalizedBase i col L+normalizedBase i col (H \ L)) := by
    unfold normalizedBase
    rw [← add_div,div_div_div_cancel_right₀ hm.ne']
  let C := normalizedBase i col (H \ L)
  let V := normalizedBase i col L
  have hVal : V-(sliceValue i col).value L/(H.card:ℚ) =
      V/(V+C)*(V+C-normalizedBase i col H) := by
    calc
      _ = ((baseSliceValue i col).value L-(sliceValue i col).value L)/(H.card:ℚ) := by
        unfold V normalizedBase
        rw [sub_div]
      _ = _ := by
        rw [hLoss,mul_div_assoc,hShare]
        congr 1
        unfold V C normalizedBase
        ring
  have hValR := congrArg (fun a : ℚ => (a:ℝ)) hVal
  push_cast at hValR
  simp only [complementaryGain,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_mul,hC]
  change _ ≤ s-((sliceValue i col).value L:ℝ)/(H.card:ℝ)+R*delta-R*cappedRebate b e+_
  have hDnorm : (normalizedBase i col H:ℝ) = 1-D := by unfold D; ring
  rw [hDnorm] at hValR
  change z-((sliceValue i col).value L:ℝ)/(H.card:ℝ) = z/(z+z')*(z+z'-(1-D)) at hValR
  linarith only [h,hValR]

/-- Convert a slice saving into the normalized inventory charge. -/
theorem slot_credit_with_complementary_gain (hk : 0 < k) (R : SalesRecord k q)
    (hR : R.regularFor 4) (P : SelectedPieces R) (i : Fin k) :
    (sliceValue i (R.witness i)).value (R.sold i) / Fintype.card (Good k q) ≤
      Construction.inventoryMass (R.sold i) - effectiveRebate i (R.witness i) (P.piece i)/(k:ℚ) +
        Construction.inventoryMass (P.chargeAt i) + SelectedPieces.slotError k -
        complementaryGain i (R.witness i) (P.piece i) (R.sold i)/(k:ℚ) := by
  let col := R.witness i
  let m : ℚ := (slice col i).card
  let M : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hM : 0 < M := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk)
  have hratio : m/M = 1/k := Construction.slice_inventoryMass i col
  have hnorm (t : ℚ) : (t/m)/(k:ℚ) = t/M := by
    convert congrArg (fun x : ℚ => (t/m)*x) hratio.symm using 1
    · ring
    · field_simp [hm.ne',hM.ne']
  have hcharge := P.mass_charged_slot hR i
  change (sliceValue i col).value (R.sold i)/M ≤
    (R.sold i).card/M-effectiveRebate i col (P.piece i)/(k:ℚ)+
      Construction.inventoryMass (P.chargeAt i)+SelectedPieces.slotError k-
      ((R.sold i).card/m-(sliceValue i col).value (R.sold i)/m+
        SubadditiveProphet.Schedule.lam i*((P.piece i \ R.sold i).card/m)-
        effectiveRebate i col (P.piece i))/(k:ℚ)
  simp only [sub_div,add_div,mul_div_assoc,hnorm]
  unfold Construction.inventoryMass at hcharge ⊢
  nlinarith only [hcharge]

end
end SubadditiveProphet.Refined
