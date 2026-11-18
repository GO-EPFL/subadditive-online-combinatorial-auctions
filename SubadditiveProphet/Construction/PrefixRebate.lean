import SubadditiveProphet.Construction.RivalMass
import SubadditiveProphet.Construction.RivalRebate

namespace SubadditiveProphet.Construction
open Finset CommonPartition
noncomputable section

/-- Same-date coincidences of the two paths strictly before the current date,
normalized by the total number of dates. -/
def priorCoincidenceFraction {k q : ℕ} (own r : Path k q) (i : Fin k) : ℚ :=
  (pairCoincidenceCount own r (Iio i):ℚ)/k

/-- The regular one-rival rebate includes the old quadratic premium
multiplied by the fraction of prior coincidences. The explicit error is
uniform in the choice of the two paths and the date. -/
theorem oneRival_prefix_rebate_lower {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : SalesRecord k q) (r : Path k q) (i : Fin k) (hcol : r i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.one r) B) :
    Schedule.z i+Schedule.j i+Schedule.premium i*priorCoincidenceFraction R.witness r i -
        Schedule.lam i*(12/(k:ℚ)) ≤
      effectiveInventoryRebate i (R.witness i) B := by
  classical
  let n := pairCoincidenceCount R.witness r (Iio i)
  let l := priorCoincidenceFraction R.witness r i
  let m := sliceMass i (R.witness i) B
  let target := Schedule.a i*(1+l)
  let ε : ℚ := 12/(k:ℚ)
  have hni : n ≤ i.val := by
    dsimp [n, pairCoincidenceCount]
    exact (card_filter_le _ _).trans_eq (Fin.card_Iio _)
  have hkq : (1:ℚ) < k := by exact_mod_cast hk
  have hL0 : 0 ≤ l := by dsimp [l,priorCoincidenceFraction]; positivity
  have hL1 : l ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℚ)<k)).mpr
    exact_mod_cast hni.trans i.isLt.le
  have hw := Schedule.w_pos hk
  have hInv : 1+1/(k:ℚ) ≤ 1/Schedule.w k := by
    apply (le_div_iff₀ hw).mpr
    unfold Schedule.w
    calc
      _ = 1-(1/(k:ℚ))^2 := by ring
      _ ≤ _ := by linarith only [sq_nonneg (1/(k:ℚ))]
  have hPow : 1+l ≤ (1/Schedule.w k)^n := by
    have h := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/(k:ℚ) by
      linarith [show (0:ℚ) ≤ 1/(k:ℚ) by positivity]) n
    have he : 1+l = 1+(n:ℚ)*(1/(k:ℚ)) := by
      unfold l priorCoincidenceFraction n
      ring
    rw [he]
    exact h.trans (pow_le_pow_left₀ (by positivity) hInv n)
  have hAff : Schedule.a i = (Schedule.w k)^(k+i.val-n)*(Schedule.w k)^n := by
    unfold Schedule.a Schedule.r Schedule.u
    rw [← pow_add,← pow_add,Nat.sub_add_cancel (by omega)]
  have ht0 : Schedule.a i ≤ target :=
    le_mul_of_one_le_right (Schedule.a_pos hk i).le (by linarith)
  have ht : target ≤ (Schedule.w k)^(k+i.val-n) := by
    calc
      _ ≤ Schedule.a i*(1/Schedule.w k)^n :=
        mul_le_mul_of_nonneg_left hPow (Schedule.a_pos hk i).le
      _ = _ := by
        rw [hAff,div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hw.ne'),one_pow,mul_one]
  have hm : target-ε ≤ m := by
    have h := (abs_le.mp (oneRival_mass_approx R r i hcol B hB)).1
    change -ε ≤ m - (Schedule.w k)^(k+i.val-n) at h
    linarith only [h,ht]
  have hMono := Schedule.rebate_ge_old_chord_sub_error hk hr hT i ht0
    (show 0 ≤ ε by dsimp [ε]; positivity) hm
  have hc := Schedule.c_pos hk
  have hc1 : Schedule.c k ≤ 1 := by
    unfold Schedule.c Schedule.r
    linarith [pow_nonneg hw.le k]
  have hq₀ : 0 ≤ Schedule.a i := (Schedule.a_pos hk i).le
  have hV : min target (Schedule.A i)-Schedule.a i = Schedule.a i * min l (Schedule.c k) := by
    rcases le_total l (Schedule.c k) with h | h
    · have htarget : target ≤ Schedule.A i := by
        unfold target Schedule.A
        rw [mul_comm (1+Schedule.c k)]
        exact mul_le_mul_of_nonneg_left (by linarith) hq₀
      rw [min_eq_left htarget,min_eq_left h]
      dsimp [target]
      ring
    · have htarget : Schedule.A i ≤ target := by
        unfold target Schedule.A
        rw [mul_comm (1+Schedule.c k)]
        exact mul_le_mul_of_nonneg_left (by linarith) hq₀
      rw [min_eq_right htarget,min_eq_right h]
      unfold Schedule.A
      ring
  have hSmall : Schedule.c k*l ≤ min l (Schedule.c k) :=
    le_min (mul_le_of_le_one_left hL0 hc1) (mul_le_of_le_one_right hc.le hL1)
  have hL := (Schedule.lam_pos hk i).le
  have hSlope : Schedule.lam i*Schedule.a i ≤ Schedule.oldRebateSlope i := by
    have hy := (Schedule.normalizedBump_bounds hk hr hT i).1
    exact le_mul_of_one_le_right (mul_nonneg hL hq₀) (by linarith)
  have hb : Schedule.premium i*l ≤ Schedule.oldRebateSlope i*(min target (Schedule.A i)-Schedule.a i) := by
    rw [hV]
    calc
      _ = (Schedule.lam i*Schedule.a i)*(Schedule.a i*(Schedule.c k*l)) := by
        unfold Schedule.premium
        ring
      _ ≤ (Schedule.lam i*Schedule.a i)*(Schedule.a i*min l (Schedule.c k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSmall hq₀) (mul_nonneg hL hq₀)
      _ ≤ _ := mul_le_mul_of_nonneg_right hSlope
        (mul_nonneg hq₀ (le_min hL0 hc.le))
  have hs : B ⊆ slice (R.witness i) i := fun x hx => mem_slice.mpr ((hB x).mp hx).1
  have hm0 : 0 ≤ m := by dsimp [m,sliceMass]; positivity
  have hm1 : m ≤ 1 := by
    have hd : (0:ℚ) < (slice (R.witness i) i).card := Nat.cast_pos.mpr <|
      card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩
    exact (div_le_one hd).mpr (Nat.cast_le.mpr (card_le_card hs))
  have hfloor := Schedule.rebate_price_floor hk hr hT i hm0 hm1
  have hClip : Schedule.rebate i m ≤ Schedule.lam i*m := by
    rw [mul_comm (Schedule.lam i) m]
    exact (div_le_iff₀ (Schedule.lam_pos hk i)).mp
      (show Schedule.rebate i m / Schedule.lam i ≤ m by linarith)
  change Schedule.z i+Schedule.j i+Schedule.premium i*l-Schedule.lam i*ε ≤
    min (Schedule.rebate i m) (Schedule.lam i*m)
  rw [min_eq_left hClip]
  linarith only [hMono,hb]


/-- Earlier coincidences with the two rivals can only increase the nominal
two-rival union mass once the common prefix coincidences are fixed. -/
theorem twoRival_nominal_lower {k q : ℕ} (hk : 1 < k)
    (own r s : Path k q) (i : Fin k) :
    let shared := tripleCoincidenceCount own r s (Iio i)
    let σ := pairCoincidenceCount r s univ
    (Schedule.w k)^(k+i.val-shared)*(2-(Schedule.w k)^(k-σ)) ≤
      (Schedule.w k)^(prefixOneRivalCount own r i) +
      (Schedule.w k)^(prefixOneRivalCount own s i) -
      (Schedule.w k)^(prefixTwoRivalCount own r s i) := by
  dsimp only
  let n := k+i.val
  let c₁ := pairCoincidenceCount own r (Iio i)
  let c₂ := pairCoincidenceCount own s (Iio i)
  let c₀ := tripleCoincidenceCount own r s (Iio i)
  let σ := pairCoincidenceCount r s univ
  let δ := k-σ
  let W := Schedule.w k
  change W^(n-c₀)*(2-W^δ) ≤ _
  have hw : 0 ≤ W := (Schedule.w_pos hk).le
  have hw' : W ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have hc₁ : c₁ ≤ i.val := (card_filter_le _ _).trans_eq (Fin.card_Iio _)
  have hc₂ : c₂ ≤ i.val := (card_filter_le _ _).trans_eq (Fin.card_Iio _)
  have hc₀₁ : c₀ ≤ c₁ := priorTriple_le_leftPair own r s i
  have hc₀₂ : c₀ ≤ c₂ := priorTriple_le_rightPair own r s i
  have hσ : σ ≤ k := (card_filter_le _ _).trans_eq (by simp)
  have hσ₂ : σ+c₂ ≤ k+c₀ := totalRival_and_prefixPair_le own r s i
  have hcount := prefixTwoRivalCount_eq own r s i
  change prefixTwoRivalCount own r s i + c₁ + c₂ + σ = _ + c₀ at hcount
  have ht : prefixTwoRivalCount own r s i = (n-c₁)+(δ-(c₂-c₀)) := by
    dsimp [n,δ]
    omega
  have h₁ : W^(n-c₀) ≤ W^(n-c₁) :=
    pow_le_pow_of_le_one hw hw' (Nat.sub_le_sub_left hc₀₁ _)
  have h₂ : W^(n-c₀) ≤ W^(n-c₂) :=
    pow_le_pow_of_le_one hw hw' (Nat.sub_le_sub_left hc₀₂ _)
  have ha : W^(n-c₀)*W^(δ-(c₂-c₀)) = W^(n-c₂)*W^δ := by
    rw [← pow_add,← pow_add]
    congr 1
    dsimp [n,δ]
    omega
  have hp : 0 ≤ 1-W^δ := sub_nonneg.mpr (pow_le_one₀ hw hw')
  have hq : 0 ≤ 1-W^(δ-(c₂-c₀)) := sub_nonneg.mpr (pow_le_one₀ hw hw')
  rw [prefixOneRivalCount_eq,prefixOneRivalCount_eq,ht,pow_add]
  change W^(n-c₀)*(2-W^δ) ≤ W^(n-c₁)+W^(n-c₂)-W^(n-c₁)*W^(δ-(c₂-c₀))
  calc
    _ = W^(n-c₀)+W^(n-c₀)*(1-W^δ) := by ring
    _ ≤ W^(n-c₀)+W^(n-c₂)*(1-W^δ) := add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ hp)
    _ = W^(n-c₀)*(1-W^(δ-(c₂-c₀)))+W^(n-c₂) := by linarith only [ha]
    _ ≤ W^(n-c₁)*(1-W^(δ-(c₂-c₀)))+W^(n-c₂) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ hq) le_rfl
    _ = _ := by ring

/-- Lower bound on an actual two-rival piece using the prior unanimous
overlap and the total rival-pair overlap. -/
theorem twoRival_mass_lower_from_priorTriple {k q : ℕ} (hk : 1 < k)
    (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (hr : r i ≠ R.witness i) (hs : s i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.two r s) B) :
    (Schedule.w k)^(k+i.val-tripleCoincidenceCount R.witness r s (Iio i)) *
      (2-(Schedule.w k)^(k-pairCoincidenceCount r s univ)) - 36/(k:ℚ) ≤
      sliceMass i (R.witness i) B := by
  have h := twoRival_nominal_lower hk R.witness r s i
  have hm := (abs_le.mp (twoRival_mass_approx R r s i hr hs B hB)).1
  linarith only [h,hm]


/-- At the supported stages the effective rebate on an actual subbundle of
the slice equals the scheduled rebate. -/
theorem effectiveInventoryRebate_eq_schedule {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (i : Fin k) (col : Column k q) (B : Finset (Good k q)) (hB : B ⊆ slice col i) :
    effectiveInventoryRebate i col B = Schedule.rebate i (sliceMass i col B) := by
  let m := sliceMass i col B
  have hm0 : 0 ≤ m := by
    dsimp [m,sliceMass]
    positivity
  have hm1 : m ≤ 1 := by
    have hd : (0:ℚ) < (slice col i).card := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
    exact (div_le_one hd).mpr (Nat.cast_le.mpr (card_le_card hB))
  have h := Schedule.rebate_price_floor hk hr hT i hm0 hm1
  have hclip : Schedule.rebate i m ≤ Schedule.lam i*m := by
    rw [mul_comm (Schedule.lam i) m]
    exact (div_le_iff₀ (Schedule.lam_pos hk i)).mp
      (show Schedule.rebate i m / Schedule.lam i ≤ m by linarith)
  exact min_eq_left hclip

/-- Retain the old chord at the exact nominal lower mass with prior
unanimous overlaps. This includes the enhanced slope from the smooth bump
and accommodates the finite probability error. -/
theorem twoRival_stage_rebate_priorTriple_lower {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (hcol₁ : r i ≠ R.witness i) (hcol₂ : s i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.two r s) B) :
    let target := (Schedule.w k)^(k+i.val-tripleCoincidenceCount R.witness r s (Iio i)) *
      (2-(Schedule.w k)^(k-pairCoincidenceCount r s univ))
    Schedule.z i + Schedule.j i + Schedule.oldRebateSlope i * (min target (Schedule.A i)-Schedule.a i) -
      36/(k:ℚ) ≤ effectiveInventoryRebate i (R.witness i) B := by
  dsimp only
  let W := Schedule.w k
  let δ := k-pairCoincidenceCount r s univ
  let n := k+i.val-tripleCoincidenceCount R.witness r s (Iio i)
  let target := W^n*(2-W^δ)
  let err : ℚ := 36/k
  have hw : 0 ≤ W := (Schedule.w_pos hk).le
  have hw' : W ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have h1 : W^δ ≤ 1 := pow_le_one₀ hw hw'
  have ha : Schedule.a i ≤ W^n := by
    unfold Schedule.a Schedule.r Schedule.u
    rw [← pow_add]
    exact pow_le_pow_of_le_one hw hw' (Nat.sub_le _ _)
  have hlow : Schedule.a i ≤ target :=
    ha.trans (le_mul_of_one_le_right (pow_nonneg hw _) (by linarith))
  have hm : target-err ≤ sliceMass i (R.witness i) B :=
    twoRival_mass_lower_from_priorTriple hk R r s i hcol₁ hcol₂ B hB
  have he : 0 ≤ err := by dsimp [err]; positivity
  have h := Schedule.rebate_ge_old_chord_sub_error hk hr hT i hlow he hm
  have herr := mul_le_of_le_one_left he (Schedule.lam_mem i).2
  rw [effectiveInventoryRebate_eq_schedule hk hr hT i (R.witness i) B
    (fun x hx => mem_slice.mpr ((hB x).mp hx).1)]
  change Schedule.z i+Schedule.j i+Schedule.oldRebateSlope i*(min target (Schedule.A i)-Schedule.a i)-err ≤ _
  linarith only [h,herr]

/-- Stage rebate for an eligible pair of rivals when only their total
overlap is used. Own-prefix coincidences are left as additional slack. -/
theorem twoRival_stage_rebate_lower {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (hcol₁ : r i ≠ R.witness i) (hcol₂ : s i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.two r s) B) :
    Schedule.z i + Schedule.j i + Schedule.lam i*(Schedule.a i)^2 *
      (1-(Schedule.w k)^(k-pairCoincidenceCount r s univ)) - 36/(k:ℚ) ≤
        effectiveInventoryRebate i (R.witness i) B := by
  let W := Schedule.w k
  let δ := k-pairCoincidenceCount r s univ
  let n := k+i.val-tripleCoincidenceCount R.witness r s (Iio i)
  let fullTarget := W^n*(2-W^δ)
  let target := Schedule.a i*(2-W^δ)
  have hw : 0 ≤ W := (Schedule.w_pos hk).le
  have hw' : W ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have h1 : W^δ ≤ 1 := pow_le_one₀ hw hw'
  have hlow : Schedule.a i ≤ target :=
    le_mul_of_one_le_right (Schedule.a_pos hk i).le (by linarith)
  have hR : Schedule.r k ≤ W^δ :=
    pow_le_pow_of_le_one hw hw' (Nat.sub_le _ _)
  have hA : target ≤ Schedule.A i := by
    dsimp [target,Schedule.A,Schedule.c]
    rw [mul_comm (1+(1-Schedule.r k))]
    exact mul_le_mul_of_nonneg_left (by linarith only [hR]) (Schedule.a_pos hk i).le
  have ha : Schedule.a i ≤ W^n := by
    unfold Schedule.a Schedule.r Schedule.u
    rw [← pow_add]
    exact pow_le_pow_of_le_one hw hw' (Nat.sub_le _ _)
  have ht : target ≤ fullTarget := mul_le_mul_of_nonneg_right ha (by linarith)
  have hMin : target ≤ min fullTarget (Schedule.A i) := le_min ht hA
  have hy := (Schedule.normalizedBump_bounds hk hr hT i).1
  have hL := (Schedule.lam_pos hk i).le
  have hSlope : Schedule.lam i*Schedule.a i ≤ Schedule.oldRebateSlope i :=
    le_mul_of_one_le_right (mul_nonneg hL (Schedule.a_pos hk i).le) (by linarith)
  have hbonus :
      Schedule.lam i*(Schedule.a i)^2*(1-W^δ) ≤
        Schedule.oldRebateSlope i*(min fullTarget (Schedule.A i)-Schedule.a i) := by
    calc
      _ = (Schedule.lam i*Schedule.a i)*(target-Schedule.a i) := by dsimp [target]; ring
      _ ≤ (Schedule.oldRebateSlope i)*(target-Schedule.a i) :=
        mul_le_mul_of_nonneg_right hSlope (sub_nonneg.mpr hlow)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hMin _) ((mul_nonneg hL (Schedule.a_pos hk i).le).trans hSlope)
  have h := twoRival_stage_rebate_priorTriple_lower hk hr hT R r s i hcol₁ hcol₂ B hB
  change Schedule.z i+Schedule.j i+Schedule.oldRebateSlope i*(min fullTarget (Schedule.A i)-Schedule.a i) -
    36/(k:ℚ) ≤ _ at h
  linarith only [hbonus,h]

end
end SubadditiveProphet.Construction
