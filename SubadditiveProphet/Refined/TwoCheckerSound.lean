import SubadditiveProphet.Refined.TwoChecker

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval Finset

theorem cornerProductUpper_sound {lo hi c : ℚ} {t : ℝ}
    (hlo : (lo : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ)) :
    (c : ℝ)*t ≤ (cornerProductUpper lo hi c : ℝ) := by
  unfold cornerProductUpper
  refine le_trans (b := ((max (c*lo) (c*hi):ℚ):ℝ)) ?_ ((Rat.cast_le (K := ℝ)).mpr (le_upperGrid _))
  push_cast
  rcases le_total 0 (c : ℝ) with h | h
  · exact (mul_le_mul_of_nonneg_left hhi h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hlo h).trans (le_max_left _ _)

private theorem max_getD_ge {xs : List ℚ} {v : ℚ} (hv : v ∈ xs) : v ≤ xs.max?.getD 0 := by
  cases h : xs.max? with
  | none => simp [List.max?_eq_none_iff.mp h] at hv
  | some highest => exact (List.max?_eq_some_iff.mp h).2 _ hv

theorem averageUpper_sound {ι : Type} (s : Finset ι) (v : ι → ℚ)
    {n : ℕ} (hn : 0 < n) {mass : ℝ} {floor t : ℚ}
    (hfloor0 : 0 ≤ floor) (hfloor : (floor : ℝ) ≤ mass)
    {μ : ι → ℝ} (hμ : ∀ i ∈ s, 0 ≤ μ i ∧ μ i ≤ 1/(n:ℝ))
    (hmass : ∑ i ∈ s, μ i = mass) :
    ∑ i ∈ s, (v i : ℝ)*μ i ≤ (averageUpper n floor t (s.toList.map v) : ℝ)*mass := by
  unfold averageUpper
  split_ifs with h
  · apply weighted_sum_le_of_uniform s (fun i hi => (hμ i hi).1) _ hmass
    intro i hi
    exact_mod_cast max_getD_ge (List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩)
  · let partialSum := ∑ i ∈ s, max 0 (v i - t)
    let width : ℝ := 1/(n:ℝ)
    let A : ℝ := (upperGrid (t + partialSum / n / floor) : ℝ)
    have hf : 0 < floor := lt_of_le_of_ne hfloor0 (Ne.symm h)
    have hnq : (0:ℚ) < n := by exact_mod_cast hn
    have hN : (0:ℝ) < n := by exact_mod_cast hn
    have hFr : (0:ℝ) < floor := by exact_mod_cast hf
    have hSum : 0 ≤ partialSum := sum_nonneg fun _ _ => le_max_left _ _
    have hSumEq : ((s.toList.map v).map (fun x => max 0 (x-t))).sum = partialSum := by
      simp [partialSum, List.map_map, Function.comp_def, sum_map_toList]
    change _ ≤ (upperGrid (t + (List.map (fun x => max 0 (x-t)) (s.toList.map v)).sum/n/floor) : ℝ)*mass
    rw [hSumEq]
    change _ ≤ A*mass
    have hUp : (t:ℝ) + (partialSum:ℝ)/(n:ℝ)/(floor:ℝ) ≤ A := by
      have hh := (Rat.cast_le (K := ℝ)).mpr (le_upperGrid (t + partialSum/n/floor))
      push_cast at hh
      exact hh
    have htA : (t:ℝ) ≤ A := by
      apply le_trans _ hUp
      exact le_add_of_nonneg_right (div_nonneg (div_nonneg (by exact_mod_cast hSum) hN.le) hFr.le)
    refine weighted_sum_le_of_threshold s hμ hmass hfloor htA ?_
    have hfSum : (partialSum:ℝ) = ∑ i ∈ s, max 0 ((v i:ℝ) - t) := by
      unfold partialSum
      push_cast
      rfl
    rw [← hfSum, one_div_mul_eq_div]
    apply (div_le_iff₀ hFr).mp
    linarith only [hUp]

theorem passesWith_sound {n bins R te tz e z earlyIntegral earlyLoss lateLoss}
    (hcheck : passesWith n bins R te tz = true) (he : R.x.Contains e) (hz : R.y.Contains z)
    (hloss : -excess e z earlyIntegral earlyLoss lateLoss ≤
      ((boxLossCoeffs n bins R te tz).1 : ℝ) * e + ((boxLossCoeffs n bins R te tz).2 : ℝ)*z) :
    (if e+z ≤ 1/16 then (e+z)/500 else complementaryCredit) ≤
      excess e z earlyIntegral earlyLoss lateLoss := by
  let ce := (boxLossCoeffs n bins R te tz).1
  let cz := (boxLossCoeffs n bins R te tz).2
  have hbox := add_le_add he.2 hz.2
  have hlarge : (1/16:ℝ)/500 ≤ complementaryCredit := by norm_num [complementaryCredit]
  unfold passesWith at hcheck
  change (if R.x.hi + R.y.hi ≤ 1/16 then decide
      (cornerProductUpper R.x.lo R.x.hi (ce+1/500) + cornerProductUpper R.y.lo R.y.hi (cz+1/500) ≤ 0)
    else decide (cornerProductUpper R.x.lo R.x.hi ce + cornerProductUpper R.y.lo R.y.hi cz ≤
      -(31/100000))) = true at hcheck
  change -excess e z earlyIntegral earlyLoss lateLoss ≤ (ce:ℝ)*e+(cz:ℝ)*z at hloss
  split_ifs at hcheck with h
  · have hsmall : e+z ≤ (1:ℝ)/16 := by
      apply hbox.trans
      have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      exact hh
    rw [if_pos hsmall]
    have ha := cornerProductUpper_sound (c := ce+1/500) he.1 he.2
    have hb := cornerProductUpper_sound (c := cz+1/500) hz.1 hz.2
    have hc := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hcheck)
    push_cast at ha hb hc
    linarith only [ha,hb,hc,hloss]
  · have ha := cornerProductUpper_sound (c := ce) he.1 he.2
    have hb := cornerProductUpper_sound (c := cz) hz.1 hz.2
    have hc := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hcheck)
    push_cast at hc
    have hd : complementaryCredit ≤ excess e z earlyIntegral earlyLoss lateLoss := by
      unfold complementaryCredit
      linarith only [ha,hb,hc,hloss]
    split_ifs with hsmall
    · exact ((div_le_div_of_nonneg_right hsmall (by norm_num : (0:ℝ) ≤ 500)).trans hlarge).trans hd
    · exact hd

end SubadditiveProphet.Refined.TwoBaseline

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval Finset

private theorem lowerGrid_nonneg {v : ℚ} (hv : 0 ≤ v) : 0 ≤ lowerGrid v := by
  unfold lowerGrid
  exact div_nonneg
    (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hv (by norm_num [scale])))
    (by norm_num [scale])

/-- The numerical coefficient test uses a Taylor lower bound for the overlap
gain and the lower end of the exponential interval for the synchronous return
term. The remaining inputs are the justified step-function loss bounds. -/
theorem boxLossCoeffs_sound {n : ℕ} {bins : List Bin} {R : Rectangle} {te tz : ℚ} {e z earlyIntegral earlyLoss lateLoss : ℝ}
    (hLowE : 0 ≤ R.x.lo) (hLowZ : 0 ≤ R.y.lo)
    (hHighE : R.x.hi ≤ 5/16)
    (he : R.x.Contains e) (hz : R.y.Contains z)
    (hEarlyInt : earlyIntegral ≤ (upperGrid (((bins.filter Bin.early).map Bin.X0hi).sum / n):ℝ))
    (hEarly : earlyLoss ≤ ((averageUpper n R.x.lo te
      (((losses n R.x.lo (R.x.hi + R.y.hi)
        (upperGrid (rInterval.hi^2 * (Box.dyadicExpPoint (R.x.hi + R.y.hi)).hi)) bins).1.filter Prod.fst).map
          Prod.snd)) : ℝ)*e)
    (hLate : lateLoss ≤ ((averageUpper n R.y.lo tz
      (((losses n R.x.lo (R.x.hi + R.y.hi)
        (upperGrid (rInterval.hi^2 * (Box.dyadicExpPoint (R.x.hi + R.y.hi)).hi)) bins).1.filter
          (fun p => !p.1)).map Prod.snd)) : ℝ)*z) :
    -excess e z earlyIntegral earlyLoss lateLoss ≤
      ((boxLossCoeffs n bins R te tz).1:ℝ)*e + ((boxLossCoeffs n bins R te tz).2:ℝ)*z := by
  let xLo := R.x.lo + R.y.lo
  let xHi := R.x.hi + R.y.hi
  let ep := Box.dyadicExpPoint xLo
  let f := lowerGrid (rInterval.lo^2 * ep.lo)
  let fHi := upperGrid (rInterval.hi^2 * (Box.dyadicExpPoint xHi).hi)
  let Z := upperGrid (((bins.filter Bin.early).map Bin.X0hi).sum / n)
  let q := expSlopeLower 12 xLo
  let φ := lowerGrid (rInterval.lo^2*(1-(5/16)^2)*q)
  have hxLo : (0:ℚ) ≤ xLo := add_nonneg hLowE hLowZ
  have hrLo0 : 0 ≤ rInterval.lo := by decide +kernel
  have hR := rInterval_sound
  have hR2 := pow_le_pow_left₀ (by exact_mod_cast hrLo0 : (0:ℝ) ≤ rInterval.lo) hR.1 2
  have he0 : 0 ≤ e := (by exact_mod_cast hLowE : (0:ℝ) ≤ R.x.lo).trans he.1
  have hz0 : 0 ≤ z := (by exact_mod_cast hLowZ : (0:ℝ) ≤ R.y.lo).trans hz.1
  have hEhi : (R.x.hi : ℝ) ≤ window := by
    have h := (Rat.cast_le (K := ℝ)).mpr hHighE
    simpa [window] using h
  have hx : (xLo:ℝ) ≤ e+z := by dsimp [xLo]; push_cast; exact add_le_add he.1 hz.1
  have hTail := Real.exp_le_exp.mpr hx
  have hEl : (ep.lo : ℝ) ≤ Real.exp (e+z) := (Box.dyadicExpPoint_contains _).1.trans hTail
  have hφ0 : (0:ℚ) ≤ q := expSlopeLower_nonneg 12 hxLo
  have hExp := mul_expSlopeLower_le hxLo hx 12
  have hw : 0 ≤ window ∧ window ≤ 1 := by norm_num [window]
  have hw' : (0:ℝ) ≤ 1-window^2 := by nlinarith [hw.1,hw.2]
  have hHit : (f:ℝ) ≤ r^2*Real.exp (e+z) := by
    have hF : (f:ℝ) ≤ (rInterval.lo:ℝ)^2*(ep.lo:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr (lowerGrid_le (rInterval.lo^2*ep.lo))
      push_cast at h
      exact h
    rcases le_total 0 (ep.lo:ℝ) with hlo | hlo
    · exact hF.trans (mul_le_mul hR2 hEl hlo (sq_nonneg _))
    · exact hF.trans ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlo).trans
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  have hRaw : (φ:ℝ) ≤ r^2*(1-window^2)*(q:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (lowerGrid_le (rInterval.lo^2*(1-(5/16)^2)*q))
    push_cast at hh
    apply hh.trans
    rw [show (5:ℝ)/16 = window by rfl]
    apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hφ0)
    exact mul_le_mul_of_nonneg_right hR2 hw'
  have hBase : (φ:ℝ)*(e+z) ≤ r^2*(1-window^2)*(Real.exp (e+z)-1) := by
    have h₁ := mul_le_mul_of_nonneg_right hRaw (add_nonneg he0 hz0)
    have h₂ := mul_le_mul_of_nonneg_left hExp (mul_nonneg (sq_nonneg r) hw')
    nlinarith only [h₁,h₂]
  have hMargin : 0 ≤ 2*window-(R.x.hi:ℝ) := by linarith only [hw.1,hEhi]
  have hMargin' : 2*window-(R.x.hi:ℝ) ≤ 2*window-e := sub_le_sub_left he.2 _
  have hProd := (mul_le_mul_of_nonneg_right hHit hMargin).trans
    (mul_le_mul_of_nonneg_left hMargin' (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  have hProd' := mul_le_mul_of_nonneg_right hProd he0
  have hInt := mul_le_mul_of_nonneg_left hEarlyInt he0
  unfold excess
  dsimp [boxLossCoeffs, xLo, xHi, ep, f, fHi, Z, q, φ] at hBase hProd' hInt ⊢
  push_cast at hBase hProd' hInt ⊢
  norm_num [window] at hProd' hBase ⊢
  nlinarith only [hBase,hProd',hInt,hEarly,hLate]

end SubadditiveProphet.Refined.TwoBaseline

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval

theorem binRate_feasible {B : Bin} {xHi x : ℚ} (hx0 : 0 ≤ x) (hx : x ≤ xHi)
    (hs : 0 ≤ B.slopeLo) (hr : 0 ≤ B.roomLo) :
    0 ≤ binRate xHi B ∧ binRate xHi B ≤ B.slopeLo ∧ binRate xHi B*x ≤ B.roomLo := by
  unfold binRate
  split_ifs with hz
  · have hx' : x = 0 := le_antisymm (hx.trans (le_of_eq hz)) hx0
    exact ⟨hs,le_rfl,by simpa [hx'] using hr⟩
  · have hxp : 0 < xHi := lt_of_le_of_ne (hx0.trans hx) (Ne.symm hz)
    have hL : 0 ≤ lowerGrid (B.roomLo/xHi) := lowerGrid_nonneg (div_nonneg hr hxp.le)
    have hUp : min B.slopeLo (lowerGrid (B.roomLo/xHi)) ≤ B.roomLo/xHi :=
      (min_le_right _ _).trans (lowerGrid_le _)
    exact ⟨le_min hs hL,min_le_left _ _,
      (mul_le_mul_of_nonneg_left hx (le_min hs hL)).trans ((le_div_iff₀ hxp).mp hUp)⟩

theorem binLossHi_sound {B : Bin} {elo xHi hitHi tailLo : ℚ}
    {X X0 e x f tail : ℝ}
    (hX : X ≤ (B.Xhi : ℝ)) (hXlo : (B.X0lo : ℝ) ≤ X0)
    (he : (elo : ℝ) ≤ e) (he0 : 0 ≤ elo) (hX0 : 0 ≤ X0)
    (hq : 0 ≤ binRate xHi B) (hx : x ≤ (xHi : ℝ))
    (hf : f ≤ (hitHi : ℝ)) (ht : (tailLo : ℝ) ≤ tail) :
    2*(X - (if B.early then e*X0 else 0)) - 2*tail -
        max (-2*(binRate xHi B : ℝ)*x) (2*X0-f) ≤ (binLossHi elo xHi hitHi tailLo B : ℝ) := by
  unfold binLossHi
  dsimp only
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).mpr (le_upperGrid _))
  push_cast
  have hqR : (0:ℝ) ≤ (binRate xHi B : ℝ) := by exact_mod_cast hq
  simpa only [apply_ite, Rat.cast_mul, Rat.cast_zero] using
    loss_bound hX hXlo he (by exact_mod_cast he0) hX0 hqR hx hf ht B.early

end SubadditiveProphet.Refined.TwoBaseline
