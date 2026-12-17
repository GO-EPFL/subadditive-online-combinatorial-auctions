import SubadditiveProphet.Refined.TwoCheckerSound

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval

/-- The factor, the breakpoint, and the rebates the checker bounds on each
date bin. The finite-grid transfer uses the same formulas. -/
noncomputable def dateFactor (early : Bool) : ℝ := if early then earlyFactor else 1

noncomputable def baseMass (s : ℝ) : ℝ := r * Real.exp (-s)

noncomputable def breakpointMass (early : Bool) (s : ℝ) : ℝ :=
  dateFactor early * baseMass s

noncomputable def basicRebate (early : Bool) (s : ℝ) : ℝ :=
  let b := breakpointMass early s
  r^2 * b * (2-b)

noncomputable def breakpointRebate (early : Bool) (s : ℝ) : ℝ :=
  dateFactor early * basicRebate early s

noncomputable def incrementSlope (early : Bool) (s : ℝ) : ℝ :=
  r^2 * dateFactor early * baseMass s

noncomputable def incrementRoom (early : Bool) (s : ℝ) : ℝ :=
  let b := breakpointMass early s
  r^2 * dateFactor early * b * (1-b)

/-- Just the endpoint side conditions for one certified date bin. -/
def binGeometryValid (n i : ℕ) : Bool :=
  let early := decide (16*(i+1) ≤ 5*n)
  let factor : ℚ := if early then 21/16 else 1
  let l := (Box.dyadicExpPoint (-(i:ℚ)/n)).hi
  let u := (Box.dyadicExpPoint (-((i:ℚ)+1)/n)).lo
  decide (0 ≤ u ∧ factor*rInterval.hi*l ≤ 1/2)

theorem makeBin_bounds {n i : ℕ} {s : ℝ}
    (hBin : binGeometryValid n i = true)
    (hLeft : (i:ℝ)/(n:ℝ) ≤ s) (hRight : s ≤ ((i:ℝ)+1)/(n:ℝ)) :
    let b := makeBin n i
    (b.X0lo : ℝ) ≤ basicRebate b.early s ∧
      basicRebate b.early s ≤ (b.X0hi : ℝ) ∧
      breakpointRebate b.early s ≤ (b.Xhi : ℝ) ∧
      0 ≤ b.slopeLo ∧ (b.slopeLo : ℝ) ≤ incrementSlope b.early s ∧
      0 ≤ b.roomLo ∧ (b.roomLo : ℝ) ≤ incrementRoom b.early s := by
  let early := decide (16*(i+1) ≤ 5*n)
  let factor : ℚ := if early then 21/16 else 1
  let left := (Box.dyadicExpPoint (-(i:ℚ)/n)).hi
  let right := (Box.dyadicExpPoint (-((i:ℚ)+1)/n)).lo
  let al := rInterval.lo * right
  let bl := factor * al
  let bh := factor * rInterval.hi * left
  let b := breakpointMass early s
  let a := baseMass s
  have hf : (factor : ℝ) = dateFactor early := by
    dsimp [factor,dateFactor]
    split_ifs <;> norm_num [earlyFactor,window]
  have hf0 : (0:ℚ) ≤ factor := by dsimp [factor]; split_ifs <;> norm_num
  have hf' : (0:ℝ) ≤ factor := by exact_mod_cast hf0
  have hside : (0:ℚ) ≤ right ∧ bh ≤ 1/2 := of_decide_eq_true hBin
  have hr0 : (0:ℚ) ≤ rInterval.lo := by decide +kernel
  have hr0' : (0:ℝ) ≤ rInterval.lo := by exact_mod_cast hr0
  have hrlo := rInterval_sound.1
  have hrhi := rInterval_sound.2
  have ru0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have r0 : 0 ≤ r := (Real.exp_pos _).le
  have hRight0 : (0:ℝ) ≤ right := by exact_mod_cast hside.1
  have hRightExp : (right : ℝ) ≤ Real.exp (-s) := by
    have h := (Box.dyadicExpPoint_contains (-((i:ℚ)+1)/n)).1
    change (right : ℝ) ≤ _ at h
    apply h.trans
    apply Real.exp_le_exp.mpr
    push_cast
    simpa only [neg_div] using (neg_le_neg hRight)
  have hLeftExp : Real.exp (-s) ≤ (left : ℝ) := by
    apply _root_.le_trans _ (Box.dyadicExpPoint_contains (-(i:ℚ)/n)).2
    apply Real.exp_le_exp.mpr
    push_cast
    simpa only [neg_div] using (neg_le_neg hLeft)
  have haLo : (al : ℝ) ≤ a := by
    dsimp [al,a,baseMass]
    push_cast
    exact mul_le_mul hrlo hRightExp hRight0 r0
  have haHi : a ≤ (rInterval.hi : ℝ)*(left : ℝ) := by
    exact mul_le_mul hrhi hLeftExp ru0 (r0.trans hrhi)
  have ha0 : (0:ℚ) ≤ al := mul_nonneg hr0 hside.1
  have hbl0 : (0:ℚ) ≤ bl := mul_nonneg hf0 ha0
  have hbLo : (bl:ℝ) ≤ b := by
    dsimp [bl,b,breakpointMass]
    push_cast
    rw [hf]
    exact mul_le_mul_of_nonneg_left haLo (hf ▸ hf')
  have hbHi : b ≤ (bh:ℝ) := by
    dsimp [b,bh,breakpointMass]
    push_cast
    rw [hf, mul_assoc]
    exact mul_le_mul_of_nonneg_left haHi (hf ▸ hf')
  have hb0 : 0 ≤ b := (show (0:ℝ) ≤ bl by exact_mod_cast hbl0).trans hbLo
  have hbh1 : (bh:ℝ) ≤ 1/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hside.2
    push_cast at h
    exact h
  have hbl0' : (0:ℝ) ≤ bl := by exact_mod_cast hbl0
  have hMonL : (bl:ℝ)*(2-(bl:ℝ)) ≤ b*(2-b) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbLo) (show 0 ≤ 2-b-(bl:ℝ) by linarith)]
  have hMonU : b*(2-b) ≤ (bh:ℝ)*(2-(bh:ℝ)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbHi) (show 0 ≤ 2-(bh:ℝ)-b by linarith)]
  have hmonRoom : (bl:ℝ)*(1-(bl:ℝ)) ≤ b*(1-b) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hbLo) (show 0 ≤ 1-b-(bl:ℝ) by linarith)]
  have hr2lo := pow_le_pow_left₀ hr0' hrlo 2
  have hr2hi := pow_le_pow_left₀ r0 hrhi 2
  have hX0L : (rInterval.lo:ℝ)^2*((bl:ℝ)*(2-(bl:ℝ))) ≤ r^2*(b*(2-b)) :=
    mul_le_mul hr2lo hMonL (mul_nonneg hbl0' (by linarith)) (sq_nonneg _)
  have hX0U : r^2*(b*(2-b)) ≤ (rInterval.hi:ℝ)^2*((bh:ℝ)*(2-(bh:ℝ))) :=
    mul_le_mul hr2hi hMonU (mul_nonneg hb0 (by linarith)) (sq_nonneg _)
  have hXL := mul_le_mul_of_nonneg_left hX0U hf'
  have hSlope := mul_le_mul (mul_le_mul_of_nonneg_right hr2lo hf') haLo
    (show (0:ℝ) ≤ al by exact_mod_cast ha0) (mul_nonneg (sq_nonneg _) hf')
  have hRoom := mul_le_mul (mul_le_mul_of_nonneg_right hr2lo hf') hmonRoom
    (mul_nonneg hbl0' (by linarith)) (mul_nonneg (sq_nonneg _) hf')
  have nonnegRound {v : ℚ} (hv : 0 ≤ v) : 0 ≤ lowerGrid v := by
    unfold lowerGrid
    exact div_nonneg (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hv (by norm_num [scale])))
      (by norm_num [scale])
  have hrSq0 : 0 ≤ rInterval.lo^2 := sq_nonneg _
  have hblo1 : bl ≤ 1 := by exact_mod_cast (show (bl:ℝ) ≤ 1 by linarith)
  have hslope0 := nonnegRound (mul_nonneg (mul_nonneg hrSq0 hf0) ha0)
  have hroom0 := nonnegRound (mul_nonneg (mul_nonneg (mul_nonneg hrSq0 hf0) hbl0) (sub_nonneg.mpr hblo1))
  change (lowerGrid (rInterval.lo^2*bl*(2-bl)):ℝ) ≤ basicRebate early s ∧
    basicRebate early s ≤ (upperGrid (rInterval.hi^2*bh*(2-bh)):ℝ) ∧
    breakpointRebate early s ≤ (upperGrid (rInterval.hi^2*factor*bh*(2-bh)):ℝ) ∧
    0 ≤ lowerGrid (rInterval.lo^2*factor*al) ∧
    (lowerGrid (rInterval.lo^2*factor*al):ℝ) ≤ incrementSlope early s ∧
    0 ≤ lowerGrid (rInterval.lo^2*factor*bl*(1-bl)) ∧
    (lowerGrid (rInterval.lo^2*factor*bl*(1-bl)):ℝ) ≤ incrementRoom early s
  refine ⟨?_,?_,?_,hslope0,?_,hroom0,?_⟩
  · apply ((Rat.cast_le (K := ℝ)).mpr (lowerGrid_le (rInterval.lo^2*bl*(2-bl)))).trans
    change _ ≤ r^2 * b * (2-b)
    push_cast
    linarith only [hX0L, show (rInterval.lo:ℝ)^2*(bl:ℝ)*(2-(bl:ℝ)) =
      (rInterval.lo:ℝ)^2*((bl:ℝ)*(2-(bl:ℝ))) by ring]
  · apply le_trans _ ((Rat.cast_le (K := ℝ)).mpr (le_upperGrid (rInterval.hi^2*bh*(2-bh))))
    change r^2 * b * (2-b) ≤ _
    push_cast
    linarith only [hX0U]
  · apply le_trans _ ((Rat.cast_le (K := ℝ)).mpr (le_upperGrid (rInterval.hi^2*factor*bh*(2-bh))))
    change dateFactor early * (r^2*b*(2-b)) ≤ _
    rw [← hf]
    push_cast
    linarith only [hXL]
  · apply ((Rat.cast_le (K := ℝ)).mpr (lowerGrid_le (rInterval.lo^2*factor*al))).trans
    change _ ≤ r^2*dateFactor early*a
    rw [← hf]
    push_cast
    exact hSlope
  · apply ((Rat.cast_le (K := ℝ)).mpr (lowerGrid_le (rInterval.lo^2*factor*bl*(1-bl)))).trans
    change _ ≤ r^2*dateFactor early*b*(1-b)
    rw [← hf]
    push_cast
    linarith only [hRoom]

end SubadditiveProphet.Refined.TwoBaseline
