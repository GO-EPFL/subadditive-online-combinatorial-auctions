import SubadditiveProphet.Construction.SliceSchedule

namespace SubadditiveProphet.Schedule

private def pivotMass {k : ℕ} (i : Fin k) : ℚ := a i*(1+vertexFraction i)
private def smallRebate {k : ℕ} (i : Fin k) : ℚ := z i+j i
private def pivotRebate {k : ℕ} (i : Fin k) : ℚ :=
  smallRebate i+lam i*A i*(pivotMass i-a i)
private def largeRebate {k : ℕ} (i : Fin k) : ℚ := z i+premium i+2*j i
private def secondSlope {k : ℕ} (i : Fin k) : ℚ :=
  (largeRebate i-pivotRebate i)/(A i-pivotMass i)

/-- The slope before inserting the additional early vertex. -/
def oldRebateSlope {k : ℕ} (i : Fin k) : ℚ :=
  lam i*a i*(1+normalizedBump i)

private structure StageBounds {k : ℕ} (i : Fin k) : Prop where
  small_nonneg : 0 ≤ smallRebate i
  a_le_pivot : a i ≤ pivotMass i
  pivot_lt_A : pivotMass i < A i
  cap_ge : largeRebate i ≤ sliceLoss i
  second_lower : lam i*a i ≤ secondSlope i
  second_upper : secondSlope i ≤ oldRebateSlope i
  old_upper : oldRebateSlope i ≤ lam i*A i
  chord_end : smallRebate i + oldRebateSlope i*(A i-a i) = largeRebate i

private theorem stageBounds {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) : StageBounds i := by
  have ha := a_pos hk i
  have ha' := (a_le_r hk i).trans hr
  have hL := lam_pos hk i
  have hc := c_pos hk
  have hac : a i + c k ≤ 1 := by unfold c; linarith [a_le_r hk i]
  obtain ⟨hY,hY'⟩ := normalizedBump_bounds hk hr hT i
  have hYc : normalizedBump i < c k := by linarith
  have hpR := vertexFraction_bounds hk i hY hYc.le
  have hp0 : 0 ≤ vertexFraction i := by exact_mod_cast hpR.1
  have hpY : vertexFraction i ≤ normalizedBump i := by exact_mod_cast hpR.2.1
  have hpC := hpY.trans_lt hYc
  have hJ : j i = lam i*(a i)^2*c k*normalizedBump i := by
    unfold normalizedBump premium
    have h : 0 < lam i*a i^2*c k := mul_pos (mul_pos hL (sq_pos_of_pos ha)) hc
    rw [mul_div_cancel₀ _ h.ne']
  have hj : 0 ≤ j i := by rw [hJ]; positivity
  have haV : a i ≤ pivotMass i := by
    unfold pivotMass
    nlinarith only [mul_nonneg ha.le hp0]
  have hvA : pivotMass i < A i := by
    unfold pivotMass A
    rw [mul_comm (1+c k)]
    exact mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl hpC) ha
  have hOld : oldRebateSlope i ≤ lam i*A i := by
    unfold oldRebateSlope A
    have h := mul_le_mul_of_nonneg_left (show 1+normalizedBump i ≤ 1+c k by linarith)
      (mul_nonneg hL.le ha.le)
    linarith only [h,mul_assoc (lam i) (a i) (1+c k),mul_comm (a i) (1+c k)]
  have hs : 0 ≤ smallRebate i := by
    unfold smallRebate z
    exact add_nonneg (mul_nonneg (mul_nonneg hL.le (sq_nonneg _)) (by linarith)) hj
  have hcap : largeRebate i ≤ sliceLoss i := by
    have he : sliceLoss i-largeRebate i = lam i*(a i)^2*(1-a i-c k)+j i := by
      unfold sliceLoss largeRebate z premium
      ring
    apply sub_nonneg.mp
    rw [he]
    exact add_nonneg (mul_nonneg (mul_nonneg hL.le (sq_nonneg _)) (by linarith)) hj
  have hlo : lam i*a i ≤ secondSlope i := by
    apply (le_div_iff₀ (sub_pos.mpr hvA)).mpr
    have he : largeRebate i-pivotRebate i-lam i*a i*(A i-pivotMass i) =
        lam i*(a i)^2*c k*(normalizedBump i-vertexFraction i) := by
      unfold largeRebate pivotRebate smallRebate z premium A pivotMass
      rw [hJ]
      ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL.le (sq_nonneg _)) hc.le) (sub_nonneg.mpr hpY)
  have hhi : secondSlope i ≤ oldRebateSlope i := by
    apply (div_le_iff₀ (sub_pos.mpr hvA)).mpr
    have he : oldRebateSlope i*(A i-pivotMass i)-(largeRebate i-pivotRebate i) =
        (lam i*A i-oldRebateSlope i)*(pivotMass i-a i) := by
      unfold oldRebateSlope pivotRebate largeRebate smallRebate pivotMass premium z A
      rw [hJ]
      ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hOld) (sub_nonneg.mpr haV)
  have he : smallRebate i+oldRebateSlope i*(A i-a i) = largeRebate i := by
    unfold smallRebate oldRebateSlope A largeRebate premium
    rw [hJ]
    ring
  exact ⟨hs,haV,hvA,hcap,hlo,hhi,hOld,he⟩

private theorem secondSlope_glue {k : ℕ} {i : Fin k} (h : pivotMass i < A i) :
    pivotRebate i + secondSlope i*(A i-pivotMass i) = largeRebate i := by
  unfold secondSlope
  rw [div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  ring

private theorem monotone_glue {x : ℚ} {f g : ℚ → ℚ} (hf : Monotone f) (hg : Monotone g)
    (he : f x = g x) : Monotone (fun m => if m ≤ x then f m else g m) := by
  intro a b hab
  change (if a ≤ x then f a else g a) ≤ (if b ≤ x then f b else g b)
  split_ifs with ha hb
  · exact hf hab
  · exact (hf ha).trans ((le_of_eq he).trans (hg (le_of_lt (lt_of_not_ge hb))))
  · exact False.elim (ha (hab.trans (by assumption)))
  · exact hg hab

/-- On the supported finite stages the rebate schedule is monotone,
including its early vertex and clipped tail. -/
theorem rebate_monotone {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) : Monotone (rebate i) := by
  have h := stageBounds hk hr hT i
  have ha := a_pos hk i
  have hL := lam_pos hk i
  have hN := mul_nonneg hL.le ha.le
  have hA : 0 ≤ A i := by unfold A; positivity [c_pos hk]
  let f₁ (m : ℚ) := m*smallRebate i/a i
  let f₂ (m : ℚ) := smallRebate i+lam i*A i*(m-a i)
  let f₃ (m : ℚ) := pivotRebate i+secondSlope i*(m-pivotMass i)
  let f₄ (m : ℚ) := min (sliceLoss i) (largeRebate i+lam i*a i*(m-A i))
  have m₁ : Monotone f₁ :=
    fun a b hab => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab h.small_nonneg) ha.le
  have m₂ : Monotone f₂ := by
    intro a b hab
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) (mul_nonneg hL.le hA))
  have m₃ : Monotone f₃ := by
    intro a b hab
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) (hN.trans h.second_lower))
  have m₄ : Monotone f₄ := by
    intro a b hab
    exact min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) hN))
  have h₃ : f₃ (A i) = f₄ (A i) := by
    change pivotRebate i + secondSlope i*(A i-pivotMass i) = _
    rw [secondSlope_glue h.pivot_lt_A]
    simp [f₄,min_eq_right h.cap_ge]
  let g₃ (m : ℚ) := if m≤A i then f₃ m else f₄ m
  have mg₃ : Monotone g₃ := monotone_glue m₃ m₄ h₃
  have h₂ : f₂ (pivotMass i) = g₃ (pivotMass i) := by
    simp [f₂,g₃,f₃,pivotRebate,h.pivot_lt_A.le]
  let g₂ (m : ℚ) := if m≤pivotMass i then f₂ m else g₃ m
  have mg₂ : Monotone g₂ := monotone_glue m₂ mg₃ h₂
  have h₁ : f₁ (a i) = g₂ (a i) := by
    simp only [g₂,h.a_le_pivot,if_true,f₂,sub_self,mul_zero,add_zero,f₁]
    rw [mul_comm, mul_div_cancel_right₀ _ ha.ne']
  have eq (m : ℚ) : rebate i m = if m≤a i then f₁ m else g₂ m := by
    simp only [rebate,f₁,f₂,g₂,f₃,g₃,f₄,pivotMass,smallRebate,pivotRebate,secondSlope,largeRebate]
    split_ifs
    all_goals try rfl
    ring
  simpa only [← eq] using monotone_glue m₁ mg₂ h₁

theorem rebate_at_small {k : ℕ} (hk : 1 < k) (i : Fin k) :
    rebate i (a i) = z i + j i := by
  simp only [rebate,le_rfl,if_true]
  rw [mul_comm,mul_div_cancel_right₀ _ (a_pos hk i).ne']

/-- Inserting the early vertex preserves the original linear chord.
For masses beyond the large vertex the same lower bound holds after truncation. -/
theorem rebate_ge_old_chord {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) (m : ℚ) (hm : a i ≤ m) :
    z i+j i+oldRebateSlope i*(min m (A i)-a i) ≤ rebate i m := by
  have h := stageBounds hk hr hT i
  let u := min m (A i)
  have hAm := h.a_le_pivot.trans h.pivot_lt_A.le
  have hAu : a i ≤ u := le_min hm hAm
  have huA : u ≤ A i := min_le_right ..
  have hUm : u ≤ m := min_le_left ..
  apply le_trans _ (rebate_monotone hk hr hT i hUm)
  change smallRebate i + oldRebateSlope i*(u-a i) ≤ rebate i u
  by_cases ha : u ≤ a i
  · have ha' := le_antisymm ha hAu
    rw [ha',sub_self,mul_zero,add_zero,rebate_at_small hk]
    exact le_rfl
  · change _ ≤ if u≤a i then u*smallRebate i/a i
      else if u≤pivotMass i then smallRebate i+lam i*A i*(u-a i)
      else if u≤A i then pivotRebate i+(largeRebate i-pivotRebate i)*(u-pivotMass i)/(A i-pivotMass i)
      else min (sliceLoss i) (largeRebate i+lam i*a i*(u-A i))
    rw [if_neg ha]
    by_cases hv : u ≤ pivotMass i
    · rw [if_pos hv]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.old_upper (sub_nonneg.mpr hAu))
    · rw [if_neg hv,if_pos huA]
      have hRewrite :
          pivotRebate i+(largeRebate i-pivotRebate i)*(u-pivotMass i)/(A i-pivotMass i) =
            largeRebate i-secondSlope i*(A i-u) := by
        have he : (largeRebate i-pivotRebate i)*(u-pivotMass i)/(A i-pivotMass i) =
            secondSlope i*(u-pivotMass i) := by unfold secondSlope; ring
        rw [he]
        linarith only [secondSlope_glue h.pivot_lt_A,
          show secondSlope i*(u-pivotMass i)+secondSlope i*(A i-u) =
            secondSlope i*(A i-pivotMass i) by ring]
      rw [hRewrite,← h.chord_end]
      have hh := mul_le_mul_of_nonneg_right h.second_upper (sub_nonneg.mpr huA)
      linarith only [hh,show oldRebateSlope i*(A i-a i)-oldRebateSlope i*(A i-u) =
        oldRebateSlope i*(u-a i) by ring]


/-- A local probability estimate may undershoot the target mass. The rebate
loses at most the missing mass times the stage discount, including when the
estimated mass falls into the segment below the small vertex. -/
theorem rebate_ge_old_chord_sub_error {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5)
    (hT : 3/4 ≤ expT k) (i : Fin k) {m target ε : ℚ}
    (ht : a i ≤ target) (he : 0 ≤ ε) (hm : target - ε ≤ m) :
    z i+j i+oldRebateSlope i*(min target (A i)-a i) - lam i*ε ≤ rebate i m := by
  have h := stageBounds hk hr hT i
  have ha := a_pos hk i
  have hL := lam_pos hk i
  have hA : A i ≤ 1 := by
    have hC : c k ≤ 1 := by
      unfold c
      have hr0 : 0 ≤ r k := pow_nonneg (w_pos hk).le _
      linarith
    have ha4 := (a_le_r hk i).trans hr
    unfold A
    calc
      _ ≤ 2*a i := mul_le_mul_of_nonneg_right (by linarith) ha.le
      _ ≤ _ := by linarith
  have hOld : oldRebateSlope i ≤ lam i := h.old_upper.trans (mul_le_of_le_one_right hL.le hA)
  have hOld0 : 0 ≤ oldRebateSlope i :=
    (mul_nonneg hL.le ha.le).trans (h.second_lower.trans h.second_upper)
  by_cases ham : a i ≤ m
  · have hMin : min target (A i) ≤ min m (A i)+ε := by
      rcases le_total m (A i) with hma | ham'
      · rw [min_eq_left hma]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right ham']
        exact (min_le_right _ _).trans (by linarith)
    have hLoss :
        oldRebateSlope i*(min target (A i)-a i) ≤
          oldRebateSlope i*(min m (A i)-a i) + lam i*ε := by
      calc
        _ ≤ oldRebateSlope i*(min m (A i)+ε-a i) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hMin (a i)) hOld0
        _ = oldRebateSlope i*(min m (A i)-a i)+oldRebateSlope i*ε := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hOld he)
    linarith only [hLoss,rebate_ge_old_chord hk hr hT i m ham]
  · have hFirst : smallRebate i/a i ≤ lam i := by
      apply (div_le_iff₀ ha).mpr
      have hs := rebate_price_floor hk hr hT i ha.le ((a_le_r hk i).trans (hr.trans (by norm_num)))
      rw [rebate_at_small hk i] at hs
      have h₁ : smallRebate i / lam i ≤ a i := by
        unfold smallRebate
        linarith
      have h₂ := (div_le_iff₀ hL).mp h₁
      simpa [mul_comm] using h₂
    have hTop : 0 ≤ min target (A i)-a i :=
      sub_nonneg.mpr (le_min ht (h.a_le_pivot.trans h.pivot_lt_A.le))
    have hBottom : 0 ≤ a i-m := sub_nonneg.mpr (lt_of_not_ge ham).le
    have hSpan : (min target (A i)-a i)+(a i-m) ≤ ε := by
      linarith only [min_le_left target (A i),hm]
    have hLoss :
        oldRebateSlope i*(min target (A i)-a i) + (smallRebate i/a i)*(a i-m) ≤ lam i*ε := by
      calc
        _ ≤ lam i*(min target (A i)-a i) + lam i*(a i-m) := add_le_add
          (mul_le_mul_of_nonneg_right hOld hTop) (mul_le_mul_of_nonneg_right hFirst hBottom)
        _ = lam i*((min target (A i)-a i)+(a i-m)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hSpan hL.le
    have hsmall : rebate i m = m*smallRebate i/a i := by
      change (if m≤a i then m*smallRebate i/a i else _) = _
      rw [if_pos (lt_of_not_ge ham).le]
    have hIdentity : smallRebate i - rebate i m = (smallRebate i/a i)*(a i-m) := by
      rw [hsmall]
      field_simp [ha.ne']
    change smallRebate i+oldRebateSlope i*(min target (A i)-a i)-lam i*ε ≤ _
    linarith only [hIdentity,hLoss]


/-- The rebate increases by at least the tail slope until the plateau.
The hypothesis is exactly the available headroom at the large vertex. -/
theorem rebate_increment_before_plateau {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5)
    (hT : 3/4 ≤ expT k) (i : Fin k) {m d : ℚ}
    (hm : a i ≤ m) (hd : 0 ≤ d)
    (hcap : z i+premium i+2*j i+lam i*a i*(m+d-A i) ≤ sliceLoss i) :
    rebate i m + lam i*a i*d ≤ rebate i (m+d) := by
  have h := stageBounds hk hr hT i
  let L := lam i*a i
  have hL : 0 ≤ L := mul_nonneg (lam_pos hk i).le (a_pos hk i).le
  have hUpper : L ≤ lam i*A i := mul_le_mul_of_nonneg_left
    (h.a_le_pivot.trans h.pivot_lt_A.le) (lam_pos hk i).le
  let f (x : ℚ) := smallRebate i + lam i*A i*(x-a i) - L*x
  let g (x : ℚ) := pivotRebate i + secondSlope i*(x-pivotMass i) - L*x
  let c₀ : ℚ := largeRebate i - L*A i
  have hF : Monotone f := by
    intro x y hxy
    have hh := mul_nonneg (sub_nonneg.mpr hUpper) (sub_nonneg.mpr hxy)
    dsimp [f]
    nlinarith only [hh]
  have hG : Monotone g := by
    intro x y hxy
    have hh := mul_nonneg (sub_nonneg.mpr h.second_lower) (sub_nonneg.mpr hxy)
    dsimp [g,L]
    nlinarith only [hh]
  have hG₀ : g (A i) = c₀ := by
    dsimp [g,c₀]
    rw [secondSlope_glue h.pivot_lt_A]
  let g' (x : ℚ) := if x ≤ A i then g x else c₀
  have hG' : Monotone g' := monotone_glue hG monotone_const hG₀
  have hF₀ : f (pivotMass i) = g' (pivotMass i) := by
    simp [f,g',g,pivotRebate,h.pivot_lt_A.le]
  let f' (x : ℚ) := if x ≤ pivotMass i then f x else g' x
  have hF' : Monotone f' := monotone_glue hF hG' hF₀
  have he (x : ℚ) (hx : a i ≤ x) (hx' : x ≤ m+d) : rebate i x-L*x = f' x := by
    rcases eq_or_lt_of_le hx with rfl | hh
    · simp [f',f,h.a_le_pivot,rebate_at_small hk i,smallRebate]
    · unfold rebate
      dsimp only [f',f,g',g,c₀,pivotMass,pivotRebate,smallRebate,largeRebate,secondSlope,L]
      rw [if_neg hh.not_ge]
      split_ifs
      all_goals try rfl
      · ring
      · have ht : z i+premium i+2*j i+L*(x-A i) ≤ z i+premium i+2*j i+L*(m+d-A i) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hx' (A i)) hL)
        have hraw : z i+premium i+2*j i+lam i*a i*(x-A i) ≤ sliceLoss i := ht.trans hcap
        rw [min_eq_right hraw]
        ring
  have hmd : m ≤ m+d := by linarith
  have hmon := hF' hmd
  rw [← he m hm hmd,← he (m+d) (hm.trans hmd) le_rfl] at hmon
  change _ + L*d ≤ _
  nlinarith only [hmon]


private theorem affine_residue_monotone (L C s a : ℚ) (h : s ≤ L) :
    Monotone (fun m => L*m - (C+s*(m-a))) := by
  intro m n hm
  have hProd := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm)
  nlinarith only [hProd]

/-- Every segment of the rebate has slope at most the stage discount. -/
theorem rebate_residue_monotone {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) : Monotone (fun m => lam i*m-rebate i m) := by
  have h := stageBounds hk hr hT i
  have ha := a_pos hk i
  have hL := lam_pos hk i
  have ha1 : a i ≤ 1 := (a_le_r hk i).trans (hr.trans (by norm_num))
  have hc1 : c k ≤ 1 := by
    unfold c r
    exact sub_le_self _ (pow_nonneg (w_pos hk).le _)
  have hA : A i ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1+c k≤(2:ℚ) by linarith) ha.le
    unfold A
    linarith [(a_le_r hk i).trans hr]
  have hs₁ : smallRebate i/a i ≤ lam i := by
    have hp := rebate_price_floor hk hr hT i ha.le ha1
    rw [rebate_at_small hk i] at hp
    have hc : smallRebate i/lam i ≤ a i := by unfold smallRebate; linarith
    apply (div_le_iff₀ ha).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hL).mp hc
  have hs₂ : lam i*A i ≤ lam i := mul_le_of_le_one_right hL.le hA
  have hs₃ : secondSlope i ≤ lam i := h.second_upper.trans (h.old_upper.trans hs₂)
  have hs₄ : lam i*a i ≤ lam i := mul_le_of_le_one_right hL.le ha1
  let L := lam i
  let f₁ (m : ℚ) := L*m-m*smallRebate i/a i
  let f₂ (m : ℚ) := L*m-(smallRebate i+lam i*A i*(m-a i))
  let f₃ (m : ℚ) := L*m-(pivotRebate i+secondSlope i*(m-pivotMass i))
  let f₄ (m : ℚ) := L*m-min (sliceLoss i) (largeRebate i+lam i*a i*(m-A i))
  have h₁ (m : ℚ) : f₁ m = L*m-(0+(smallRebate i/a i)*(m-0)) := by unfold f₁; ring
  have hm₁ : Monotone f₁ := by simpa only [← h₁] using affine_residue_monotone L 0 (smallRebate i/a i) 0 hs₁
  have hm₂ : Monotone f₂ := affine_residue_monotone L (smallRebate i) (lam i*A i) (a i) hs₂
  have hm₃ : Monotone f₃ := affine_residue_monotone L (pivotRebate i) (secondSlope i) (pivotMass i) hs₃
  have hm₄ : Monotone f₄ := by
    have hfour (m : ℚ) : f₄ m = max (L*m-sliceLoss i) (L*m-(largeRebate i+lam i*a i*(m-A i))) := by
      unfold f₄
      rcases le_total (sliceLoss i) (largeRebate i+lam i*a i*(m-A i)) with h | h
      · rw [min_eq_left h,max_eq_left (sub_le_sub_left h _)]
      · rw [min_eq_right h,max_eq_right (sub_le_sub_left h _)]
    intro x y hxy
    rw [hfour,hfour]
    exact max_le_max
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hL.le) _)
      (affine_residue_monotone L (largeRebate i) (lam i*a i) (A i) hs₄ hxy)
  have h₃ : f₃ (A i) = f₄ (A i) := by
    unfold f₃ f₄
    rw [secondSlope_glue h.pivot_lt_A,sub_self,mul_zero,add_zero,min_eq_right h.cap_ge]
  let g₃ (m : ℚ) := if m≤A i then f₃ m else f₄ m
  have mg₃ : Monotone g₃ := monotone_glue hm₃ hm₄ h₃
  have h₂ : f₂ (pivotMass i) = g₃ (pivotMass i) := by simp [f₂,g₃,f₃,pivotRebate,h.pivot_lt_A.le]
  let g₂ (m : ℚ) := if m≤pivotMass i then f₂ m else g₃ m
  have mg₂ : Monotone g₂ := monotone_glue hm₂ mg₃ h₂
  have he₁ : f₁ (a i) = g₂ (a i) := by
    simp only [g₂,h.a_le_pivot,if_true,f₂,sub_self,mul_zero,add_zero,f₁]
    rw [mul_comm (a i) (smallRebate i),mul_div_cancel_right₀ _ ha.ne']
  have eq (m : ℚ) : L*m-rebate i m = if m≤a i then f₁ m else g₂ m := by
    simp only [rebate,f₁,f₂,g₂,f₃,g₃,f₄,pivotMass,smallRebate,pivotRebate,secondSlope,largeRebate]
    split_ifs
    all_goals try rfl
    ring
  simpa only [← eq] using monotone_glue hm₁ mg₂ he₁

/-- A lower approximation to a local mass converts into a lower rebate
with at most the stage discount times the mass error. -/
theorem rebate_lower_after_mass_error {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5)
    (hT : 3/4 ≤ expT k) (i : Fin k) {m v ε : ℚ} (hε : 0 ≤ ε)
    (hmass : v-ε ≤ m) :
    rebate i v-lam i*ε ≤ rebate i m := by
  rcases le_total v m with hv | hm
  · exact (sub_le_self _ (mul_nonneg (lam_mem i).1 hε)).trans (rebate_monotone hk hr hT i hv)
  · have h := rebate_residue_monotone hk hr hT i hm
    have hLoss := mul_le_mul_of_nonneg_left hmass (lam_mem i).1
    linarith only [h,hLoss]

end SubadditiveProphet.Schedule
