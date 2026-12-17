import SubadditiveProphet.Refined.ThreeUnanimous
import SubadditiveProphet.Refined.TwoRebate
import SubadditiveProphet.Refined.ThreeDateGain

namespace SubadditiveProphet.Refined.ThreeRecords

/-- The exact two-rival inclusion-exclusion expression supplies both the
unanimous prefix and the remaining pair-only overlap credit. -/
theorem two_rival_overlap_mass {r σ xs l₁ l₂ z v : ℝ}
    (hr : 0 ≤ r) (hxs : 0 ≤ xs) (hl₁ : xs ≤ l₁) (hl₂ : xs ≤ l₂)
    (hbound : σ+l₂-xs ≤ z) (hv : 0 ≤ v) (hv' : v ≤ 1-r*Real.exp z) :
    2-r*Real.exp σ + (1+v)*xs + v*(l₁+l₂-2*xs) ≤
      Real.exp l₁+Real.exp l₂-r*Real.exp (σ+l₁+l₂-xs) := by
  let B := 2-r*Real.exp σ
  have hσ : σ ≤ z := by linarith only [hl₂,hbound]
  have hp₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hσ) hr
  have hp₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) hr
  have hB : 1+v ≤ B := by dsimp [B]; linarith only [hp₁,hv']
  have hB₀ : 0 ≤ B := by linarith only [hv,hB]
  have hexp (l : ℝ) (hl : xs ≤ l) : l-xs ≤ Real.exp l-Real.exp xs := by
    have hs := Real.one_le_exp_iff.mpr hxs
    have hlx := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l-xs)) (Real.exp_pos xs).le
    rw [← Real.exp_add,show xs+(l-xs)=l by ring] at hh
    nlinarith only [hh,hlx]
  have h₁ : v*(l₁-xs) ≤ (1-r*Real.exp (σ+l₂-xs))*(Real.exp l₁-Real.exp xs) :=
    mul_le_mul (by linarith only [hp₂,hv']) (hexp l₁ hl₁) (sub_nonneg.mpr hl₁)
      (by linarith only [hp₂,hv',hv])
  have h₂ : v*(l₂-xs) ≤ (1-r*Real.exp σ)*(Real.exp l₂-Real.exp xs) :=
    mul_le_mul (by linarith only [hp₁,hv']) (hexp l₂ hl₂) (sub_nonneg.mpr hl₂)
      (by linarith only [hp₁,hv',hv])
  have h₀ : B+(1+v)*xs ≤ B*Real.exp xs := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp xs) hB₀
    have hg := mul_le_mul_of_nonneg_right hB hxs
    nlinarith only [he,hg]
  have hE := Real.exp_add l₁ (σ+l₂-xs)
  have hF := Real.exp_add xs (σ+l₂-xs)
  rw [show l₁+(σ+l₂-xs)=σ+l₁+l₂-xs by ring] at hE
  rw [show xs+(σ+l₂-xs)=σ+l₂ by ring,Real.exp_add] at hF
  have hEq : B*Real.exp xs +
      (1-r*Real.exp (σ+l₂-xs))*(Real.exp l₁-Real.exp xs) +
      (1-r*Real.exp σ)*(Real.exp l₂-Real.exp xs) =
      Real.exp l₁+Real.exp l₂-r*Real.exp (σ+l₁+l₂-xs) := by
    unfold B
    rw [hE]
    linear_combination -r*hF
  rw [← hEq]
  dsimp only [B] at h₀ ⊢
  linarith only [h₀,h₁,h₂]

/-- The capped rebate is concave, as every branch is affine. -/
theorem cappedRebate_chord (b A a t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t)*cappedRebate b A+t*cappedRebate b a ≤ cappedRebate b ((1-t)*A+t*a) := by
  have nonnegative : 0 ≤ 1-t := sub_nonneg.mpr ht'
  change _ ≤ min _ (min _ _)
  refine le_min ?_ (le_min ?_ ?_)
  · have hA := mul_le_mul_of_nonneg_left (cappedRebate_le_tangent b A) nonnegative
    have ha := mul_le_mul_of_nonneg_left (cappedRebate_le_tangent b a) ht
    nlinarith only [hA,ha]
  · have hA := mul_le_mul_of_nonneg_left (cappedRebate_le_middle b A) nonnegative
    have ha := mul_le_mul_of_nonneg_left (cappedRebate_le_middle b a) ht
    nlinarith only [hA,ha]
  · have hA := mul_le_mul_of_nonneg_left (cappedRebate_le_plateau b A) nonnegative
    have ha := mul_le_mul_of_nonneg_left (cappedRebate_le_plateau b a) ht
    nlinarith only [hA,ha]

theorem cappedRebate_middle {b m : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : b ≤ m) (hm' : m ≤ b*(2-b)) :
    cappedRebate b m = b^2*(1-b)+b*m := by
  have h₁ : b^2*(1-b)+b*m ≤ b*(2-b)*m := by
    nlinarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sub_nonneg.mpr hm)]
  have h₂ : b^2*(1-b)+b*m ≤ b^2*(3-2*b) := by
    have hh := mul_le_mul_of_nonneg_left hm' hb
    nlinarith only [hh]
  simp [cappedRebate,min_eq_left h₂,min_eq_right h₁]

/-- A stage may reserve any rate no greater than the middle slope. This
accounting allows the selected mass to reach the plateau and prices the
mass approximation error only once. -/
theorem cappedRebate_add_credit {b R a u ell q m err cap : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hp : 0 ≤ ell ∧ ell ≤ cap) (hq : 0 ≤ q ∧ q ≤ R*b*a)
    (he : 0 ≤ err) (hm : u+a*ell-err ≤ m)
    (hRoom : q*cap ≤ R*(b^2*(3-2*b)-cappedRebate b u)) :
    R*cappedRebate b u+q*ell-R*b*(2-b)*err ≤ R*cappedRebate b m := by
  have hSlope : b ≤ b*(2-b) := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb')]
  have hgain := mul_le_mul_of_nonneg_right hq.2 hp.1
  have hGainMax := mul_le_mul_of_nonneg_right hSlope (mul_nonneg (mul_nonneg hR ha) hp.1)
  have hInit : R*cappedRebate b u+q*ell ≤ R*cappedRebate b (u+a*ell) := by
    change _ ≤ R*min (b*(2-b)*(u+a*ell))
      (min (b^2*(1-b)+b*(u+a*ell)) (b^2*(3-2*b)))
    rw [mul_min_of_nonneg _ _ hR,mul_min_of_nonneg _ _ hR]
    refine le_min ?_ (le_min ?_ ?_)
    · have ht := mul_le_mul_of_nonneg_left (cappedRebate_le_tangent b u) hR
      nlinarith only [ht,hgain,hGainMax]
    · have ht := mul_le_mul_of_nonneg_left (cappedRebate_le_middle b u) hR
      nlinarith only [ht,hgain]
    · have ht := mul_le_mul_of_nonneg_left hp.2 hq.1
      nlinarith only [ht,hRoom]
  have hm' : u+a*ell ≤ m+err := by linarith only [hm]
  have hmon := mul_le_mul_of_nonneg_left (TwoBaseline.cappedRebate_mono hb hb' hm') hR
  have hLip := mul_le_mul_of_nonneg_left
    (TwoBaseline.cappedRebate_lipschitz hb hb' (le_add_of_nonneg_right (a := m) he)) hR
  nlinarith only [hInit,hmon,hLip]

/-- The paired unanimous action bounds its fee and clipped rebate using
the average pair-only overlap. The chosen singleton can have the least
pair-only overlap. -/
theorem pair_unanimous_singleton {h r a t xs y B : ℝ}
    (hh : 0 ≤ h) (hr : 0 ≤ r) (ha : a ≤ t)
    (hcoef : h*r*Real.exp xs ≤ 1) :
    h*min (r^3*Real.exp (y+t)*Real.exp xs) B-r^2*Real.exp (y+t) ≤
      h*min (r^3*Real.exp (y+a)*Real.exp xs) B-r^2*Real.exp (y+a) := by
  have hE : Real.exp (y+a) ≤ Real.exp (y+t) := Real.exp_le_exp.mpr (add_le_add le_rfl ha)
  have hCost : h*(r^3*Real.exp xs) ≤ r^2 := by
    have h' := mul_le_mul_of_nonneg_right hcoef (sq_nonneg r)
    nlinarith only [h']
  let a₀ := r^3*Real.exp (y+a)*Real.exp xs
  let t₀ := r^3*Real.exp (y+t)*Real.exp xs
  have hDiff : min t₀ B-min a₀ B ≤ t₀-a₀ := by
    have he : a₀ ≤ t₀ := by
      unfold a₀ t₀
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (pow_nonneg hr _)) (Real.exp_pos _).le
    rcases le_total a₀ B with hab | hab
    · rw [min_eq_left hab]
      exact sub_le_sub_right (min_le_left _ _) _
    · have htB := hab.trans he
      rw [min_eq_right hab,min_eq_right htB,sub_self]
      exact sub_nonneg.mpr he
  have h' := mul_le_mul_of_nonneg_left hDiff hh
  have h'' := mul_le_mul_of_nonneg_right hCost (sub_nonneg.mpr hE)
  dsimp only [a₀,t₀] at h'
  linarith only [h',h'',show h*(r^3*Real.exp xs) * (Real.exp (y+t)-Real.exp (y+a)) =
      h*(r^3*Real.exp (y+t)*Real.exp xs-r^3*Real.exp (y+a)*Real.exp xs) by ring]


/-- The starting mass is on the chord from the basic one-rival mass to
the nominal two-rival mass. The full loss is proportional to the overlap
exponential. -/
theorem two_rival_starting_rebate {b R a r σ d : ℝ}
    (hR : 0 ≤ R) (hr0 : 0 ≤ r) (hr1 : r < 1) (hσ : 0 ≤ σ)
    (hSurv : r*Real.exp σ ≤ 1)
    (hD : (r/(1-r))*(R*cappedRebate b (a*(2-r))-R*cappedRebate b a) ≤ d) :
    R*cappedRebate b (a*(2-r))-d*(Real.exp σ-1) ≤
      R*cappedRebate b (a*(2-r*Real.exp σ)) := by
  let t := (r/(1-r))*(Real.exp σ-1)
  have hE : 0 ≤ Real.exp σ-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hσ)
  have hRden : 0 < 1-r := sub_pos.mpr hr1
  have ht : 0 ≤ t := mul_nonneg (div_nonneg hr0 hRden.le) hE
  have ht' : t ≤ 1 := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (div_le_one hRden).mpr (by nlinarith only [hSurv])
  have hMass : (1-t)*(a*(2-r))+t*a = a*(2-r*Real.exp σ) := by
    unfold t
    field_simp [hRden.ne']; ring
  have hChord := mul_le_mul_of_nonneg_left (cappedRebate_chord b (a*(2-r)) a t ht ht') hR
  rw [hMass] at hChord
  have hDed := mul_le_mul_of_nonneg_right hD hE
  unfold t at hChord
  nlinarith only [hChord,hDed]

/-- If the starting mass is beyond the first breakpoint, the middle slope
prices the entire loss. -/
theorem two_rival_starting_rebate_sharp {b R a r σ d : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hσ : 0 ≤ σ)
    (hStart : b ≤ a*(2-r*Real.exp σ)) (hStart' : a*(2-r*Real.exp σ) ≤ b*(2-b))
    (hNom : b ≤ a*(2-r)) (hNom' : a*(2-r) ≤ b*(2-b))
    (hD : R*b*a*r ≤ d) :
    R*cappedRebate b (a*(2-r))-d*(Real.exp σ-1) ≤
      R*cappedRebate b (a*(2-r*Real.exp σ)) := by
  rw [cappedRebate_middle hb hb' hStart hStart',cappedRebate_middle hb hb' hNom hNom']
  have hE : 0 ≤ Real.exp σ-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hσ)
  have hDed := mul_le_mul_of_nonneg_right hD hE
  nlinarith only [hDed]

/-- At a mixed date the extra pair credit is optional, and if both records
use the extension its common return is deducted once. -/
theorem selected_pair_gain {base extra fee : ℝ} :
    base + max 0 (2*extra-fee) = max base (base+2*extra-fee) := by
  by_cases h : 0 ≤ 2*extra-fee
  · rw [max_eq_right h,max_eq_right (by linarith : base ≤ base+2*extra-fee)]
    ring
  · rw [max_eq_left (le_of_not_ge h),max_eq_left (by linarith : base+2*extra-fee ≤ base)]
    ring


/-- A clean triple section fits into the rebate's plateau room simultaneously
with the ordinary prefix credit. This is used only on the near rectangles. -/
theorem near_selector_stage_room {a x y xs ys yi σ v density : ℝ}
    (early : Bool) (ha : 0 ≤ a)
    (hA : if early then a ≤ r else a ≤ r*Real.exp (-(5/16))) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hOver : 2*x+y ≤ 85/1000)
    (hxσ : x ≤ σ) (hxs : xs ≤ x) (hys : ys-yi ≤ y)
    (hv : 0 ≤ v ∧ v ≤ 1-r)
    (hSection : density ≤ if early then (ThreeDateCertificate.earlySectionArea:ℝ)
      else (ThreeDateCertificate.lateSectionArea:ℝ)) :
    let V : ℝ := if early then 21/16 else 1
    let b := V*a
    a*(2-r*Real.exp σ+(1+v)*xs+v*(ys-yi)+r*Real.exp (1/10)*density) ≤ b*(2-b) := by
  dsimp only
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [r])
  have hBase := starting_mass_bound hr hxσ hv.1 hv.2 hxs hx hys hy
  have hCost := mul_le_mul_of_nonneg_left hOver (sub_nonneg.mpr hr1)
  have hsec := mul_le_mul_of_nonneg_left hSection (mul_nonneg hr (Real.exp_pos (1/10)).le)
  have hInside {V : ℝ} (hRoom : (1-r)*(85/1000)+r*Real.exp (1/10)*(if early then
      (ThreeDateCertificate.earlySectionArea:ℝ) else (ThreeDateCertificate.lateSectionArea:ℝ)) <
      2*V-V^2*a-(2-r)) :
      a*(2-r*Real.exp σ+(1+v)*xs+v*(ys-yi)+r*Real.exp (1/10)*density) ≤ (V*a)*(2-(V*a)) := by
    have h : 2-r*Real.exp σ+(1+v)*xs+v*(ys-yi)+r*Real.exp (1/10)*density ≤ 2*V-V^2*a := by
      linarith only [hBase,hCost,hsec,hRoom]
    exact (mul_le_mul_of_nonneg_left h ha).trans_eq (by ring)
  cases early
  · have hRoom := ThreeDateCertificate.late_room (show a ≤ r*Real.exp (-(5/16)) from hA)
    exact hInside (V := 1) (by simpa using hRoom)
  · exact hInside (V := 21/16) (ThreeDateCertificate.early_room (show a≤r from hA))

/-- Below the plateau the clean-selector mass can be credited at the same
time as the ordinary increment, with a single loss from mass approximation. -/
theorem near_selector_rebate {b ρ basic a ell extra q mass err : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hρ : 0 ≤ ρ)
    (ha : 0 ≤ a) (hell : 0 ≤ ell) (hExtra : 0 ≤ extra)
    (hq : q ≤ ρ*b*a) (hRoom : basic+a*ell+extra ≤ b*(2-b))
    (he : 0 ≤ err) (hm : basic+a*ell+extra-err ≤ mass) :
    ρ*cappedRebate b basic+q*ell+ρ*b*extra-ρ*b*(2-b)*err ≤ ρ*cappedRebate b mass := by
  have hInc : basic ≤ basic+a*ell+extra := by
    linarith only [mul_nonneg ha hell,hExtra]
  have hRebate := mul_le_mul_of_nonneg_left (rebate_gain_before_plateau hb hb' hInc hRoom) hρ
  have hqell := mul_le_mul_of_nonneg_right hq hell
  have hM : basic+a*ell+extra ≤ mass+err := by linarith only [hm]
  have hMon := mul_le_mul_of_nonneg_left (TwoBaseline.cappedRebate_mono hb hb' hM) hρ
  have hLip := mul_le_mul_of_nonneg_left
    (TwoBaseline.cappedRebate_lipschitz hb hb' (le_add_of_nonneg_right (a := mass) he)) hρ
  nlinarith only [hRebate,hqell,hMon,hLip]


/-- The clipped singleton rebate on a unanimous date keeps its full
prefix credit up to the prescribed maximum overlap. -/
theorem clipped_shared_prefix {m B x xs : ℝ} (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hMax : xs ≤ x) :
    min m (B*Real.exp (-x))*(1+xs) ≤ min (m*Real.exp xs) B := by
  have hq : 0 ≤ min m (B*Real.exp (-x)) := le_min hm (mul_nonneg hB (Real.exp_pos _).le)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp xs) hq
  rw [add_comm xs 1] at he
  refine le_min (he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)) ?_
  have h' := mul_le_mul_of_nonneg_right (min_le_right m (B*Real.exp (-x))) (Real.exp_pos xs).le
  rw [mul_assoc,← Real.exp_add] at h'
  exact he.trans (h'.trans (mul_le_of_le_one_right hB
    (Real.exp_le_one_iff.mpr (by linarith only [hMax]))))

/-- The all-three action's signed fee and affine prefix rebate are
obtained by clipping first and applying Jensen to the three future
overlap lengths. -/
theorem unanimous_affine_rebate {h f B x y xs ys l₁ l₂ l₃ : ℝ}
    (hh : 0 ≤ h) (hf : 0 ≤ f) (hB : 0 ≤ B)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hl₃ : 0 ≤ l₃) (hy : 0 ≤ ys)
    (hFuture : l₁+l₂+l₃=3*(x-xs)+2*(y-ys)) :
    let H := 3*h*min f B*Real.exp (-x-2*y/3)
    H*(1+xs)-f ≤
      h*(min (f*Real.exp (-l₁)) B+min (f*Real.exp (-l₂)) B+min (f*Real.exp (-l₃)) B)-f := by
  dsimp only
  have hJ := shared_three_rebate_lower hl₁ hl₂ hl₃ hB hf
  have hArg : -(l₁+l₂+l₃)/3 = (-x-2*y/3)+(xs+2*ys/3) := by linarith only [hFuture]
  rw [hArg,Real.exp_add] at hJ
  have hExp := Real.add_one_le_exp (xs+2*ys/3)
  have hExp' : 1+xs ≤ Real.exp (xs+2*ys/3) := by linarith only [hExp,hy]
  have hq : 0 ≤ 3*h*min f B*Real.exp (-x-2*y/3) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh) (le_min hf hB)) (Real.exp_pos _).le
  have hLinear := mul_le_mul_of_nonneg_left hExp' hq
  have hMultip := mul_le_mul_of_nonneg_left hJ hh
  nlinarith only [hLinear,hMultip]


/-- The starting credit and the rounded stage increment are simultaneously
earned by the same two-rival inclusion-exclusion mass. -/
theorem two_rival_stage_credit {b ρ a r₀ σ xs l₁ l₂ z v q cap d mass err : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hρ : 0 ≤ ρ) (ha : 0 ≤ a)
    (hr : 0 ≤ r₀) (hσ : 0 ≤ σ)
    (hxs : 0 ≤ xs) (hl₁ : xs ≤ l₁) (hl₂ : xs ≤ l₂)
    (hbound : σ+l₂-xs ≤ z) (hv : 0 ≤ v) (hv' : v ≤ 1-r₀*Real.exp z)
    (hCap : (1+v)*xs+v*(l₁+l₂-2*xs) ≤ cap) (hq : 0 ≤ q ∧ q ≤ ρ*b*a)
    (he : 0 ≤ err)
    (hMass : a*(Real.exp l₁+Real.exp l₂-r₀*Real.exp (σ+l₁+l₂-xs))-err ≤ mass)
    (hRoom : q*cap ≤ ρ*(b^2*(3-2*b)-cappedRebate b (a*(2-r₀))))
    (hStart : ρ*cappedRebate b (a*(2-r₀))-d*(Real.exp σ-1) ≤
      ρ*cappedRebate b (a*(2-r₀*Real.exp σ))) :
    ρ*cappedRebate b (a*(2-r₀))-d*(Real.exp σ-1)+
      q*((1+v)*xs+v*(l₁+l₂-2*xs))-ρ*b*(2-b)*err ≤ ρ*cappedRebate b mass := by
  let u := a*(2-r₀*Real.exp σ)
  let ell := (1+v)*xs+v*(l₁+l₂-2*xs)
  have hill : 0 ≤ ell := add_nonneg (mul_nonneg (by linarith only [hv]) hxs)
    (mul_nonneg hv (by linarith only [hl₁,hl₂]))
  have hLow := mul_le_mul_of_nonneg_left (two_rival_overlap_mass hr hxs hl₁ hl₂ hbound hv hv') ha
  have hm : u+a*ell-err ≤ mass := by unfold u ell; nlinarith only [hLow,hMass]
  have hStartMass : u ≤ a*(2-r₀) := by
    have hh := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hσ) hr
    unfold u
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) ha
  have hMono := TwoBaseline.cappedRebate_mono hb hb' hStartMass
  have hRoom' : q*cap ≤ ρ*(b^2*(3-2*b)-cappedRebate b u) :=
    hRoom.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hMono _) hρ)
  have hFinal := cappedRebate_add_credit hb hb' hρ ha ⟨hill,hCap⟩ hq he hm hRoom'
  change _+q*ell-ρ*b*(2-b)*err ≤ _
  change _ ≤ ρ*cappedRebate b u at hStart
  linarith only [hFinal,hStart]


/-- An expanded member of a mixed pair earns its shared-prefix credit
and the additional singleton-hit rebate on the first segment. The
remaining past-pair credit fits beyond that segment. -/
theorem mixed_pair_stage_credit {b ρ a xs ys v extra q cap A mass err : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hρ : 0 ≤ ρ) (ha : 0 ≤ a)
    (hxs : 0 ≤ xs) (hys : 0 ≤ ys) (hv : 0 ≤ v ∧ v ≤ 1)
    (hFirst : a*(1+xs+extra) ≤ b) (hA : b ≤ A)
    (hCap : v*ys ≤ cap) (hq : 0 ≤ q ∧ q ≤ ρ*b*a)
    (hRoom : q*cap ≤ ρ*(b^2*(3-2*b)-cappedRebate b A))
    (he : 0 ≤ err) (hMass : a*Real.exp (xs+ys)+a*extra-err ≤ mass) :
    ρ*b*(2-b)*a+q*xs+ρ*b*(2-b)*a*extra+q*(v*ys)-ρ*b*(2-b)*err ≤
      ρ*cappedRebate b mass := by
  let u := a*(1+xs+extra)
  let ell := v*ys
  have hB : u ≤ b := hFirst
  have hm₀ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (xs+ys)) ha
  have hm₁ := mul_le_of_le_one_left hys hv.2
  have hm₂ := mul_le_mul_of_nonneg_left hm₁ ha
  have hm : u+a*ell-err ≤ mass := by unfold u ell; linarith only [hm₀,hm₂,hMass]
  have hCap' : 0 ≤ ell ∧ ell ≤ cap := ⟨mul_nonneg hv.1 hys,hCap⟩
  have hMono := TwoBaseline.cappedRebate_mono hb hb' (hB.trans hA)
  have hRoom' := hRoom.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hMono _) hρ)
  have hAdd := cappedRebate_add_credit hb hb' hρ ha hCap' hq he hm hRoom'
  rw [TwoBaseline.cappedRebate_at_small hb hb' hB] at hAdd
  have hQx := mul_le_mul_of_nonneg_right hq.2 hxs
  have hSlopes := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hρ hb) ha) hxs)
    (sub_nonneg.mpr hb')
  change _+q*ell-ρ*b*(2-b)*err ≤ _
  unfold u at hAdd
  nlinarith only [hAdd,hQx,hSlopes]


/-- Early unanimous pair members use the first segment up to the shared
breakpoint. The truncated prefix buys the uniform rectangular slope. -/
theorem early_unanimous_member_rebate {ρ a x xs : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (hxs : 0 ≤ xs) (hx : xs ≤ x)
    (hb' : (21/16:ℝ)*a ≤ 1) :
    let b := (21/16:ℝ)*a
    let X₀ := ρ*b*(2-b)*a
    X₀+X₀*((5/16)/max (5/16) x)*xs ≤ ρ*cappedRebate b (a*Real.exp xs) := by
  let b := (21/16:ℝ)*a
  change b ≤ 1 at hb'
  let X₀ := ρ*b*(2-b)*a
  let u := min xs (5/16)
  let t : ℝ := 5/16
  have hb : 0 ≤ b := by unfold b; positivity
  have hX : 0 ≤ X₀ := by
    unfold X₀
    exact mul_nonneg (mul_nonneg (mul_nonneg hρ hb) (by linarith only [hb'])) ha
  have ht : 0<t := by norm_num [t]
  have hMax : t ≤ max t x := le_max_left _ _
  have hm : 0 < max t x := ht.trans_le hMax
  have h₁ : t/max t x*xs ≤ xs := mul_le_of_le_one_left hxs ((div_le_one hm).2 hMax)
  have h₂ : t/max t x*xs ≤ t := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hm).2
    exact mul_le_mul_of_nonneg_left (hx.trans (le_max_right _ _)) ht.le
  have hU : t/max t x*xs ≤ u := le_min h₁ h₂
  have hu : a*(1+u) ≤ b := by
    have hu' : u ≤ t := min_le_right _ _
    unfold t at hu'
    unfold b
    have h' := mul_le_mul_of_nonneg_left hu' ha
    nlinarith only [h']
  have hMass : a*(1+u) ≤ a*Real.exp xs := mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl (min_le_left _ _)).trans (by
      rw [add_comm 1 xs]
      exact Real.add_one_le_exp xs)) ha
  have hMono := mul_le_mul_of_nonneg_left (TwoBaseline.cappedRebate_mono hb hb' hMass) hρ
  rw [TwoBaseline.cappedRebate_at_small hb hb' hu] at hMono
  have hExtra := mul_le_mul_of_nonneg_left hU hX
  change X₀+X₀*(t/max t x)*xs ≤ _
  unfold X₀ at *
  nlinarith only [hExtra,hMono]

/-- On late unanimous dates the ordinary clipped stage slope pays the
single shared-rival prefix, using the same rectangle allowance. -/
theorem late_unanimous_member_rebate {ρ a x xs q cap A : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hxs : 0 ≤ xs ∧ xs ≤ x)
    (hCap : x≤cap) (hq : 0 ≤ q ∧ q ≤ ρ*a*a) (hA : a ≤ A)
    (hRoom : q*cap ≤ ρ*(a^2*(3-2*a)-cappedRebate a A)) :
    ρ*a*(2-a)*a+q*xs ≤ ρ*cappedRebate a (a*Real.exp xs) := by
  have hRoom' := hRoom.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (TwoBaseline.cappedRebate_mono ha ha' hA) _) hρ)
  have hMass : a+a*xs-0 ≤ a*Real.exp xs := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp xs) ha
    nlinarith only [h]
  have h := cappedRebate_add_credit ha ha' hρ ha ⟨hxs.1,hxs.2.trans hCap⟩ hq le_rfl hMass hRoom'
  rw [TwoBaseline.cappedRebate_at_small ha ha' le_rfl,mul_zero,sub_zero] at h
  nlinarith only [h]

end SubadditiveProphet.Refined.ThreeRecords
