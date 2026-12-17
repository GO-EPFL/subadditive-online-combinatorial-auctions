import SubadditiveProphet.Refined.TwoClock
import SubadditiveProphet.Refined.TwoMassLower
import SubadditiveProphet.Refined.TwoRebate
import SubadditiveProphet.Refined.TwoFiniteCover

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset CommonPartition
open Construction (sliceMass)
open SubadditiveProphet.Schedule (w)
variable {k q : ℕ}

private theorem cast_effectiveRebate (i : Fin k) (col : Column k q)
    (B : Finset (Good k q)) :
    (effectiveRebate i col B : ℝ) =
      (SubadditiveProphet.Schedule.lam i : ℝ) *
        cappedRebate (Schedule.breakpoint i : ℝ) (sliceMass i col B : ℝ) := by
  let b := Schedule.breakpoint i
  let v := sliceMass i col B
  have hv : 0 ≤ v := by unfold v sliceMass; positivity
  have h : Schedule.normalizedRebate i v ≤ v := by
    have hh : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
    change min (b*(2-b)*v) _ ≤ v
    exact (min_le_left _ _).trans (mul_le_of_le_one_left hv hh)
  change ((SubadditiveProphet.Schedule.lam i * min (Schedule.normalizedRebate i v) v : ℚ) : ℝ) = _
  rw [min_eq_left h]
  simp only [Schedule.normalizedRebate, Schedule.plateau, cappedRebate]
  push_cast
  exact rfl

/-- A uniform error in the stage rate or room left to the plateau is paid once.
A shortfall in the actual mass is priced at the maximum local slope. -/
theorem approximate_prefix_rebate {b R u a l earned mass removed error : ℝ}
    (hb : 0 ≤ b ∧ b ≤ 1) (hR : 0 ≤ R) (ha : 0 ≤ a) (hu : u ≤ b)
    (hl : 0 ≤ l) (hrem : 0 ≤ removed) (hm : u+a*l-removed ≤ mass)
    (hRate : earned ≤ R*b*a*l+error) (hRoom : earned ≤ R*b^2*(1-b)+error) :
    R*b*(2-b)*u + earned - R*b*(2-b)*removed - error ≤ R*cappedRebate b mass := by
  have h0 : 0 ≤ b*(2-b) := mul_nonneg hb.1 (by linarith only [hb.2])
  have hSlope : b ≤ b*(2-b) := by nlinarith only [mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
  have hSlope' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hSlope (mul_nonneg ha hl)) hR
  have hM : u+a*l ≤ mass+removed := by linarith only [hm]
  have hmono := mul_le_mul_of_nonneg_left (cappedRebate_mono hb.1 hb.2 hM) hR
  have hL := mul_le_mul_of_nonneg_left (cappedRebate_lipschitz hb.1 hb.2 (le_add_of_nonneg_right (a := mass) hrem)) hR
  have hMain : R*b*(2-b)*u + earned - error ≤ R*cappedRebate b (u+a*l) := by
    unfold cappedRebate
    rw [mul_min_of_nonneg _ _ hR,mul_min_of_nonneg _ _ hR]
    refine le_min ?_ (le_min ?_ ?_)
    · nlinarith only [hRate,hSlope']
    · have h := mul_nonneg (mul_nonneg (mul_nonneg hR hb.1) (sub_nonneg.mpr hb.2)) (sub_nonneg.mpr hu)
      nlinarith only [hRate,h]
    · have h := mul_le_mul_of_nonneg_left hu (mul_nonneg hR h0)
      nlinarith only [hRoom,h]
  nlinarith only [hMain,hmono,hL]

set_option maxHeartbeats 1500000 in
/-- The enlarged early piece pays the ordinary rebate at the shifted
breakpoint and the prefix increment, minus the coincidence erasure. -/
theorem early_rebate_lower (hk : 1 < k) (hK : 16 ∣ k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i ≠ twoPaths R j i) (hi : Schedule.early i)
    {earned error : ℝ}
    (hRate : earned ≤ (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.breakpoint i:ℝ)*
      (SubadditiveProphet.Schedule.a i:ℝ)*((priorOverlap (twoPaths R j) (twoPaths R j.rev) i:ℝ)/k)+error)
    (hRoom : earned ≤ (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.breakpoint i:ℝ)^2*
      (1-(Schedule.breakpoint i:ℝ))+error) :
    let W := twoPaths R
    let b : ℝ := Schedule.breakpoint i
    let a : ℝ := SubadditiveProphet.Schedule.a i
    let lam : ℝ := SubadditiveProphet.Schedule.lam i
    lam*b^2*(2-b) + earned -
      ((earlySharedDates W).card:ℝ)/k * (lam*b*(2-b)*a) - 10/(k:ℝ) - error ≤
        (effectiveRebate i (W j i) ((baselinePieces R S j).piece i):ℝ) := by
  dsimp only
  let W := twoPaths R
  let b : ℝ := Schedule.breakpoint i
  let a : ℝ := SubadditiveProphet.Schedule.a i
  let lam : ℝ := SubadditiveProphet.Schedule.lam i
  let ell : ℝ := (priorOverlap (W j) (W j.rev) i:ℝ)/k
  let e : ℝ := ((earlySharedDates W).card:ℝ)/k
  let v : ℝ := sliceMass i (W j i) ((baselinePieces R S j).piece i)
  have ha : 0 ≤ a := by
    change 0 ≤ ((w k^k * w k^i.val : ℚ):ℝ)
    exact_mod_cast mul_nonneg (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
      (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
  have hbq := Schedule.breakpoint_bounds hk hr i
  have hb : 0 ≤ b ∧ b ≤ 1/2 := by
    unfold b
    constructor
    · exact_mod_cast hbq.1
    · have h := (Rat.cast_le (K := ℝ)).mpr hbq.2
      push_cast at h
      exact h
  have hR : 0 ≤ lam ∧ lam ≤ 1 := by
    unfold lam
    constructor <;> exact_mod_cast (by first |
      exact (SubadditiveProphet.Schedule.lam_mem i).1 |
      exact (SubadditiveProphet.Schedule.lam_mem i).2)
  have he := congrArg (fun x : ℚ => (x:ℝ))
    (cleanEarly_budget_exact (by omega) hK W)
  push_cast at he
  change ((cleanEarlyDates W).card:ℝ)/k+e = 5/16 at he
  have hMass := (Rat.cast_le (K := ℝ)).mpr (finiteEarly_baseline_mass_lower hk R S j i hcol hi)
  push_cast at hMass
  change a*(1+((cleanEarlyDates W).card:ℝ)/k+ell)-10/(k:ℝ) ≤ v at hMass
  have hbEq : b = a*(1+5/16) := by
    unfold b Schedule.breakpoint
    rw [if_pos hi]
    push_cast
    unfold a
    ring
  have hMass' : b+a*ell-(a*e+10/(k:ℝ)) ≤ v := by
    rw [hbEq]
    nlinarith only [hMass,congrArg (fun x : ℝ => a*x) he]
  have hRem : 0 ≤ a*e+10/(k:ℝ) := by unfold e; positivity
  have h := approximate_prefix_rebate (u := b) ⟨hb.1,by linarith only [hb.2]⟩ hR.1 ha le_rfl
    (show 0 ≤ ell by unfold ell; positivity) hRem hMass' hRate hRoom
  have hSlope0 : 0 ≤ b*(2-b) := mul_nonneg hb.1 (by linarith only [hb.2])
  have hSlope1 : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
  have hFactor : lam*(b*(2-b)) ≤ 1 :=
    (mul_le_of_le_one_left hSlope0 hR.2).trans hSlope1
  have hErr := mul_le_of_le_one_left (show 0 ≤ 10/(k:ℝ) by positivity) hFactor
  rw [cast_effectiveRebate i _ _]
  change lam*b^2*(2-b)+earned-e*(lam*b*(2-b)*a)-10/(k:ℝ)-error ≤ lam*cappedRebate b v
  nlinarith only [h,hErr]


noncomputable section

private theorem exact_prefix_fraction (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    (priorOverlap (W j) (W j.rev) i:ℝ)/k = prefixFraction (synchronousDates W) i := by
  have h : (Iio i).filter (fun d => W j d = W j.rev d) =
      (synchronousDates W).filter (· < i) := by
    ext d
    simp only [mem_filter,mem_Iio]
    rw [and_comm, eq_comm, reverse_eq_iff j d]
  simp only [priorOverlap,Construction.pairCoincidenceCount,prefixFraction,h]

def onGridFactor (i : Fin k) : ℝ := if Schedule.early i then earlyFactor else 1

def onGridX0 (i : Fin k) : ℝ := Schedule.firstBasicRebate i

def onGridX (i : Fin k) : ℝ := onGridFactor i * onGridX0 i

def onGridSlope (i : Fin k) : ℝ :=
  (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.breakpoint i:ℝ)*(SubadditiveProphet.Schedule.a i:ℝ)

def onGridRoom (i : Fin k) : ℝ :=
  (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.breakpoint i:ℝ)^2*(1-(Schedule.breakpoint i:ℝ))

theorem onGridFactor_mul_a (i : Fin k) :
    (Schedule.breakpoint i : ℝ) = onGridFactor i*(SubadditiveProphet.Schedule.a i:ℝ) := by
  unfold Schedule.breakpoint onGridFactor
  split_ifs
  all_goals try push_cast
  all_goals try ring_nf
  all_goals norm_num [earlyFactor,window]

theorem onGridX0_eq (i : Fin k) : onGridX0 i =
    (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.breakpoint i:ℝ)*
      (2-(Schedule.breakpoint i:ℝ))*(SubadditiveProphet.Schedule.a i:ℝ) := by
  unfold onGridX0 Schedule.firstBasicRebate
  push_cast
  ring

private theorem basic_rebate_lower (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (j : Fin 2) (i : Fin k) {earned error : ℝ}
    (hRate : earned ≤ onGridSlope i * prefixFraction (synchronousDates (twoPaths R)) i + error)
    (hRoom : earned ≤ onGridRoom i + error)
    (hMass : (SubadditiveProphet.Schedule.a i:ℝ) * (1+prefixFraction (synchronousDates (twoPaths R)) i) - 12/(k:ℝ) ≤
      (sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i):ℝ)) :
    onGridX0 i + earned - 12/(k:ℝ) - error ≤
      (effectiveRebate i (twoPaths R j i) ((baselinePieces R S j).piece i):ℝ) := by
  let b : ℝ := Schedule.breakpoint i
  let a : ℝ := SubadditiveProphet.Schedule.a i
  let lam : ℝ := SubadditiveProphet.Schedule.lam i
  let ell := prefixFraction (synchronousDates (twoPaths R)) i
  let v : ℝ := sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i)
  have ha : 0 ≤ a := by
    change 0 ≤ ((w k^k * w k^i.val : ℚ):ℝ)
    exact_mod_cast mul_nonneg (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
      (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
  have hbq := Schedule.breakpoint_bounds hk hr i
  have hb : 0 ≤ b ∧ b ≤ 1/2 := by
    unfold b
    constructor
    · exact_mod_cast hbq.1
    · have h := (Rat.cast_le (K := ℝ)).mpr hbq.2
      push_cast at h
      exact h
  have hab : a ≤ b := by
    rw [show b = onGridFactor i * a from onGridFactor_mul_a i]
    apply le_mul_of_one_le_left ha
    unfold onGridFactor
    split_ifs <;> norm_num [earlyFactor,window]
  have hR : 0 ≤ lam ∧ lam ≤ 1 := by
    unfold lam
    constructor
    · exact_mod_cast (SubadditiveProphet.Schedule.lam_mem i).1
    · exact_mod_cast (SubadditiveProphet.Schedule.lam_mem i).2
  have hRem : 0 ≤ 12/(k:ℝ) := by positivity
  have hMass' : a+a*ell-12/(k:ℝ) ≤ v := by
    change a*(1+ell)-12/(k:ℝ) ≤ v at hMass
    linarith only [hMass]
  have h := approximate_prefix_rebate (u := a) ⟨hb.1,by linarith only [hb.2]⟩ hR.1 ha hab
    (show 0 ≤ ell by unfold ell prefixFraction; positivity) hRem hMass' hRate hRoom
  have hSlope0 : 0 ≤ b*(2-b) := mul_nonneg hb.1 (by linarith only [hb.2])
  have hSlope1 : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
  have hFactor : lam*(b*(2-b)) ≤ 1 := (mul_le_of_le_one_left hSlope0 hR.2).trans hSlope1
  have hErr := mul_le_of_le_one_left hRem hFactor
  rw [onGridX0_eq,cast_effectiveRebate i _ _]
  change lam*b*(2-b)*a+earned-12/(k:ℝ)-error ≤ lam*cappedRebate b v
  nlinarith only [h,hErr]

set_option maxHeartbeats 2000000 in
theorem distinct_stage_bound (hk : 1 < k) (hK : 16 ∣ k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (i : Fin k) (hi : i ∉ synchronousDates (twoPaths R))
    {earned error : ℝ}
    (hRate : earned ≤ onGridSlope i*prefixFraction (synchronousDates (twoPaths R)) i+error)
    (hRoom : earned ≤ onGridRoom i+error) :
    2*onGridX i - (if Schedule.early i then 2*((earlySharedDates (twoPaths R)).card:ℝ)/k*onGridX0 i else 0) +
       2*earned - 24/(k:ℝ)-2*error ≤ (stagePairRebate R ∅ i:ℝ) := by
  have each (j : Fin 2) :
      onGridX i - (if Schedule.early i then ((earlySharedDates (twoPaths R)).card:ℝ)/k*onGridX0 i else 0) +
        earned-12/(k:ℝ)-error ≤
      (effectiveRebate i (twoPaths R j i) ((baselinePieces R ∅ j).piece i):ℝ) := by
    have hcol : twoPaths R j.rev i ≠ twoPaths R j i := fun h => hi ((reverse_eq_iff j i).mp h)
    by_cases he : Schedule.early i
    · have hRate' := hRate
      rw [← exact_prefix_fraction (twoPaths R) j i] at hRate'
      have h := early_rebate_lower hk hK hr R ∅ j i hcol he hRate' hRoom
      dsimp only at h
      rw [if_pos he,onGridX,onGridX0_eq,← mul_assoc,← mul_assoc,← mul_assoc]
      rw [mul_comm (onGridFactor i) (SubadditiveProphet.Schedule.lam i:ℝ),
        mul_assoc (SubadditiveProphet.Schedule.lam i:ℝ) (onGridFactor i),
        show onGridFactor i * (Schedule.breakpoint i:ℝ) =
          (Schedule.breakpoint i:ℝ)*onGridFactor i by ring]
      have hx : onGridFactor i*(SubadditiveProphet.Schedule.a i:ℝ) = (Schedule.breakpoint i:ℝ) :=
        (onGridFactor_mul_a i).symm
      have he12 : 10/(k:ℝ) ≤ 12/(k:ℝ) := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
      nlinarith only [h,he12,congrArg (fun x : ℝ => (SubadditiveProphet.Schedule.lam i:ℝ)*(Schedule.breakpoint i:ℝ)*
        (2-(Schedule.breakpoint i:ℝ))*x) hx]
    · have hM := (Rat.cast_le (K := ℝ)).mpr (finiteLate_baseline_mass_lower hk R ∅ j i hcol he)
      push_cast at hM
      rw [exact_prefix_fraction] at hM
      have h := basic_rebate_lower hk hr R ∅ j i hRate hRoom hM
      simpa [he,onGridX,onGridFactor] using h
  unfold stagePairRebate
  rw [Fin.sum_univ_two]
  push_cast
  by_cases he : Schedule.early i
  · simp only [he,if_true,div_eq_mul_inv] at each ⊢
    nlinarith only [each 0,each 1]
  · simp only [he,if_false,div_eq_mul_inv] at each ⊢
    nlinarith only [each 0,each 1]

theorem shared_stage_bound (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : Fin 2 → RegularRecord k q) (i : Fin k) (hi : i ∈ synchronousDates (twoPaths R))
    {earned error : ℝ}
    (hRate : earned ≤ onGridSlope i*prefixFraction (synchronousDates (twoPaths R)) i+error)
    (hRoom : earned ≤ onGridRoom i+error) :
    2*onGridX0 i + 2*earned - 24/(k:ℝ)-2*error - (synchronousPrice R:ℝ) ≤
      (synchronousGain R i:ℝ) := by
  let S := synchronousDates (twoPaths R)
  have each (j : Fin 2) := by
    have h := (Rat.cast_le (K := ℝ)).mpr
      (finiteShared_baseline_mass_lower hk R S j i ((reverse_eq_iff j i).mpr hi) hi)
    push_cast at h
    rw [exact_prefix_fraction] at h
    exact basic_rebate_lower hk hr R S j i hRate hRoom h
  unfold synchronousGain stagePairRebate
  rw [Fin.sum_univ_two]
  push_cast
  simp only [S,div_eq_mul_inv] at each ⊢
  nlinarith only [each 0,each 1]

end

end SubadditiveProphet.Refined.TwoBaseline
