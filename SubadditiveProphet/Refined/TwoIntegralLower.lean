import SubadditiveProphet.Refined.TwoCrossWeight
import SubadditiveProphet.Refined.ComplementaryRegime

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset Filter Topology
noncomputable section
variable {k q : ℕ}

def pairWeight (W : Fin 2 → Construction.Path k q) : ℚ :=
  ∑ p ∈ goodComplementaryDates W, (Schedule.breakpoint p.1/k)*(Schedule.breakpoint p.2/k)

def finiteMaximumBreakpoint (k : ℕ) : ℝ := (21/16:ℝ)*(SubadditiveProphet.Schedule.r k:ℝ)

theorem finiteMaximumBreakpoint_tendsto : Tendsto finiteMaximumBreakpoint atTop (𝓝 maximumBreakpoint) := by
  have h : earlyFactor = (21/16:ℝ) := by norm_num [earlyFactor,window]
  rw [maximumBreakpoint,h]
  exact SubadditiveProphet.Schedule.tendsto_r.const_mul (21/16:ℝ)

theorem pairWeight_lower (C : ComplementaryRegime k) (W : Fin 2 → Construction.Path k q) :
    let e := (averageEarlyBreakpoint k:ℝ)
    let l := (averageLateBreakpoint k:ℝ)
    let x := ((synchronousDates W).card:ℝ)/k
    let cap := finiteMaximumBreakpoint k
    l^2+2*e*l-2*(e+l)*cap*x-cap^2/k ≤ (pairWeight W:ℝ) := by
  classical
  dsimp only
  let b (i : Fin k) := (Schedule.breakpoint i:ℝ)/k
  let c := finiteMaximumBreakpoint k/(k:ℝ)
  let r := (SubadditiveProphet.Schedule.r k:ℝ)
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by have := C.hk; omega)
  have hr : 0 ≤ r := by
    have h := (Rat.cast_le (K := ℝ)).mpr C.r_lower
    change _ ≤ r at h
    norm_num at h
    linarith only [h]
  have hc : 0 ≤ c := by unfold c finiteMaximumBreakpoint; exact div_nonneg (mul_nonneg (by norm_num) hr) hk.le
  have hb (i : Fin k) : b i ∈ Set.Icc 0 c := by
    refine ⟨div_nonneg (by exact_mod_cast (show (0:ℚ) ≤ Schedule.breakpoint i by have := (C.breakpoint i).1; linarith)) hk.le,?_⟩
    unfold b c
    apply div_le_div_of_nonneg_right _ hk.le
    have h := (Rat.cast_le (K := ℝ)).mpr (SubadditiveProphet.Schedule.a_le_r C.hk i)
    rw [Schedule.breakpoint]
    split_ifs with he
    · push_cast
      unfold finiteMaximumBreakpoint
      norm_num
      linarith only [h]
    · push_cast
      unfold finiteMaximumBreakpoint
      norm_num
      change (SubadditiveProphet.Schedule.a i:ℝ) ≤ (21/16:ℝ)*r
      change (SubadditiveProphet.Schedule.a i:ℝ) ≤ r at h
      linarith only [h,hr]
  have h := goodComplementaryDates_weight_lower W b c hb hc
  dsimp only at h
  have hE : (∑ i ∈ univ.filter Schedule.early, b i) = (averageEarlyBreakpoint k:ℝ) := by
    rw [averageEarlyBreakpoint_sum]
    simp only [b,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
  have hL : (∑ i ∈ univ \ univ.filter Schedule.early, b i) = (averageLateBreakpoint k:ℝ) := by
    rw [averageLateBreakpoint_sum]
    simp only [b,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
  rw [hE,hL] at h
  have hP : (∑ p ∈ goodComplementaryDates W, b p.1*b p.2) = (pairWeight W:ℝ) := by
    simp only [pairWeight,b,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast]
  rw [hP] at h
  rw [show 2*((averageEarlyBreakpoint k:ℝ)+(averageLateBreakpoint k:ℝ))*c*(synchronousDates W).card =
    2*((averageEarlyBreakpoint k:ℝ)+(averageLateBreakpoint k:ℝ))*finiteMaximumBreakpoint k*((synchronousDates W).card/(k:ℝ)) by
      unfold c; ring, show c^2*(k:ℝ) = (finiteMaximumBreakpoint k)^2/k by unfold c; field_simp [hk.ne']] at h
  exact h

theorem uniform_pair_weight_margin :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (W : Fin 2 → Construction.Path k q),
        complementaryCredit - ((synchronousDates W).card:ℝ)/k/500-err k ≤
          (44/1000:ℝ)*(SubadditiveProphet.Schedule.r k:ℝ)^2*(pairWeight W:ℝ) := by
  let rk (k : ℕ) := (SubadditiveProphet.Schedule.r k:ℝ)
  let e (k : ℕ) := (averageEarlyBreakpoint k:ℝ)
  let l (k : ℕ) := (averageLateBreakpoint k:ℝ)
  let c := finiteMaximumBreakpoint
  let P (k : ℕ) := (44/1000:ℝ)*(rk k)^2*((l k)^2+2*(e k)*(l k))
  let Q (k : ℕ) := (44/1000:ℝ)*(rk k)^2*(2*(e k+l k)*c k)
  let S (k : ℕ) := (44/1000:ℝ)*(rk k)^2*(c k)^2*(1/(k:ℝ))
  let P₀ := (44/1000:ℝ)*r^2*(lateMassIntegral^2+2*earlyMassIntegral*lateMassIntegral)
  let Q₀ := (44/1000:ℝ)*r^2*(2*(earlyMassIntegral+lateMassIntegral)*maximumBreakpoint)
  have hR : Tendsto rk atTop (𝓝 r) := SubadditiveProphet.Schedule.tendsto_r
  have he : Tendsto e atTop (𝓝 earlyMassIntegral) := averageEarlyBreakpoint_tendsto
  have hl : Tendsto l atTop (𝓝 lateMassIntegral) := averageLateBreakpoint_tendsto
  have hc := finiteMaximumBreakpoint_tendsto
  have hP : Tendsto P atTop (𝓝 P₀) :=
    ((hR.pow 2).const_mul (44/1000:ℝ)).mul ((hl.pow 2).add ((he.const_mul 2).mul hl))
  have hQ : Tendsto Q atTop (𝓝 Q₀) :=
    ((hR.pow 2).const_mul (44/1000:ℝ)).mul (((he.add hl).const_mul 2).mul hc)
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa only [mul_zero] using (((hR.pow 2).const_mul (44/1000:ℝ)).mul (hc.pow 2)).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  let err (k : ℕ) := |P k-P₀|+|Q k-Q₀|+S k
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using ((hP.sub_const P₀).abs.add (hQ.sub_const Q₀).abs).add hS
  refine ⟨err,hErr,?_⟩
  filter_upwards [eventual_complementaryRegime] with k C q W
  let x := ((synchronousDates W).card:ℝ)/k
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by have := C.hk; omega)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast (show (synchronousDates W).card ≤ k by
    simpa only [card_univ,Fintype.card_fin] using card_le_univ (synchronousDates W)))
  have hn := mul_le_mul_of_nonneg_left (pairWeight_lower C W) (show 0 ≤ (44/1000:ℝ)*(rk k)^2 by positivity)
  have hLower : P k-Q k*x-S k ≤ (44/1000:ℝ)*(rk k)^2*(pairWeight W:ℝ) := by
    apply le_trans _ hn
    apply le_of_eq
    unfold P Q S e l c x
    ring
  have hMargin : complementaryCredit < x/500+P₀-Q₀*x := by
    have h := complementary_small_overlap_margin hx
    unfold P₀ Q₀
    nlinarith only [h]
  have hP' := neg_abs_le (P k-P₀)
  have hQ' := mul_le_mul_of_nonneg_right (le_abs_self (Q k-Q₀)) hx
  have hx' := mul_le_of_le_one_right (abs_nonneg (Q k-Q₀)) hx₁
  change complementaryCredit-x/500-err k ≤ _
  unfold err
  nlinarith only [hLower,hMargin,hP',hQ',hx']

end
end SubadditiveProphet.Refined.TwoBaseline
