import SubadditiveProphet.Refined.ThreeUniformStageMass
import SubadditiveProphet.Refined.ThreeStageRebate

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction

variable {k q : ℕ}

theorem offered_empty_twoDates (R : SalesRecord k q) (i : Fin k) (r₁ r₂ : Construction.Path k q) :
    offeredPiece R i (.twoDates r₁ r₂ ∅) = offeredPiece R i (.two r₁ r₂) := by
  ext x
  simp [mem_offeredPiece,Refined.RivalPiece.accepts]

/-- A two-rival choice pays its real baseline, admissible prefix increment,
and the selected clean-triple section. This also covers the ordinary
two-rival piece by taking the section empty. -/
theorem uniform_selected_two_rival_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (r₁ r₂ : Construction.Path k q) (i : Fin k)
        (F : Finset (Fin k × Fin k)),
        r₁ i ≠ R.witness i → r₂ i ≠ R.witness i →
        (∀ p ∈ F, (Function.Injective fun j : Fin 3 => (![R.witness,r₁,r₂] j) p.1) ∧
          (Function.Injective fun j : Fin 3 => (![R.witness,r₁,r₂] j) p.2)) →
        ∀ v z q₀ cap d : ℝ,
        let s : ℝ := i.val/(k:ℝ)
        let a := r*Real.exp (-s)
        let b := fourDateFactor (decide (Schedule.early i))*a
        let ρ := r*Real.exp s
        let l₁ := overlapLength R.witness r₁ (Iio i)
        let l₂ := overlapLength R.witness r₂ (Iio i)
        let σ := overlapLength r₁ r₂ univ
        let xs := commonLength R.witness r₁ r₂ (Iio i)
        let ell := (1+v)*xs+v*(l₁+l₂-2*xs)
        let u := a*(2-r*Real.exp σ)
        let Y := ρ*cappedRebate b (a*(2-r))
        let extra := ((F.card:ℝ)/(k:ℝ)^2)*(r^2*Real.exp (-s))
        σ+l₂-xs ≤ z → 0 ≤ v → v ≤ 1-r*Real.exp z → ell ≤ cap →
        0 ≤ q₀ ∧ q₀ ≤ ρ*b*a →
        q₀*cap ≤ ρ*(b^2*(3-2*b))-Y →
        Y-d*(Real.exp σ-1) ≤ ρ*cappedRebate b u →
        (F=∅ ∨ u+a*ell+extra≤b*(2-b)) →
        Y-d*(Real.exp σ-1)+q₀*ell+ρ*b*extra-e k ≤
          (effectiveRebate i (R.witness i) (offeredPiece R i (.twoDates r₁ r₂ F)):ℝ) := by
  obtain ⟨em,hem,hMass⟩ := uniform_offered_twoDates_mass_lower
  obtain ⟨er,her,hRebate⟩ := uniform_offer_rebate_comparison
  let e (k : ℕ) := em k+er k
  refine ⟨e,by simpa only [e,add_zero] using hem.add her,?_⟩
  filter_upwards [hMass,hRebate,eventually_ge_atTop 1] with k hM hR hk
  refine ⟨add_nonneg hM.1 hR.1,?_⟩
  intro q R r₁ r₂ i F hr₁ hr₂ hF v z q₀ cap d
  dsimp only
  let s : ℝ := i.val/(k:ℝ)
  let a := r*Real.exp (-s)
  let V := fourDateFactor (decide (Schedule.early i))
  let b := V*a
  let ρ := r*Real.exp s
  let l₁ := overlapLength R.witness r₁ (Iio i)
  let l₂ := overlapLength R.witness r₂ (Iio i)
  let σ := overlapLength r₁ r₂ univ
  let xs := commonLength R.witness r₁ r₂ (Iio i)
  let ell := (1+v)*xs+v*(l₁+l₂-2*xs)
  let u := a*(2-r*Real.exp σ)
  let Y := ρ*cappedRebate b (a*(2-r))
  let extra := ((F.card:ℝ)/(k:ℝ)^2)*(r^2*Real.exp (-s))
  let mass := nominalTwoMass R.witness r₁ r₂ i+extra
  intro hBound hv hv' hCap hq hRoom hStart hSection
  change σ+l₂-xs ≤ z at hBound
  change ell ≤ cap at hCap
  change 0 ≤ q₀ ∧ q₀ ≤ ρ*b*a at hq
  change q₀*cap ≤ ρ*(b^2*(3-2*b))-Y at hRoom
  change Y-d*(Real.exp σ-1) ≤ ρ*cappedRebate b u at hStart
  change F=∅ ∨ u+a*ell+extra≤b*(2-b) at hSection
  have hC := hM.2 q R r₁ r₂ i F hr₁ hr₂ hF
  have hR' := hR.2 q R i (.twoDates r₁ r₂ F) mass (em k) hM.1 hC
  change ρ*cappedRebate b mass-er k-em k ≤
    (effectiveRebate i (R.witness i) (offeredPiece R i (.twoDates r₁ r₂ F)):ℝ) at hR'
  have hs : 0 ≤ s := by unfold s; positivity
  have hρ : 0 ≤ ρ := by unfold ρ r; positivity
  have hV : 0 ≤ V ∧ V ≤ 21/16 := by unfold V fourDateFactor; split_ifs <;> norm_num [earlyFactor,window]
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 3/8 := by linarith only [r_coarse.2]
  have ha : 0 ≤ a := mul_nonneg hr0 (Real.exp_pos _).le
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    have hA' := mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    have h := mul_le_mul hV.2 (hA'.trans hr1) ha (by norm_num : (0:ℝ) ≤ 21/16)
    exact ⟨mul_nonneg hV.1 ha,by unfold b; linarith only [h]⟩
  have hxs : 0 ≤ xs := by unfold xs commonLength; positivity
  have hl₁ : xs≤l₁ := by
    unfold xs l₁ commonLength overlapLength
    exact div_le_div_of_nonneg_right (by exact_mod_cast priorTriple_le_leftPair R.witness r₁ r₂ i)
      (Nat.cast_nonneg k)
  have hl₂ : xs≤l₂ := by
    unfold xs l₂ commonLength overlapLength
    exact div_le_div_of_nonneg_right (by exact_mod_cast priorTriple_le_rightPair R.witness r₁ r₂ i)
      (Nat.cast_nonneg k)
  have hσ : 0 ≤ σ := by unfold σ overlapLength; positivity
  have hEll : 0 ≤ ell := by
    unfold ell
    exact add_nonneg (mul_nonneg (by linarith only [hv]) hxs)
      (mul_nonneg hv (by linarith only [hl₁,hl₂]))
  have hLow := mul_le_mul_of_nonneg_left (two_rival_overlap_mass hr0 hxs hl₁ hl₂ hBound hv hv') ha
  have hm : u+a*ell+extra ≤ mass := by
    unfold u ell mass nominalTwoMass
    nlinarith only [hLow]
  have hRNom : Y-d*(Real.exp σ-1)+q₀*ell+ρ*b*extra ≤ ρ*cappedRebate b mass := by
    rcases hSection with hEmpty | hSection
    · have h0 : extra=0 := by simp [extra,hEmpty]
      have hm' : a*(Real.exp l₁+Real.exp l₂-r*Real.exp (σ+l₁+l₂-xs))-0 ≤ mass := by
        change a*(Real.exp l₁+Real.exp l₂-r*Real.exp (σ+l₁+l₂-xs))-0 ≤
          a*(Real.exp l₁+Real.exp l₂-r*Real.exp (σ+l₁+l₂-xs))+extra
        rw [h0,sub_zero,add_zero]
      have h := two_rival_stage_credit hb.1 hb.2 hρ ha hr0 hσ hxs hl₁ hl₂ hBound hv hv' hCap hq le_rfl hm'
        (by unfold Y at hRoom; nlinarith only [hRoom]) hStart
      rw [h0]
      unfold Y
      nlinarith only [h]
    · have h := near_selector_rebate hb.1 hb.2 hρ ha hEll
        (show 0 ≤ extra by unfold extra; positivity [hr0]) hq.2 hSection le_rfl (by simpa using hm)
      linarith only [h,hStart]
  change Y-d*(Real.exp σ-1)+q₀*ell+ρ*b*extra-e k ≤ _
  unfold e
  linarith only [hRNom,hR']

end SubadditiveProphet.Refined.ThreeRecords
