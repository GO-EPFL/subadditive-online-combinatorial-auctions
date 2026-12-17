import SubadditiveProphet.Refined.ThreeUniformStageMass
import SubadditiveProphet.Refined.ThreeStageRebate

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction

variable {k q : ℕ}

theorem offered_empty_sharedAndOne (R : SalesRecord k q) (i : Fin k)
    (shared other : Construction.Path k q) :
    offeredPiece R i (.sharedAndOneDate shared other ∅) = offeredPiece R i (.one other) := by
  ext x
  simp [mem_offeredPiece,Refined.RivalPiece.accepts]

/-- The mixed-pair member's actual rebate contains the shared-prefix and
pair-prefix credits and the optional extension. An empty extension covers
the ordinary one-rival offer, including late dates. -/
theorem uniform_mixed_member_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (shared other : Construction.Path k q)
        (i : Fin k) (E F : Finset (Fin k)),
        other i ≠ R.witness i → i ∉ E → (∀ d ∈ E, shared d=other d) →
        (∀ d ∈ F, Function.Injective fun j : Fin 3 => (![R.witness,shared,other] j) d) →
        ∀ xs ys v q₀ cap : ℝ,
        let s : ℝ := i.val/(k:ℝ)
        let a := r*Real.exp (-s)
        let b := fourDateFactor (decide (Schedule.early i))*a
        let ρ := r*Real.exp s
        let A := a*(2-r)
        let L : ℝ := (F.card:ℝ)/k
        let extra := L*r*Real.exp ((E.card:ℝ)/k)
        xs+ys=overlapLength R.witness other (Iio i) →
        0 ≤ xs → 0 ≤ ys → (0 ≤ v ∧ v ≤ 1) → xs+v*ys≤cap → b≤A →
        (0 ≤ q₀ ∧ q₀≤ρ*b*a) →
        q₀*cap≤ρ*(b^2*(3-2*b)-cappedRebate b A) →
        (F=∅ ∨ a*(1+xs+extra)≤b) →
        ρ*b*(2-b)*a+q₀*(xs+v*ys)+ρ*b*(2-b)*a*extra-e k ≤
          (effectiveRebate i (R.witness i) (offeredPiece R i (.sharedAndOneDate shared other F)):ℝ) := by
  obtain ⟨em,hem,hMass⟩ := uniform_offered_mixed_pair_mass_lower
  obtain ⟨er,her,hRebate⟩ := uniform_offer_rebate_comparison
  let e (k : ℕ) := em k+er k
  refine ⟨e,by simpa only [e,add_zero] using hem.add her,?_⟩
  filter_upwards [hMass,hRebate,eventually_ge_atTop 1] with k hM hR hk
  refine ⟨add_nonneg hM.1 hR.1,?_⟩
  intro q R shared other i E F ho hi hShared hClean xs ys v q₀ cap
  dsimp only
  let s : ℝ := i.val/(k:ℝ)
  let a := r*Real.exp (-s)
  let V := fourDateFactor (decide (Schedule.early i))
  let b := V*a
  let ρ := r*Real.exp s
  let A := a*(2-r)
  let L : ℝ := (F.card:ℝ)/k
  let extra := L*r*Real.exp ((E.card:ℝ)/k)
  let m := a*Real.exp (xs+ys)+a*extra
  intro hOverlap hxs hys hv hCap hA hq hRoom hFirst
  change b≤A at hA
  change 0≤q₀ ∧ q₀≤ρ*b*a at hq
  change q₀*cap≤ρ*(b^2*(3-2*b)-cappedRebate b A) at hRoom
  change F=∅ ∨ a*(1+xs+extra)≤b at hFirst
  have hMass := hM.2 q R shared other i E F ho hi hShared hClean
  let piece := offeredPiece R i (.sharedAndOneDate shared other F)
  change a*Real.exp (overlapLength R.witness other (Iio i))+
    L*(a*r*Real.exp ((E.card:ℝ)/k))-em k ≤ (sliceMass i (R.witness i) piece:ℝ) at hMass
  rw [← hOverlap] at hMass
  have hm : m-em k ≤ (sliceMass i (R.witness i) piece:ℝ) := by unfold m extra; nlinarith only [hMass]
  have hR' := hR.2 q R i (.sharedAndOneDate shared other F) m (em k) hM.1 hm
  change ρ*cappedRebate b m-er k-em k ≤ (effectiveRebate i (R.witness i) piece:ℝ) at hR'
  have hs : 0 ≤ s := by unfold s; positivity
  have hρ : 0 ≤ ρ := by unfold ρ r; positivity
  have hV : 1 ≤ V ∧ V ≤ 21/16 := by unfold V fourDateFactor; split_ifs <;> norm_num [earlyFactor,window]
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 3/8 := by linarith only [r_coarse.2]
  have ha : 0 ≤ a := mul_nonneg hr0 (Real.exp_pos _).le
  have hab : a ≤ b := le_mul_of_one_le_left ha hV.1
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    have hA' := mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    have h := mul_le_mul hV.2 (hA'.trans hr1) ha (by norm_num : (0:ℝ) ≤ 21/16)
    exact ⟨ha.trans hab,by unfold b; linarith only [h]⟩
  have hNom : ρ*b*(2-b)*a+q₀*(xs+v*ys)+ρ*b*(2-b)*a*extra ≤ ρ*cappedRebate b m := by
    rcases hFirst with hEmpty | hFirst
    · have hZero : extra=0 := by simp [extra,L,hEmpty]
      have hMono := TwoBaseline.cappedRebate_mono hb.1 hb.2 (hab.trans hA)
      have hRoom' := hRoom.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hMono _) hρ)
      have hEll : 0 ≤ xs+v*ys := add_nonneg hxs (mul_nonneg hv.1 hys)
      have hVsmall := mul_le_of_le_one_left hys hv.2
      have h' := (Real.add_one_le_exp (xs+ys))
      have hMass' : a+a*(xs+v*ys) ≤ m := by
        have hh := mul_le_mul_of_nonneg_left h' ha
        have hys' := mul_le_mul_of_nonneg_left hVsmall ha
        unfold m
        rw [hZero,mul_zero,add_zero]
        nlinarith only [hh,hys']
      have h := cappedRebate_add_credit hb.1 hb.2 hρ ha ⟨hEll,hCap⟩ hq
        (show 0≤(0:ℝ) from le_rfl) (show a+a*(xs+v*ys)-0≤m by simpa using hMass') hRoom'
      rw [TwoBaseline.cappedRebate_at_small hb.1 hb.2 hab] at h
      rw [hZero]
      nlinarith only [h]
    · have h := mixed_pair_stage_credit hb.1 hb.2 hρ ha hxs hys hv hFirst hA
        (show v*ys≤cap by linarith only [hxs,hCap]) hq hRoom (show 0≤(0:ℝ) from le_rfl)
        (show a*Real.exp (xs+ys)+a*extra-0≤m by simp [m])
      nlinarith only [h]
  change ρ*b*(2-b)*a+q₀*(xs+v*ys)+ρ*b*(2-b)*a*extra-e k ≤ _
  unfold e
  linarith only [hNom,hR']

end SubadditiveProphet.Refined.ThreeRecords
