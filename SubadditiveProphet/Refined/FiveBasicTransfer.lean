import SubadditiveProphet.Refined.FiveFinitePremium
import SubadditiveProphet.Budgets.FiveHitUniform
import SubadditiveProphet.Refined.Prophet

namespace SubadditiveProphet.Refined.Five

open Finset Filter Topology CommonPartition Budgets
open Construction (inventoryMass nearJointHitGoods jointHitGoods wholeHitProbability_inventory)

noncomputable section

/-- The scalar certificate covers only feasible profiles in the small-unanimity region. -/
def FiveSmallScalarBound : Prop :=
  ∀ {x z s m : ℝ}, x ∈ Set.Icc 0 (26/100) → z ∈ Set.Icc 0 1 → s ∈ Set.Icc 0 1 → m ∈ Set.Icc 0 1 →
    x+3*z/5 ≤ s → x+z/3 ≤ m → m ≤ s → x+z ≤ 1 → baseCover < budget x z s m

private theorem residual_eq (x z s m : ℝ) :
    residualHitLower x z s m = max (nearHitLower 5 x) (max (fivePairedBudget x s m) (fiveSharedBudget x z)) := by
  let u := Real.exp (-x)
  let q := r/u
  let P := (1-q)*pairJoint q x s*pairJoint q x m
  let H := 1-Real.exp (-z)-5*q*(1-Real.exp (-z/5))
  have hu : 0 < u := Real.exp_pos _
  have hq : u*q=r := by unfold q; field_simp
  have hP : 1-u+u*P = fivePairedBudget x s m := by
    unfold P q fivePairedBudget fivePairHit pairJoint u
    ring
  have hH : 1-u+u*H = fiveSharedBudget x z := by
    change 1-u+u*(1-Real.exp (-z)-5*q*(1-Real.exp (-z/5))) =
      1-u*Real.exp (-z)-5*r*(1-Real.exp (-z/5))
    linear_combination (-5*(1-Real.exp (-z/5)))*hq
  change max (nearHitLower 5 x) (1-u+u*max P H) = _
  rw [mul_max_of_nonneg _ _ hu.le,add_max,hP,hH]

/-- Transfer the small-overlap scalar certificate to five records with the
near-hit condition, using the actual finite weighted rebates. -/
theorem uniform_five_small_basic_budget (scalar : FiveSmallScalarBound) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, 16 ∣ k → ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (W : ι → Construction.Path k q), J.card = 5 →
        ((unanimousDates J W).card:ℝ)/k ≤ 26/100 →
        baseCover < (inventoryMass (nearJointHitGoods J W):ℝ) →
        baseCover-e k ≤ (basicBudget hk J W J:ℝ) := by
  obtain ⟨a,ha,hA⟩ := uniform_premium_sum_lower
  obtain ⟨b,hb,hB⟩ := uniform_five_hit_bounds
  obtain ⟨d,hd,hD⟩ := Budgets.uniform_harris_hit_of_near_target 5 baseCover
  let ep (k : ℕ) : ℝ := |(baseOpeningOnGrid k:ℝ)-baseOpening|
  let ec (k : ℕ) : ℝ := |(SubadditiveProphet.Schedule.c k:ℝ)-c|
  have hp : Tendsto ep atTop (𝓝 0) := by
    have h := (openingOnGrid_tendsto.sub_const complementaryCredit).sub_const baseOpening
    simpa [ep,opening,baseOpeningOnGrid,cast_finiteCredit] using h.abs
  have hc : Tendsto ec atTop (𝓝 0) := by
    simpa [ec,SubadditiveProphet.Schedule.c,c] using
      ((SubadditiveProphet.Schedule.tendsto_r.const_sub (1:ℝ)).sub_const (1-r)).abs
  let e (k : ℕ) := a k+max (b k) (d k)+5*(ep k+ec k)
  refine ⟨e,by simpa [e] using (ha.add (hb.max hd)).add ((hp.add hc).const_mul (5:ℝ)),?_⟩
  filter_upwards [hA,hB,hD] with k hA hB hD hK hk q ι hι J W hJ hx hNear
  obtain ⟨a₀,b₀,hAB,hS,c₀,d₀,hCD,hM⟩ := exists_ranked_five_pairs J W hJ
  obtain ⟨ha₀,hb₀,hab⟩ := mem_offDiag.mp hAB
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let C := fiveOutside J a₀ b₀
  let S := (pairDates W a₀ b₀).card
  let M := (pairDates W c₀ d₀).card
  let x : ℝ := (E.card:ℝ)/k
  let z : ℝ := (Z.card:ℝ)/k
  let s : ℝ := (S:ℝ)/k
  let m : ℝ := (M:ℝ)/k
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hUnit (T : Finset (Fin k)) : (T.card:ℝ)/k ∈ Set.Icc 0 1 := by
    refine ⟨by positivity,(div_le_one hk₀).mpr ?_⟩
    exact_mod_cast (show T.card ≤ k by simpa using card_le_univ T)
  have hMS : M ≤ S := hS (c₀,d₀) (by
    obtain ⟨hc₀,hd₀,hcd⟩ := mem_offDiag.mp hCD
    exact mem_offDiag.mpr ⟨fiveOutside_subset J a₀ b₀ hc₀,fiveOutside_subset J a₀ b₀ hd₀,hcd⟩)
  have hxz : x+z ≤ 1 := by
    have h := five_date_count_bound J W hJ
    unfold x z
    rw [← add_div]
    apply (div_le_one hk₀).mpr
    exact_mod_cast h
  have hxs : x+3*z/5 ≤ s := by
    have h := five_main_coincidence_constraint J W hJ S hS
    have h' : 20*(E.card:ℝ)+12*(Z.card:ℝ) ≤ 20*(S:ℝ) := by exact_mod_cast h
    unfold x z s
    field_simp
    linarith only [h']
  have hxm : x+z/3 ≤ m := by
    have h := five_outside_coincidence_constraint (S := C) W hJ (fiveOutside_subset J a₀ b₀)
      (card_fiveOutside ha₀ hb₀ hab hJ) M hM
    have h' : 6*(E.card:ℝ)+2*(Z.card:ℝ) ≤ 6*(M:ℝ) := by exact_mod_cast h
    unfold x z m
    field_simp
    linarith only [h']
  have hms : m ≤ s := div_le_div_of_nonneg_right (by exact_mod_cast hMS) hk₀.le
  have hScalar := scalar (x := x) (z := z) (s := s) (m := m)
    ⟨by unfold x; positivity,hx⟩ (hUnit Z) (hUnit (pairDates W a₀ b₀)) (hUnit (pairDates W c₀ d₀))
    hxs hxm hms hxz
  have hPremium := hA hK q ι J W a₀ b₀ hJ hAB M hMS hS hM
  change 5*(unanimousBase x-(baseOpening-c))+extraPremium x z s m-a k ≤ _ at hPremium
  have hPair := hB q ι J W a₀ b₀ c₀ d₀ hJ hAB hCD
  change max (fivePairedBudget x s m) (fiveSharedBudget x z)-b k ≤ _ at hPair
  have hNearHit := hD q ι J W ⟨a₀,ha₀⟩ (by omega) 0 le_rfl (by simpa using hNear.le)
  rw [neg_div,hJ,Nat.cast_ofNat,sub_zero] at hNearHit
  have hNear' : nearHitLower 5 x-d k ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
    simpa only [nearHitLower,x,hitCoefficient,Nat.cast_ofNat] using hNearHit
  have hHit : residualHitLower x z s m-max (b k) (d k) ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
    rw [residual_eq,← max_sub_sub_right]
    exact max_le ((sub_le_sub_left (le_max_right ..) _).trans hNear')
      ((sub_le_sub_left (le_max_left ..) _).trans hPair)
  have hO : baseOpening-c-(ep k+ec k) ≤ (baseOpeningOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ) := by
    unfold ep ec
    linarith only [neg_abs_le ((baseOpeningOnGrid k:ℝ)-baseOpening),le_abs_self ((SubadditiveProphet.Schedule.c k:ℝ)-c)]
  unfold basicBudget deletionBudget
  rw [wholeHitProbability_inventory hk J J W Subset.rfl]
  push_cast
  rw [hJ]
  change baseCover-e k ≤ 5*((baseOpeningOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ)) +
    (inventoryMass (jointHitGoods J W):ℝ) + ∑ j ∈ J, (averageBasicRebate J W j:ℝ)
  unfold e
  unfold budget at hScalar
  linarith only [hScalar,hPremium,hHit,hO]

local instance {k q : ℕ} : DecidableEq (RegularRecord k q) := Classical.decEq _

/-- The five-record branch in the eventual format used by the aligned assembly. -/
theorem aligned_five_small_basic_budget (scalar : FiveSmallScalarBound) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
      ∀ (hk : 0 < k) (J : Finset (RegularRecord k (k^12))), J.card = 5 →
        (((unanimousDates J (fun j => j.val.witness)).card:ℝ)/k < 26/100 ∧
          baseCover < (inventoryMass (nearJointHitGoods J (fun j => j.val.witness)):ℝ)) →
        baseCover-e n ≤ (basicBudget hk J (fun j => j.val.witness) J:ℝ) := by
  obtain ⟨e,he,h⟩ := uniform_five_small_basic_budget scalar
  have hshift : Tendsto (fun n => gridIndex n+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  refine ⟨fun n => e (gridIndex n+2),he.comp hshift,?_⟩
  filter_upwards [hshift.eventually h] with n h
  dsimp only at h ⊢
  intro hk J hJ hNear
  have hK : 16 ∣ gridIndex n+2 := by
    rw [gridIndex_stages]
    exact (by decide : 16 ∣ 6144).trans (dvd_mul_right ..)
  exact h hK hk _ _ J _ hJ hNear.1.le hNear.2

end
end SubadditiveProphet.Refined.Five
