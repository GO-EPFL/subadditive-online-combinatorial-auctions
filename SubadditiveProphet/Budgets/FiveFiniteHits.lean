import SubadditiveProphet.Budgets.FiveHitGeometry

/-! Explicit finite overlap bounds for the five-record branch. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction IndependentTests
noncomputable section

/-- Both finite hit estimates use the same unanimous path and categorical
coupling error. -/
theorem five_finite_hits {ι : Type} {k q : ℕ} (J : Finset ι) (W : ι → Construction.Path k q)
    {a b c d : ι} (hk : 1<k) (hJ : J.card=5) (hp : (a,b)∈J.offDiag)
    (hq : (c,d)∈(fiveOutside J a b).offDiag) :
    let s := (unanimousDates J W).card
    let w := (Schedule.w k:ℝ)
    let u := w^s
    let Q := w^(k-s)
    let h₁ := 2*k-(pairDates W a b).card-s
    let h₂ := 2*k-(pairDates W c d).card-s
    let Z := (fourOneDates J W).card
    (1-u+u*(1-Q)*(1-2*Q+w^h₁)*(1-2*Q+w^h₂)-25/(k:ℝ) ≤ (inventoryMass (jointHitGoods J W):ℝ)) ∧
    (1-u*w^Z-(Schedule.r k:ℝ)*(∑ j∈J, (1-w^(fourOneTests (W := W) hJ j).card))-25/(k:ℝ) ≤
      (inventoryMass (jointHitGoods J W):ℝ)) := by
  classical
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
  obtain ⟨hc',hd',_⟩ := mem_offDiag.mp hq
  have hc := fiveOutside_subset J a b hc'
  have hd := fiveOutside_subset J a b hd'
  obtain ⟨j,hj,hpart⟩ := five_pair_partition hJ hp hq
  have hk₀ : 0<k := by omega
  let p : ℚ := 1/(k:ℚ)
  have hp₀ : 0≤p := by positivity
  have hp₁ : p≤1 := (div_le_iff₀ (by positivity)).2 (by
    simpa using (show (1:ℚ)≤k by exact_mod_cast (show 1≤k by omega)))
  let D : Law (Finset (Test J W)) := independentHits p hp₀ hp₁
  let T := recordTests J W
  let C := commonTests J W a ha
  let V (j : ι) := T j \ C
  let s := (unanimousDates J W).card
  let w := (Schedule.w k:ℝ)
  let u := w^s
  let Q := w^(k-s)
  let A := fourOneTests (W := W) hJ
  have hs : s≤k := by simpa using card_le_univ (unanimousDates J W)
  have hC (l : ι) (hl : l∈J) : C⊆T l := commonTests_subset J W a ha l hl
  have hz (l : ι) (hl : l∈J) : (V l).card=k-s := by
    rw [show V l=T l \ C from rfl,card_sdiff_of_subset (hC l hl),card_recordTests J W l hl,card_commonTests]
  have hU := congrArg (fun x : ℚ => (x:ℝ)) (wholeHit_common_factor hp₀ hp₁ J T C hC)
  push_cast at hU
  have hjP := paired_residual_hit hp₀ hp₁ J V a b c d j hpart (k-s) hz
  have hpR := (Rat.cast_le (K := ℝ)).2 hjP
  push_cast at hpR
  have hA := shared_residual_hit hp₀ hp₁ J V A (k-s) hz
    (fun l hl => (fourOneTests_disjoint_own hJ hl).mono_right sdiff_subset)
    (fun l _ m hm hlm => fourOneTests_subset_residual hJ hm ha hlm)
  have hAR := (Rat.cast_le (K := ℝ)).2 hA
  push_cast at hAR
  have hWC : (1-(p:ℝ))=w := by simp [p,w,Schedule.w]
  rw [hWC,card_commonTests] at hU
  rw [hWC,residual_union_card ha hb ha,residual_union_card hc hd ha] at hpR
  rw [hWC,card_fourOneTests_union] at hAR
  have hw : 0≤(Schedule.w k:ℝ) := by exact_mod_cast (Schedule.w_pos hk).le
  have hu : 0≤u := pow_nonneg hw _
  have eQ : u*Q=(Schedule.r k:ℝ) := by
    unfold u Q
    rw [← pow_add,Nat.add_sub_of_le hs,Schedule.r,Rat.cast_pow]
  have hTV := tested_expect_comparison hk₀ J W (fun Z => if J⊆Z then 1 else 0) (by
    intro Z
    split_ifs <;> norm_num)
  change |wholeHitProbability (inventoryLaw k q hk₀) (inventoryHits J W) J -
     wholeHitProbability D (testHits J T) J| ≤ _ at hTV
  rw [wholeHitProbability_inventory hk₀ J J W Subset.rfl] at hTV
  have hTv := (Rat.cast_le (K := ℝ)).2 hTV
  push_cast at hTv
  rw [hJ] at hTv
  have hTv' := (abs_le.mp hTv).1
  have h₁ := mul_le_mul_of_nonneg_left hpR hu
  have h₂ := mul_le_mul_of_nonneg_left hAR hu
  change wholeHitProbability D (testHits J T) J = 1-u+u*(wholeHitProbability D (testHits J V) J:ℝ) at hU
  dsimp only
  constructor
  · change 1-u+u*(1-Q)*(1-2*Q+w^_)*(1-2*Q+w^_)-25/(k:ℝ) ≤ _
    linarith only [hU,hTv',show u*((1-Q)*(1-2*Q+w^_)*(1-2*Q+w^_)) ≤
      u*(wholeHitProbability D (testHits J V) J:ℝ) from h₁]
  · change 1-u*w^_-(Schedule.r k:ℝ)*(∑ l∈J, (1-w^(A l).card))-25/(k:ℝ) ≤ _
    have h₂' : u-u*w^(fourOneDates J W).card-(Schedule.r k:ℝ)*(∑ l∈J, (1-w^(A l).card)) ≤
        u*(wholeHitProbability D (testHits J V) J:ℝ) := by
      rw [← eQ]
      nlinarith only [h₂]
    linarith only [hU,hTv',h₂']

end
end SubadditiveProphet.Budgets
