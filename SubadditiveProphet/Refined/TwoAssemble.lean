import SubadditiveProphet.Refined.TwoFiniteMargin
import SubadditiveProphet.Refined.Prophet

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset Filter Topology CommonPartition

noncomputable section

variable {k q : ℕ}

/-- Relabel a cover of cardinality two by `Fin 2` without changing its records. -/
def coverPair (J : Finset (RegularRecord k q)) (hJ : J.card = 2) : Fin 2 ↪ RegularRecord k q :=
  (Fintype.equivFinOfCardEq (by simpa using hJ : Fintype.card J = 2)).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem coverPair_map (J : Finset (RegularRecord k q)) (hJ : J.card = 2) :
    (univ : Finset (Fin 2)).map (coverPair J hJ) = J := by
  classical
  let f := (Fintype.equivFinOfCardEq (by simpa using hJ : Fintype.card J = 2)).symm
  have hf : coverPair J hJ = f.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩ := rfl
  ext j
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    rw [hf]
    exact (f a).property
  · intro hj
    exact mem_map.mpr ⟨f.symm ⟨j,hj⟩,mem_univ _,by simp [hf]⟩

theorem coverPair_covers (J : Finset (RegularRecord k q)) (hJ : J.card = 2)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun R => R.val.leftover)) :
    (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (coverPair J hJ j).val.leftover) := by
  intro x hx
  obtain ⟨R,hR,hL⟩ := mem_biUnion.mp (hcover hx)
  rw [← coverPair_map J hJ] at hR
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hR
  exact mem_biUnion.mpr ⟨j,hj,hL⟩

theorem coverPair_price (J : Finset (RegularRecord k q)) (hJ : J.card = 2) :
    (∑ j : Fin 2, (finalMenu k q).price (some (coverPair J hJ j)) / Fintype.card (Good k q) : ℚ) =
      ∑ R ∈ J, (finalMenu k q).price (some R) / Fintype.card (Good k q) := by
  let f (R : RegularRecord k q) : ℚ := (finalMenu k q).price (some R) / Fintype.card (Good k q)
  calc
    _ = ∑ R ∈ (univ : Finset (Fin 2)).map (coverPair J hJ), f R :=
      (sum_map (univ : Finset (Fin 2)) (coverPair J hJ) f).symm
    _ = _ := by rw [coverPair_map]

/-- The checked margin alone supplies the entire additional credit above
one-sixteenth coincidence, with the same uniform error as the baseline. -/
theorem uniform_large_overlap_two_cover :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, 6144 ∣ k → ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
      1/16 < overlapFraction (twoPaths R) →
      (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover) →
      baseCover+3*complementaryCredit-e k ≤
        ((∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q):ℚ):ℝ) := by
  obtain ⟨e,he,hB⟩ := uniform_exactTwoBase_margin
  have hr : r < ((3/8:ℚ):ℝ) := by push_cast; linarith only [r_coarse.2]
  refine ⟨e,he,?_⟩
  filter_upwards [hB,eventually_ge_atTop 2,SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hr] with
    k hB hk hr hD q R hx hcover
  have h := hB hD q R
  dsimp only at h
  rw [if_neg (not_le.mpr hx)] at h
  have hP := exactTwoBase_le_price (by omega) (by exact_mod_cast hr.le) R hcover
  linarith only [h,hP]


/-- The large-overlap branch expressed in terms of the actual two-element
cover on the aligned market family. -/
theorem aligned_large_overlap_two_cover :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
      ∀ (J : Finset (RegularRecord k (k^12))) (hJ : J.card = 2),
        1/16 < overlapFraction (twoPaths (coverPair J hJ)) →
        (univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun R => R.val.leftover) →
        baseCover+3*complementaryCredit-e n ≤
          ((∑ R ∈ J, (finalMenu k (k^12)).price (some R) / Fintype.card (Good k (k^12)):ℚ):ℝ) := by
  obtain ⟨e,he,h⟩ := uniform_large_overlap_two_cover
  have hshift : Tendsto (fun n => gridIndex n+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  refine ⟨fun n => e (gridIndex n+2),he.comp hshift,?_⟩
  filter_upwards [hshift.eventually h] with n h
  dsimp only at h ⊢
  intro J hJ hx hcover
  let k := gridIndex n+2
  have hk : 6144 ∣ k := by rw [show k = 6144*(n+1) from gridIndex_stages n]; exact dvd_mul_right ..
  have h' := h hk (k^12) (coverPair J hJ) hx (coverPair_covers J hJ hcover)
  rwa [coverPair_price J hJ] at h'

/-- Finite aligned two-record assembly. The small-overlap estimate is the
extra saving beyond the exact baseline, measured against the actual price. -/
theorem aligned_two_cover_of_small_overlap
    (small : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
        ∀ R : Fin 2 → RegularRecord k (k^12),
          overlapFraction (twoPaths R) ≤ 1/16 →
          (univ : Finset (Good k (k^12))) ⊆ univ.biUnion (fun j => (R j).val.leftover) →
          exactTwoBase R+complementaryCredit-overlapFraction (twoPaths R)/500-e n ≤
            ((∑ j : Fin 2, (finalMenu k (k^12)).price (some (R j)) / Fintype.card (Good k (k^12)):ℚ):ℝ)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, let k := gridIndex n+2
      ∀ J : Finset (RegularRecord k (k^12)), J.card = 2 →
        (univ : Finset (Good k (k^12))) ⊆ J.biUnion (fun R => R.val.leftover) →
        baseCover+3*complementaryCredit-e n ≤
          ((∑ R ∈ J, (finalMenu k (k^12)).price (some R) / Fintype.card (Good k (k^12)):ℚ):ℝ) := by
  obtain ⟨a,ha,hA⟩ := uniform_exactTwoBase_margin
  obtain ⟨b,hb,hB⟩ := uniform_large_overlap_two_cover
  obtain ⟨d,hd,hD⟩ := small
  have hshift : Tendsto (fun n => gridIndex n+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  let e (n : ℕ) := max (a (gridIndex n+2)+d n) (b (gridIndex n+2))
  refine ⟨e,by simpa [e,Function.comp_def] using ((ha.comp hshift).add hd).max (hb.comp hshift),?_⟩
  filter_upwards [hshift.eventually hA,hshift.eventually hB,hD] with n hA hB hD
  dsimp only at hA hB hD ⊢
  intro J hJ hcover
  let k := gridIndex n+2
  let R : Fin 2 → RegularRecord k (k^12) := coverPair J hJ
  have hk : 6144 ∣ k := by rw [show k = 6144*(n+1) from gridIndex_stages n]; exact dvd_mul_right ..
  have hcover' := coverPair_covers J hJ hcover
  have hPrice := congrArg (fun v : ℚ => (v:ℝ)) (coverPair_price J hJ)
  rw [← hPrice]
  by_cases hx : overlapFraction (twoPaths R) ≤ 1/16
  · have h := hA hk (k^12) R
    rw [if_pos hx] at h
    have h' := hD R hx hcover'
    have he : a k+d n ≤ e n := le_max_left _ _
    change exactTwoBase R+complementaryCredit-overlapFraction (twoPaths R)/500-d n ≤ _ at h'
    linarith only [h,h',he]
  · exact (sub_le_sub_left (show b k ≤ e n from le_max_right ..) _).trans
      (hB hk (k^12) R (lt_of_not_ge hx) hcover')

end

end SubadditiveProphet.Refined.TwoBaseline
