import SubadditiveProphet.Budgets.BaseRebate

/-! Independent uniform symbols give exact survival mass for a masked path. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction
noncomputable section

private def maskedHits {k q : ℕ} (W : Construction.Path k q) (E : Finset (Fin k)) : Finset (Good k q) :=
  E.biUnion (fun i => slice (W i) i)

private def allowedSymbols {k q : ℕ} (W : Construction.Path k q) (E : Finset (Fin k))
    (l : Column k q) : Finset (Fin k) := univ.filter fun i => i ∈ E → W i ≠ l

private theorem card_allowedSymbols {k q : ℕ} (W : Construction.Path k q) (E : Finset (Fin k))
    (l : Column k q) : (allowedSymbols W E l).card = if l ∈ E.image W then k-1 else k := by
  classical
  split_ifs with h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have he : allowedSymbols W E (W i) = univ.erase i := by
      ext j
      simp only [allowedSymbols,mem_filter,mem_univ,true_and,mem_erase]
      by_cases h : j=i
      · subst j; simp [hi]
      · simp [h]
    rw [he,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  · have hh (i : Fin k) (hi : i ∈ E) : W i ≠ l := fun hl => h (mem_image.mpr ⟨i,hi,hl⟩)
    have he : allowedSymbols W E l = univ :=
      filter_true_of_mem fun i _ => hh i
    rw [he,card_univ,Fintype.card_fin]

private theorem card_maskedMiss {k q : ℕ} (W : Construction.Path k q) (E : Finset (Fin k)) :
    (univ \ maskedHits W E).card = (k-1)^E.card*k^(q^k-E.card) := by
  have he : univ \ maskedHits W E = Fintype.piFinset (allowedSymbols W E) := by
    ext x
    constructor
    · intro hx
      apply Fintype.mem_piFinset.2
      intro l
      refine mem_filter.2 ⟨mem_univ _,fun h hi => (mem_sdiff.mp hx).2 ?_⟩
      exact mem_biUnion.2 ⟨x l,h,mem_slice.2 (congrArg x hi)⟩
    · intro hx
      refine mem_sdiff.2 ⟨mem_univ _,?_⟩
      intro hh
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.1 hh
      have h := (mem_filter.mp (Fintype.mem_piFinset.mp hx (W i))).2
      have hxE : x (W i) ∈ E := by rw [mem_slice.mp hxi]; exact hi
      exact h hxE (congrArg W (mem_slice.mp hxi))
  have hcard : (E.image W).card = E.card := card_image_of_injective E W.injective
  rw [he,Fintype.card_piFinset]
  simp only [card_allowedSymbols,prod_ite,prod_const,filter_mem_eq_inter,univ_inter,hcard]
  have hf : univ.filter (fun l => l ∉ E.image W) = univ \ E.image W := by ext; simp
  rw [hf,card_sdiff_of_subset (subset_univ _),hcard,card_univ]
  simp [Column]

theorem maskedHits_mass {k q : ℕ} (hk : 0 < k) (W : Construction.Path k q) (E : Finset (Fin k)) :
    inventoryMass (maskedHits W E) = 1-(Schedule.w k)^E.card := by
  have hc := card_sdiff_add_card_eq_card (subset_univ (maskedHits W E))
  rw [card_maskedMiss,card_univ,card_goods] at hc
  have hm : (0:ℚ)<Fintype.card (Good k q) := by exact_mod_cast inventoryGoods_pos (q := q) hk
  have ht := card_le_univ (E.image W)
  rw [card_image_of_injective E W.injective] at ht
  have ht : E.card ≤ q^k := by simpa [Column] using ht
  have hp : (k:ℚ) ≠ 0 := by positivity
  have hw : Schedule.w k = ((k-1:ℕ):ℚ)/k := by
    simp [Schedule.w,Nat.cast_sub hk]
    field_simp
  have hc' : (((k-1:ℕ):ℚ)^E.card*(k:ℚ)^(q^k-E.card))+(maskedHits W E).card =
      (k:ℚ)^(q^k) := by exact_mod_cast hc
  unfold inventoryMass
  apply (div_eq_iff hm.ne').2
  rw [card_goods,hw,div_pow]
  push_cast
  have hpow : (k:ℚ)^(q^k)=(k:ℚ)^E.card*(k:ℚ)^(q^k-E.card) := by
    rw [← pow_add,show E.card+(q^k-E.card)=q^k by omega]
  rw [hpow] at hc' ⊢
  have he : (1-((k-1:ℕ):ℚ)^E.card/(k:ℚ)^E.card)*
      ((k:ℚ)^E.card*(k:ℚ)^(q^k-E.card)) =
        (k:ℚ)^E.card*(k:ℚ)^(q^k-E.card)-((k-1:ℕ):ℚ)^E.card*(k:ℚ)^(q^k-E.card) := by
    field_simp
  rw [he]
  linarith only [hc']

/-- A hit at a unanimous date hits every record. -/
theorem unanimousHitMass_lower {ι : Type} {k q : ℕ} (hk : 0 < k) (J : Finset ι)
    (hJ : J.Nonempty) (R : ι → RegularRecord k q) :
    1-(Schedule.w k)^(unanimousDates J (fun j => (R j).val.witness)).card ≤
      inventoryMass (allHitGoods J (fun j => (R j).val)) := by
  let W := fun j => (R j).val.witness
  let E := unanimousDates J W
  obtain ⟨j,hj⟩ := hJ
  have hsub : maskedHits (W j) E ⊆ allHitGoods J (fun l => (R l).val) := by
    intro x hx
    obtain ⟨d,hd,hxd⟩ := mem_biUnion.1 hx
    apply mem_filter.2
    refine ⟨mem_univ _,?_⟩
    intro l hl
    have h := (mem_filter.mp hd).2 j hj l hl
    apply mem_biUnion.2
    exact ⟨d,mem_univ _,mem_slice.2 ((congrArg x h).symm.trans (mem_slice.mp hxd))⟩
  change 1-(Schedule.w k)^E.card ≤ _
  rw [← maskedHits_mass hk (W j) E]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card hsub

end
end SubadditiveProphet.Budgets
