import SubadditiveProphet.Refined.ConditionalStage

namespace SubadditiveProphet.Refined
open Finset IndependentTests
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def pullLabels (e : α ↪ β) (S : Finset β) : Finset α := univ.filter fun a => e a ∈ S

omit [DecidableEq α] [Fintype β] in
theorem mem_pullLabels (e : α ↪ β) (S : Finset β) (a : α) : a ∈ pullLabels e S ↔ e a ∈ S := by
  simp [pullLabels]

omit [Fintype β] in
theorem pullLabels_override (e : α ↪ β) (S : Finset β) (M U : Finset α) :
    pullLabels e ((S \ M.map e) ∪ U.map e) = (pullLabels e S \ M) ∪ U := by
  ext x
  simp only [mem_pullLabels,mem_union,mem_sdiff,mem_map,Function.Embedding.apply_eq_iff_eq,exists_eq_right]

theorem independentHits_expect_equiv {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (e : α ≃ β)
    (f : Finset β → ℚ) :
    (independentHits p hp hp').expect (fun s => f (e.finsetCongr s)) = (independentHits p hp hp').expect f := by
  unfold Law.expect
  apply Fintype.sum_equiv e.finsetCongr
  intro t
  congr 1
  change independent p (Fintype.card α) t.card = independent p (Fintype.card β) (e.finsetCongr t).card
  rw [Fintype.card_congr e,Equiv.finsetCongr_apply,card_map]

/-- Enlarging the test set preserves the marginal on the original labels. -/
theorem independentHits_expect_pullLabels {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (e : α ↪ β)
    (f : Finset α → ℚ) :
    (independentHits p hp hp').expect (fun t => f (pullLabels e t)) = (independentHits p hp hp').expect f := by
  classical
  let I := univ.image e
  let E : α ≃ ↥I := Equiv.ofBijective (fun a => ⟨e a,mem_image_of_mem _ (mem_univ _)⟩) (by
    constructor
    · intro a b h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨b,hb⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hb
      exact ⟨a,rfl⟩)
  have hEq (u : Finset ↥I) (v : Finset {b // b ∉ I}) :
      pullLabels e (u.map (Function.Embedding.subtype _) ∪ v.map (Function.Embedding.subtype _)) = E.finsetCongr.symm u := by
    ext a
    have hI : e a ∈ I := mem_image_of_mem _ (mem_univ _)
    rw [mem_pullLabels]
    change e a ∈ u.map (Function.Embedding.subtype _) ∪ v.map (Function.Embedding.subtype _) ↔
      a ∈ u.map E.symm.toEmbedding
    simp only [mem_union,mem_map,Function.Embedding.subtype_apply]
    constructor
    · rintro (⟨b,hb,he⟩ | ⟨b,_,he⟩)
      · have hBE : b = E a := Subtype.ext he
        exact ⟨b,hb,by rw [hBE]; simp⟩
      · exact (b.property (he.symm ▸ hI)).elim
    · rintro ⟨b,hb,he⟩
      have he' : b = E a := by rw [← he]; exact (E.apply_symm_apply b).symm
      exact Or.inl ⟨b,hb,congrArg Subtype.val he'⟩
  rw [independentHits_expect_split hp hp' I]
  simp_rw [hEq,Law.expect_const]
  exact independentHits_expect_equiv hp hp' E.symm f

theorem forcedMean_pullLabels {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (e : α ↪ β)
    (M S : Finset α) (f : Finset α → ℚ) :
    forcedMean hp hp' (M.map e) (S.map e) (fun t => f (pullLabels e t)) = forcedMean hp hp' M S f := by
  unfold forcedMean
  simp_rw [pullLabels_override]
  exact independentHits_expect_pullLabels hp hp' e (fun z => f ((z \ M) ∪ S))

end
end SubadditiveProphet.Refined
