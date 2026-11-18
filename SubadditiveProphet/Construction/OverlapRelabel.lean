import SubadditiveProphet.Construction.OverlapPartitions

namespace SubadditiveProphet.Construction
open Finset
noncomputable section

private theorem perm_first_pair (a b : Fin 4) (hab : a ≠ b) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = a ∧ e 1 = b := by
  let p := Equiv.swap (0 : Fin 4) a
  let c := p.symm b
  have hp : p 0 = a := Equiv.swap_apply_left ..
  have hc : c ≠ 0 := by
    intro h
    have h' := congrArg p h
    rw [show p c = b from p.apply_symm_apply b,hp] at h'
    exact hab h'.symm
  let q := Equiv.swap (1 : Fin 4) c
  have hq : q 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hc.symm
  have hq' : q 1 = c := Equiv.swap_apply_left ..
  refine ⟨q.trans p,?_⟩
  exact ⟨by rw [Equiv.trans_apply,hq,hp],by rw [Equiv.trans_apply,hq',p.apply_symm_apply]⟩

private theorem perm_cross_pair (a b : Fin 4) (ha : a = 0 ∨ a = 1) (hb : b = 2 ∨ b = 3) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = a ∧ p 2 = b ∧
      ((p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨Equiv.refl _,by decide⟩
  · exact ⟨Equiv.swap 2 3,by decide⟩
  · exact ⟨Equiv.swap 0 1,by decide⟩
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3),by decide⟩

/-- A symmetric pair weight can be relabeled so that 01 is maximal among
all pairs and 02 is maximal among its four cross pairs. -/
theorem four_pair_weight_relabel (w : Fin 4 → Fin 4 → ℝ) (hsym : ∀ a b, w a b = w b a) :
    ∃ e : Equiv.Perm (Fin 4),
      (∀ a b, a ≠ b → w (e a) (e b) ≤ w (e 0) (e 1)) ∧
      (∀ a b, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) → w (e a) (e b) ≤ w (e 0) (e 2)) := by
  classical
  obtain ⟨p,_,hp⟩ := exists_max_image (univ : Finset (Equiv.Perm (Fin 4)))
    (fun e => w (e 0) (e 1)) ⟨Equiv.refl _,mem_univ _⟩
  let t := (univ : Finset (Equiv.Perm (Fin 4))).filter fun e =>
    (e 0 = p 0 ∧ e 1 = p 1) ∨ (e 0 = p 1 ∧ e 1 = p 0)
  have hpT : p ∈ t := mem_filter.mpr ⟨mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨e,he,hemax⟩ := exists_max_image t (fun e => w (e 0) (e 2)) ⟨p,hpT⟩
  have hpair := (mem_filter.mp he).2
  have hweight : w (e 0) (e 1) = w (p 0) (p 1) := by
    rcases hpair with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · rw [h₀,h₁]
    · rw [h₀,h₁,hsym]
  refine ⟨e,?_,?_⟩
  · intro a b hab
    obtain ⟨f,h₀,h₁⟩ := perm_first_pair (e a) (e b) (e.injective.ne hab)
    rw [hweight]
    simpa only [h₀,h₁] using hp f (mem_univ _)
  · intro a b ha hb
    obtain ⟨u,h₀,h₂,hu⟩ := perm_cross_pair a b ha hb
    have hm : u.trans e ∈ t := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases hu with ⟨hu₀,hu₁⟩ | ⟨hu₀,hu₁⟩
      · simpa only [Equiv.trans_apply,hu₀,hu₁] using hpair
      · simpa only [Equiv.trans_apply,hu₀,hu₁] using hpair.elim
          (fun ⟨h₀,h₁⟩ => Or.inr ⟨h₁,h₀⟩) (fun ⟨h₀,h₁⟩ => Or.inl ⟨h₁,h₀⟩)
    simpa only [Equiv.trans_apply,h₀,h₂] using hemax (u.trans e) hm

theorem overlapFrequency_relabel {k q : ℕ} (W : Fin 4 → Path k q)
    (e : Equiv.Perm (Fin 4)) (S : Finset (Fin 4)) :
    overlapFrequency S (W ∘ e) = overlapFrequency (S.map e.toEmbedding) W := by
  have h (i : Fin k) :
      S.image (fun j => (W ∘ e) j i) = (S.map e.toEmbedding).image (fun j => W j i) := by
    ext c
    simp [mem_image]
    exact ⟨fun ⟨j,hj,hc⟩ => ⟨e j,by simpa using hj,hc⟩,
      fun ⟨j,hj,hc⟩ => ⟨e.symm j,hj,by simpa using hc⟩⟩
  unfold overlapFrequency overlapTestCount
  rw [card_map]
  simp only [h]

/-- Relabeling positions matches both symmetry conditions in the
four-record certificate without changing the underlying tests. -/
theorem four_overlap_relabel {k q : ℕ} (W : Fin 4 → Path k q) :
    ∃ e : Equiv.Perm (Fin 4),
      (∀ a b : Fin 4, a ≠ b → overlapFrequency {a,b} (W ∘ e) ≤ overlapFrequency {0,1} (W ∘ e)) ∧
      (∀ a b : Fin 4, (a = 0 ∨ a = 1) → (b = 2 ∨ b = 3) →
        overlapFrequency {a,b} (W ∘ e) ≤ overlapFrequency {0,2} (W ∘ e)) := by
  let w (a b : Fin 4) := overlapFrequency {a,b} W
  have hsym a b : w a b = w b a := by dsimp [w]; rw [pair_comm]
  obtain ⟨e,hmax,hcross⟩ := four_pair_weight_relabel w hsym
  have he a b : overlapFrequency {a,b} (W ∘ e) = w (e a) (e b) := by
    rw [overlapFrequency_relabel]
    simp [w]
  exact ⟨e,fun a b hab => by rw [he,he]; exact hmax a b hab,
    fun a b ha hb => by rw [he,he]; exact hcross a b ha hb⟩

end
end SubadditiveProphet.Construction
