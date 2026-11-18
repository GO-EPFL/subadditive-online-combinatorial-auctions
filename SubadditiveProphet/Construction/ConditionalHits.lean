import SubadditiveProphet.Construction.TestPatterns

namespace SubadditiveProphet.IndependentTests
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem residual_report_eq (t C R : Finset α)
    (hr : R ⊆ (univ : Finset α) \ C) :
    t \ C = R ↔ R ⊆ t ∧ Disjoint t (((univ : Finset α) \ C) \ R) := by
  constructor
  · intro he
    refine ⟨by rw [← he]; exact sdiff_subset,?_⟩
    refine disjoint_left.mpr fun a hat ha => ?_
    exact (mem_sdiff.mp ha).2 (he ▸ mem_sdiff.mpr ⟨hat,(mem_sdiff.mp (mem_sdiff.mp ha).1).2⟩)
  · rintro ⟨hRT,hDis⟩
    apply Subset.antisymm
    · intro a ha
      by_contra h
      exact disjoint_left.mp hDis (mem_sdiff.mp ha).1 <|
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩,h⟩
    · exact fun a ha => mem_sdiff.mpr ⟨hRT ha,(mem_sdiff.mp (hr ha)).2⟩

/-- Restricting the report to the non-common tests and conditioning on all
common tests missing preserves the residual Bernoulli law. This identity
avoids division and also holds in the degenerate case where the conditioning
event has probability zero. -/
theorem independentHits_residual_disjoint_factor {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : Finset α) (E : Finset α → Prop) [DecidablePred E] :
    (independentHits p hp hp').expect
        (fun t => if Disjoint t C ∧ E (t \ C) then (1:ℚ) else 0) =
      (1-p)^C.card * (independentHits p hp hp').expect (fun t => if E (t \ C) then (1:ℚ) else 0) := by
  classical
  let U := (univ : Finset α) \ C
  let J := U.powerset.filter E
  let M (R : Finset α) := U \ R
  let M' (R : Finset α) := M R ∪ C
  have hR (R : Finset α) (hr : R ∈ J) : R ⊆ U :=
    mem_powerset.mp (mem_filter.mp hr).1
  have hM (R : Finset α) : Disjoint (M R) C := by
    exact disjoint_left.mpr fun a ha hc => (mem_sdiff.mp (mem_sdiff.mp ha).1).2 hc
  have hd (R : Finset α) : Disjoint R (M R) :=
    disjoint_left.mpr fun _ hr hm => (mem_sdiff.mp hm).2 hr
  have hd' (R : Finset α) (hr : R ∈ J) : Disjoint R (M' R) := by
    exact disjoint_union_right.mpr
      ⟨hd R,disjoint_left.mpr (fun _ ha hc => (mem_sdiff.mp (hR R hr ha)).2 hc)⟩
  have hclass (t R : Finset α) (hr : R ∈ J) :
      t \ C = R ↔ R ⊆ t ∧ Disjoint t (M R) := residual_report_eq t C R (hR R hr)
  have hclass' (t R : Finset α) (hr : R ∈ J) :
      Disjoint t C ∧ t \ C = R ↔ R ⊆ t ∧ Disjoint t (M' R) := by
    rw [hclass t R hr]
    simp only [M',disjoint_union_right]
    tauto
  have hf (t : Finset α) : E (t \ C) ↔ ∃ R ∈ J, R ⊆ t ∧ Disjoint t (M R) := by
    constructor
    · intro h
      have hsub : t \ C ⊆ U := by
        intro a ha
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩
      have hJ : t \ C ∈ J := mem_filter.mpr ⟨mem_powerset.mpr hsub,h⟩
      exact ⟨_,hJ,(hclass t _ hJ).mp rfl⟩
    · rintro ⟨R,hr,ht⟩
      rw [(hclass t R hr).mpr ht]
      exact (mem_filter.mp hr).2
  have hf' (t : Finset α) :
      Disjoint t C ∧ E (t \ C) ↔ ∃ R ∈ J, R ⊆ t ∧ Disjoint t (M' R) := by
    constructor
    · rintro ⟨hdC,he⟩
      obtain ⟨R,hr,hR⟩ := (hf t).mp he
      exact ⟨R,hr,(hclass' t R hr).mp ⟨hdC,(hclass t R hr).mpr hR⟩⟩
    · rintro ⟨R,hr,h⟩
      obtain ⟨hc,he⟩ := (hclass' t R hr).mpr h
      exact ⟨hc,he.symm ▸ (mem_filter.mp hr).2⟩
  have hU (t R S : Finset α) (hr : R ∈ J) (hs : S ∈ J)
      (hRt : R ⊆ t) (hD : Disjoint t (M R)) (hSt : S ⊆ t) (hDS : Disjoint t (M S)) : R = S :=
    ((hclass t R hr).mpr ⟨hRt,hD⟩).symm.trans ((hclass t S hs).mpr ⟨hSt,hDS⟩)
  have hU' (t R S : Finset α) (hr : R ∈ J) (hs : S ∈ J)
      (hRt : R ⊆ t) (hD : Disjoint t (M' R)) (hSt : S ⊆ t) (hDS : Disjoint t (M' S)) : R = S :=
    ((hclass' t R hr).mpr ⟨hRt,hD⟩).2.symm.trans ((hclass' t S hs).mpr ⟨hSt,hDS⟩).2
  have hfn : (fun t : Finset α => if E (t \ C) then (1:ℚ) else 0) =
      fun t => if ∃ R ∈ J, R ⊆ t ∧ Disjoint t (M R) then 1 else 0 := by
    funext t
    exact if_congr (hf t) rfl rfl
  have hfn' : (fun t : Finset α => if Disjoint t C ∧ E (t \ C) then (1:ℚ) else 0) =
      fun t => if ∃ R ∈ J, R ⊆ t ∧ Disjoint t (M' R) then 1 else 0 := by
    funext t
    exact if_congr (hf' t) rfl rfl
  rw [hfn',hfn]
  have ha := independentHits_expect_pattern_union hp hp' J id M' hd' hU'
  have hb := independentHits_expect_pattern_union hp hp' J id M (fun s _ => hd s) hU
  have hb' :
      (independentHits p hp hp').expect (fun t => if ∃ R ∈ J, R ⊆ t ∧ Disjoint t (M R) then 1 else 0) =
        ∑ s ∈ J, p^s.card*(1-p)^(M s).card := by
    convert hb using 1
    all_goals rfl
  calc
    _ = ∑ s ∈ J, p^s.card*(1-p)^(M' s).card := by
      convert ha using 1
      all_goals rfl
    _ = (1-p)^C.card * ∑ s ∈ J, p^s.card*(1-p)^(M s).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      change p^s.card*(1-p)^(M s ∪ C).card = _
      rw [card_union_of_disjoint (hM s),pow_add]
      ring
    _ = _ := congrArg ((1-p)^C.card * ·) hb'.symm

/-- Total probability of a common hit or the residual event.
This is the two-term decomposition used by the conditional Harris argument. -/
theorem independentHits_common_or_residual {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (C : Finset α) (E : Finset α → Prop) [DecidablePred E] :
    (independentHits p hp hp').expect
        (fun t => if ¬Disjoint t C ∨ E (t \ C) then (1:ℚ) else 0) =
      1-(1-p)^C.card + (1-p)^C.card *
        (independentHits p hp hp').expect (fun t => if E (t \ C) then (1:ℚ) else 0) := by
  classical
  let D : Law (Finset α) := independentHits p hp hp'
  have h : (fun t : Finset α => if ¬Disjoint t C ∨ E (t \ C) then (1:ℚ) else 0) =
      fun t => 1-(if Disjoint t C then 1 else 0) + (if Disjoint t C ∧ E (t \ C) then 1 else 0) := by
    funext t
    by_cases h₁ : Disjoint t C <;> by_cases h₂ : E (t \ C) <;> simp [h₁,h₂]
  change D.expect _ = 1-(1-p)^C.card + (1-p)^C.card * D.expect _
  rw [h]
  have hAdd :
      D.expect (fun t => 1-(if Disjoint t C then 1 else 0) +
        (if Disjoint t C ∧ E (t \ C) then 1 else 0)) =
      1-D.expect (fun t => if Disjoint t C then 1 else 0) +
        D.expect (fun t => if Disjoint t C ∧ E (t \ C) then 1 else 0) := by
    simp only [Law.expect,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_one,D.total]
  rw [hAdd]
  dsimp only [D]
  rw [independentHits_expect_disjoint,independentHits_residual_disjoint_factor]

end
end SubadditiveProphet.IndependentTests
