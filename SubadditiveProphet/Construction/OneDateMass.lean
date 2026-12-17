import SubadditiveProphet.Construction.SlicePatterns
import SubadditiveProphet.Construction.MaskedCounts

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests
noncomputable section

variable {k q : ℕ}

private def oneDatePaths (own r : Path k q) : Fin 3 → Path k q := ![own,r,r]
private def oneDateMasks (i : Fin k) : Fin 3 → Finset (Fin k) := ![Iio i,univ,∅]

/-- Active, unfrozen labels for the one-rival asynchronous piece. -/
def oneDateLabels (own r : Path k q) (i : Fin k) : Column k q → Finset (Fin k) :=
  maskedSliceLabels univ (oneDatePaths own r) (oneDateMasks i) (own i)

private theorem oneDateLabel_cases (own r : Path k q) (i : Fin k) {l : Column k q} {h : Fin k}
    (hh : h ∈ oneDateLabels own r i l) : (h < i ∧ own h = l) ∨ r h = l := by
  have hm := maskedSliceLabels_subset _ (oneDatePaths own r) (oneDateMasks i) (own i) l hh
  obtain ⟨j,_,hj,hd⟩ := mem_maskedLabels.mp hm
  fin_cases j
  · exact Or.inl ⟨mem_Iio.mp hd,hj⟩
  · exact Or.inr hj
  · exact False.elim (notMem_empty _ hd)

private theorem oneDateLabel_rival (own r : Path k q) (i h : Fin k) (hh : r h ≠ own i) :
    h ∈ oneDateLabels own r i (r h) := by
  unfold oneDateLabels maskedSliceLabels
  rw [if_neg hh]
  exact mem_maskedLabels.mpr ⟨1,mem_univ _,rfl,mem_univ _⟩

private theorem oneDateLabel_own (own r : Path k q) (i h : Fin k) (hh : h < i) :
    h ∈ oneDateLabels own r i (own h) := by
  unfold oneDateLabels maskedSliceLabels
  rw [if_neg (own.injective.ne hh.ne)]
  exact mem_maskedLabels.mpr ⟨0,mem_univ _,rfl,mem_Iio.mpr hh⟩

private theorem test_report_membership (A : Column k q → Finset (Fin k)) (x : Good k q)
    (a : Σ l, A l) :
    a ∈ sigmaHitsEquiv (fun l => observedHits (A l) (x l)) ↔ a.2.val = x a.1 := by
  simp only [sigmaHitsEquiv,Equiv.coe_fn_mk,mem_sigma,mem_univ,true_and,mem_observedHits]

private theorem labeled_bit_ext {A : Column k q → Finset (Fin k)} {a b : Σ l, A l}
    (h₁ : a.1 = b.1) (h₂ : a.2.val = b.2.val) : a=b := by
  rcases a with ⟨l,u⟩
  rcases b with ⟨l',v⟩
  dsimp at h₁ h₂
  subst l'
  rw [Subtype.ext h₂]

/-- Exact Bernoulli mass formula for the one-date selector.

Only rival dates whose hit remains available after the frozen column and
the own predecessors are selected. The chosen dates have disjoint sole-hit
events, so the categorical error is paid for the union once. -/
theorem oneDate_mass_error (R : SalesRecord k q) (r : Path k q) (i : Fin k) (J : Finset (Fin k))
    (hcol : r i ≠ R.witness i)
    (hlegal : ∀ j ∈ J, r j ≠ R.witness i ∧ (j < i → r j ≠ R.witness j))
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.oneDate r J) B) :
    let n := Fintype.card (Σ l, oneDateLabels R.witness r i l)
    |sliceMass i (R.witness i) B -
      ((Schedule.w k)^n + (J.card:ℚ)*(1/(k:ℚ))*(Schedule.w k)^(n-1))| ≤ columnError (oneDateLabels R.witness r i) := by
  classical
  dsimp only
  let w := R.witness
  let col := w i
  let A := oneDateLabels w r i
  let report (x : Good k q) := sigmaHitsEquiv (fun l => observedHits (A l) (x l))
  let bit (j : J) : Σ l, A l := ⟨r j,⟨j,oneDateLabel_rival w r i j (hlegal j j.property).1⟩⟩
  let choices := J.attach.image (fun j => ({bit j} : Finset (Σ l,A l)))
  let patterns := insert ∅ choices
  have hb (x : Good k q) (u : Σ l,A l) : u ∈ report x ↔ u.2.val = x u.1 :=
    test_report_membership A x u
  have hhOwn (x : Good k q) {h : Fin k} (hh : h < i) (he : x (w h) = h) :
      Sigma.mk (w h) ⟨h,oneDateLabel_own w r i h hh⟩ ∈ report x :=
    (hb x _).mpr he.symm
  have hrFree (x : Good k q) (hx : x col = i) {h : Fin k} (he : x (r h) = h) : r h ≠ col := by
    intro hc
    have hi : h=i := by rw [← he,hc,hx]
    subst h
    exact hcol hc
  have hrMember (x : Good k q) {h : Fin k} (he : x (r h) = h) (hn : r h ≠ col) :
      Sigma.mk (r h) ⟨h,oneDateLabel_rival w r i h hn⟩ ∈ report x :=
    (hb x _).mpr he.symm
  have hEmpty (x : Good k q) (hx : x col = i) :
      report x = ∅ ↔ predecessors w i x ∧ misses r x := by
    constructor
    · intro h
      refine ⟨fun j hj hhit => ?_,fun j hhit => ?_⟩
      · simpa [h] using hhOwn x hj hhit
      · simpa [h] using hrMember x hhit (hrFree x hx hhit)
    · rintro ⟨ho,hr⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro b hbit
      have hv := (hb x b).mp hbit
      rcases oneDateLabel_cases w r i b.2.property with ⟨hd,he⟩ | he
      · exact ho _ hd ((congrArg x he).trans hv.symm)
      · exact hr _ ((congrArg x he).trans hv.symm)
  have hSingle (x : Good k q) (hx : x col = i) (j : J) :
      report x = {bit j} ↔ predecessors w i x ∧ sole r j x := by
    constructor
    · intro he
      refine ⟨fun h hh hhit => ?_,fun h => ?_⟩
      · have hm : Sigma.mk (w h) ⟨h,oneDateLabel_own w r i h hh⟩ = bit j :=
          mem_singleton.mp (he ▸ hhOwn x hh hhit)
        have hdate : h=j.val := congrArg (fun (b : Σ l,A l) => b.2.val) hm
        have hcols : w h=r j := congrArg Sigma.fst hm
        exact (hlegal j j.property).2 (hdate ▸ hh) ((hdate ▸ hcols).symm)
      · refine ⟨fun hhit => ?_,fun heq => ?_⟩
        · have hm : Sigma.mk (r h) ⟨h,oneDateLabel_rival w r i h (hrFree x hx hhit)⟩ = bit j :=
            mem_singleton.mp (he ▸ hrMember x hhit (hrFree x hx hhit))
          exact congrArg (fun (b : Σ l,A l) => b.2.val) hm
        · subst h
          have hm : bit j ∈ report x := he.symm ▸ mem_singleton_self _
          exact ((hb x (bit j)).mp hm).symm
    · rintro ⟨ho,hr⟩
      ext b
      constructor
      · intro hh
        have hval := (hb x b).mp hh
        rcases oneDateLabel_cases w r i b.2.property with ⟨hj,he⟩ | he
        · exact False.elim (ho _ hj ((congrArg x he).trans hval.symm))
        · have he' := (hr b.2.val).mp ((congrArg x he).trans hval.symm)
          exact mem_singleton.mpr (labeled_bit_ext (by simpa [bit,he'] using he.symm) he')
      · intro h
        obtain rfl := mem_singleton.mp h
        exact (hb x _).mpr (((hr j).mpr rfl).symm)
  have heB : B = slicePatternGoods i col A patterns := by
    ext x
    rw [hB x]
    simp only [slicePatternGoods,mem_filter,mem_slice,patterns,mem_insert,choices,mem_image,mem_attach,true_and]
    apply and_congr_right
    intro hx
    constructor
    · rintro ⟨ho,hm⟩
      rcases hm with hr | ⟨j,hj,hr⟩
      · exact Or.inl ((hEmpty x hx).mpr ⟨ho,hr⟩)
      · exact Or.inr ⟨⟨j,hj⟩,((hSingle x hx ⟨j,hj⟩).mpr ⟨ho,hr⟩).symm⟩
    · rintro (he | ⟨j,he⟩)
      · obtain ⟨ho,hr⟩ := (hEmpty x hx).mp he
        exact ⟨ho,Or.inl hr⟩
      · obtain ⟨ho,hr⟩ := (hSingle x hx j).mp he.symm
        exact ⟨ho,Or.inr ⟨j,j.property,hr⟩⟩
  have hcard : choices.card = J.card := by
    unfold choices
    rw [card_image_of_injective _ (f := fun j => ({bit j} : Finset (Σ l,A l))),card_attach]
    intro j j' he
    apply Subtype.ext
    exact congrArg (fun (b : Σ l,A l) => b.2.val) (singleton_inj.mp he)
  have hne : ∅ ∉ choices := by
    intro he
    obtain ⟨j,_,h⟩ := mem_image.mp he
    exact (singleton_ne_empty (bit j)) h
  have hpat (s : Finset (Σ l,A l)) (hs : s ∈ choices) : s.card = 1 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact card_singleton _
  have hSum :
      (∑ s ∈ patterns, (1/(k:ℚ))^s.card*(Schedule.w k)^(Fintype.card (Σ l,A l)-s.card)) =
      (Schedule.w k)^Fintype.card (Σ l,A l) + (J.card:ℚ)*(1/(k:ℚ))*
        (Schedule.w k)^(Fintype.card (Σ l,A l)-1) := by
    unfold patterns
    rw [sum_insert hne,slicePattern_formula_constant_hits A choices 1 hpat,hcard]
    simp
  have h := slicePatternGoods_mass_error (univ : Finset (Fin 3)) (oneDatePaths w r) (oneDateMasks i)
    i col patterns
  change |sliceMass i col (slicePatternGoods i col A patterns) -
      (∑ s ∈ patterns, (1/(k:ℚ))^s.card*(Schedule.w k)^(Fintype.card (Σ l,A l)-s.card))| ≤
        columnError A at h
  rw [← heB,hSum] at h
  exact h

end
theorem oneDate_mass_approx (R : SalesRecord k q) (r : Path k q) (i : Fin k) (J : Finset (Fin k))
    (hcol : r i ≠ R.witness i)
    (hlegal : ∀ j ∈ J, r j ≠ R.witness i ∧ (j < i → r j ≠ R.witness j))
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.oneDate r J) B) :
    let n := Fintype.card (Σ l, oneDateLabels R.witness r i l)
    |sliceMass i (R.witness i) B -
      ((Schedule.w k)^n + (J.card:ℚ)*(1/(k:ℚ))*(Schedule.w k)^(n-1))| ≤ 9/(k:ℚ) := by
  have hm := oneDate_mass_error R r i J hcol hlegal B hB
  dsimp only at hm ⊢
  let J' := (univ : Finset (Fin 3))
  let W := oneDatePaths R.witness r
  let D := oneDateMasks i
  let A := oneDateLabels R.witness r i
  have hA (l) : A l ⊆ maskedLabels J' W D l := maskedSliceLabels_subset _ _ _ _ _
  have hMax (l) : (A l).card ≤ J'.card :=
    (card_le_card (hA l)).trans (maskedLabels_card_le J' W D l)
  have hCount : ∑ l, (A l).card ≤ k*J'.card :=
    (sum_le_sum fun l _ => card_le_card (hA l)).trans <|
      (sum_maskedLabels_card J' W D).trans_le (maskedTestCount_le J' W D)
  have he := columnError_le (Nat.zero_lt_of_lt i.isLt) A hMax hCount
  norm_num [J'] at he
  exact hm.trans he

theorem oneDate_exact_count (own rival : Path k q) (i : Fin k) (hAway : ∀ j, rival j ≠ own i)
    (hDistinct : ∀ j, own j ≠ rival j) :
    Fintype.card (Σ l, oneDateLabels own rival i l) = k+i.val := by
  classical
  let W := oneDatePaths own rival
  let D := oneDateMasks i
  have hLabels (l : Column k q) : oneDateLabels own rival i l = maskedLabels univ W D l := by
    change maskedSliceLabels univ W D (own i) l = _
    unfold maskedSliceLabels
    split_ifs with he
    · subst l
      apply Eq.symm
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨j,_,hcol,hDate⟩ := mem_maskedLabels.mp hd
      fin_cases j
      · have hh : d < i := mem_Iio.mp hDate
        exact hh.ne (own.injective hcol)
      · exact hAway d hcol
      · exact notMem_empty _ hDate
    · rfl
  simp_rw [Fintype.card_sigma,Fintype.card_coe,hLabels,sum_maskedLabels_card]
  change prefixOneRivalCount own rival i = _
  rw [prefixOneRivalCount_eq]
  have he : (Iio i).filter (fun j => own j = rival j) = ∅ := by ext j; simp [hDistinct j]
  simp [pairCoincidenceCount,he]

theorem oneDateLabels_card_le_one (own rival : Path k q) (i : Fin k)
    (hDisjoint : ∀ j l, own j ≠ rival l) (col : Column k q) :
    (oneDateLabels own rival i col).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  rcases oneDateLabel_cases own rival i ha with ⟨_,h₁⟩ | h₁ <;>
    rcases oneDateLabel_cases own rival i hb with ⟨_,h₂⟩ | h₂
  · exact own.injective (h₁.trans h₂.symm)
  · exact (hDisjoint a b (h₁.trans h₂.symm)).elim
  · exact (hDisjoint b a (h₂.trans h₁.symm)).elim
  · exact rival.injective (h₁.trans h₂.symm)

end SubadditiveProphet.Construction
