import SubadditiveProphet.Budgets.FiveHitGeometry

namespace SubadditiveProphet.Refined.Five
open Finset CommonPartition Budgets
noncomputable section
variable {ι : Type} {k q : ℕ}

def improvedDates (S : Finset ι) (W : ι → Construction.Path k q) (j : ι) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ W a i ≠ W j i ∧ W b i ≠ W j i

theorem mem_improvedDates {S : Finset ι} {W : ι → Construction.Path k q} {j : ι} {i : Fin k} :
    i ∈ improvedDates S W j ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ W a i ≠ W j i ∧ W b i ≠ W j i := by
  classical
  simp [improvedDates]

private theorem pairDates_mem (W : ι → Construction.Path k q) (a b : ι) (i : Fin k) :
    i ∈ pairDates W a b ↔ W a i = W b i := by simp [pairDates]

theorem improvedDates_eligible {J S : Finset ι} {W : ι → Construction.Path k q} {j : ι}
    (hS : S ⊆ J) (hj : j ∈ J) {i : Fin k} (hi : i ∈ improvedDates S W j) :
    j ∈ eligibleAt J W i := by
  classical
  obtain ⟨a,ha,b,hb,hab,ha',hb'⟩ := mem_improvedDates.mp hi
  refine mem_filter.mpr ⟨hj,?_⟩
  have h : ({a,b}:Finset ι) ⊆ J \ dateClass J W i j := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact mem_sdiff.mpr ⟨hS ha,fun h => ha' (mem_filter.mp h).2⟩
    · exact mem_sdiff.mpr ⟨hS hb,fun h => hb' (mem_filter.mp h).2⟩
  simpa [hab] using card_le_card h

/-- The two bad date sets have their unanimous dates in common. -/
theorem outsider_improved_count {J S : Finset ι} (hS : S ⊆ J) (h3 : S.card = 3)
    (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ S) (m : ℕ)
    (hm : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ m) :
    k+(unanimousDates J W).card ≤ (improvedDates S W j).card+2*m := by
  classical
  let E := unanimousDates J W
  have hc : 1 < (S.erase j).card := by rw [card_erase_of_mem hj,h3]; decide
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hc
  obtain ⟨haj,ha⟩ := mem_erase.mp ha
  obtain ⟨hbj,hb⟩ := mem_erase.mp hb
  let A := pairDates W a j
  let B := pairDates W b j
  have hE : E ⊆ A ∩ B := by
    intro i hi
    have he := (mem_filter.mp hi).2
    exact mem_inter.mpr ⟨(pairDates_mem W a j i).mpr (he a (hS ha) j (hS hj)),
      (pairDates_mem W b j i).mpr (he b (hS hb) j (hS hj))⟩
  have hSub : (univ : Finset (Fin k)) \ (A ∪ B) ⊆ improvedDates S W j := by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    exact mem_improvedDates.mpr ⟨a,ha,b,hb,hab,fun h => hn (mem_union_left _ ((pairDates_mem W a j i).mpr h)),
      fun h => hn (mem_union_right _ ((pairDates_mem W b j i).mpr h))⟩
  have hUnion := card_union_add_card_inter A B
  have hPart := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  have hLeft := card_le_card hSub
  have hCommon := card_le_card hE
  have hA := hm (a,j) (mem_offDiag.mpr ⟨ha,hj,haj⟩)
  have hB := hm (b,j) (mem_offDiag.mpr ⟨hb,hj,hbj⟩)
  change A.card ≤ m at hA
  change B.card ≤ m at hB
  rw [card_univ,Fintype.card_fin] at hPart
  change k+E.card ≤ _
  omega

def mainImproved (S : Finset ι) (W : ι → Construction.Path k q) (a b : ι) : Finset (Fin k) :=
  pairDates W a b ∩ improvedDates S W a

theorem mainImproved_both {S : Finset ι} {W : ι → Construction.Path k q} {a b : ι} {i : Fin k}
    (hi : i ∈ mainImproved S W a b) : i ∈ improvedDates S W a ∧ i ∈ improvedDates S W b := by
  obtain ⟨hEq,ha⟩ := mem_inter.mp hi
  have he := (pairDates_mem W a b i).mp hEq
  refine ⟨ha,?_⟩
  simpa only [mem_improvedDates,← he] using ha

theorem mainImproved_count_by_partition {J : Finset ι} (hJ : J.card = 5)
    (W : ι → Construction.Path k q) {a b : ι} (ha : a ∈ J) :
    (pairDates W a b).card ≤ (mainImproved (fiveOutside J a b) W a b).card+
      (unanimousDates J W).card+(fourOneDates J W).card := by
  classical
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let P := pairDates W a b
  have hSub : P \ (E ∪ Z) ⊆ mainImproved (fiveOutside J a b) W a b := by
    intro i hi
    obtain ⟨hP,hEZ⟩ := mem_sdiff.mp hi
    have he := (pairDates_mem W a b i).mp hP
    have hAll := eligibleAt_all_five W hJ i (fun h => hEZ (mem_union_left _ h)) (fun h => hEZ (mem_union_right _ h))
    have hEl : a ∈ eligibleAt J W i := hAll.symm ▸ ha
    have h₁ := (mem_filter.mp hEl).2
    obtain ⟨c,hc,d,hd,hcd⟩ := one_lt_card.mp (show 1 < (J \ dateClass J W i a).card by omega)
    have hOut {j : ι} (hj : j ∈ J \ dateClass J W i a) :
        j ∈ fiveOutside J a b ∧ W j i ≠ W a i := by
      obtain ⟨hj,hnot⟩ := mem_sdiff.mp hj
      have hn : W j i ≠ W a i := fun eq => hnot (mem_filter.mpr ⟨hj,eq⟩)
      refine ⟨mem_sdiff.mpr ⟨hj,?_⟩,hn⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun h => hn (by rw [h]),fun h => hn (by rw [h,he])⟩
    obtain ⟨hcS,hc'⟩ := hOut hc
    obtain ⟨hdS,hd'⟩ := hOut hd
    exact mem_inter.mpr ⟨hP,mem_improvedDates.mpr ⟨c,hcS,d,hdS,hcd,hc',hd'⟩⟩
  have hPart := card_le_card_sdiff_add_card (s := P) (t := E ∪ Z)
  have hSum := card_union_le E Z
  have hMono := card_le_card hSub
  change P.card ≤ _+E.card+Z.card
  omega

private theorem improvedDates_of_separation {S : Finset ι} (hS : S.card = 3)
    (W : ι → Construction.Path k q) (i : Fin k) (j : ι)
    (hSep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → W a i ≠ W b i) : i ∈ improvedDates S W j := by
  classical
  let C := S.filter fun l => W l i = W j i
  have hC : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra h
    exact hSep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 h
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hD : 1 < (S \ C).card := by
    have hsub : C ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset hsub,hS]
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hD
  exact mem_improvedDates.mpr ⟨a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp hb).1,hab,
    fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩),
    fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,h⟩)⟩

/-- The union of the three outsider coincidence sets counts every
unanimous date three times before the union is taken. -/
theorem mainImproved_count_by_separation {J S : Finset ι} (hS : S ⊆ J) (h3 : S.card = 3)
    (W : ι → Construction.Path k q) (a b : ι) (m : ℕ)
    (hm : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ m) :
    (pairDates W a b).card+2*(unanimousDates J W).card ≤ (mainImproved S W a b).card+3*m := by
  classical
  let E := unanimousDates J W
  obtain ⟨c,d,f,hcd,hcf,hdf,hEq⟩ := card_eq_three.mp h3
  have hc : c ∈ S := by simp [hEq]
  have hd : d ∈ S := by simp [hEq]
  have hf : f ∈ S := by simp [hEq]
  let C := pairDates W c d
  let D := pairDates W c f
  let F := pairDates W d f
  let P := pairDates W a b
  have hE {u v : ι} (hu : u ∈ S) (hv : v ∈ S) : E ⊆ pairDates W u v := by
    intro i hi
    exact (pairDates_mem W u v i).mpr ((mem_filter.mp hi).2 u (hS hu) v (hS hv))
  have hSub : P \ (C ∪ D ∪ F) ⊆ mainImproved S W a b := by
    intro i hi
    refine mem_inter.mpr ⟨(mem_sdiff.mp hi).1,improvedDates_of_separation h3 W i a ?_⟩
    have hh := (mem_sdiff.mp hi).2
    have hCD : W c i ≠ W d i := fun h => hh (mem_union_left _ (mem_union_left _ ((pairDates_mem W c d i).mpr h)))
    have hCF : W c i ≠ W f i := fun h => hh (mem_union_left _ (mem_union_right _ ((pairDates_mem W c f i).mpr h)))
    have hDF : W d i ≠ W f i := fun h => hh (mem_union_right _ ((pairDates_mem W d f i).mpr h))
    intro u hu v hv huv
    simp only [hEq,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | exact hCD | exact hCF | exact hDF |
        exact Ne.symm hCD | exact Ne.symm hCF | exact Ne.symm hDF
  have hCD := hm (c,d) (mem_offDiag.mpr ⟨hc,hd,hcd⟩)
  have hCF := hm (c,f) (mem_offDiag.mpr ⟨hc,hf,hcf⟩)
  have hDF := hm (d,f) (mem_offDiag.mpr ⟨hd,hf,hdf⟩)
  change C.card ≤ m at hCD
  change D.card ≤ m at hCF
  change F.card ≤ m at hDF
  have hBig : (C ∪ D ∪ F).card+2*E.card ≤ 3*m := by
    have h₁ := card_union_add_card_inter C D
    have h₂ := card_union_add_card_inter (C ∪ D) F
    have h₃ := card_le_card (subset_inter (hE hc hd) (hE hc hf))
    have h₄ := card_le_card (subset_inter ((hE hc hd).trans (subset_union_left : C ⊆ C ∪ D)) (hE hd hf))
    change E.card ≤ (C ∩ D).card at h₃
    change E.card ≤ ((C ∪ D) ∩ F).card at h₄
    omega
  have hPart := card_le_card_sdiff_add_card (s := P) (t := C ∪ D ∪ F)
  have hMono := card_le_card hSub
  change P.card+2*E.card ≤ _
  omega

end
end SubadditiveProphet.Refined.Five
