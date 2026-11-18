import SubadditiveProphet.Budgets.BaseRebate

/-! The witness geometry behind the four-plus-one dates in a family of five. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction
noncomputable section

variable {ι : Type} {k q : ℕ}

def dateClass (J : Finset ι) (W : ι → Construction.Path k q) (i : Fin k) (a : ι) : Finset ι :=
  J.filter fun b => W b i = W a i

def fourOneDates (J : Finset ι) (W : ι → Construction.Path k q) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => ∃ a ∈ J, (dateClass J W i a).card = 4

def pairDates (W : ι → Construction.Path k q) (a b : ι) : Finset (Fin k) :=
  univ.filter fun i => W a i = W b i

theorem pairDates_symm (W : ι → Construction.Path k q) (a b : ι) :
    pairDates W a b = pairDates W b a := by
  ext i
  simp [pairDates,eq_comm]

theorem dateClass_subset (J : Finset ι) (W : ι → Construction.Path k q) (i : Fin k) (a : ι) :
    dateClass J W i a ⊆ J := filter_subset _ _

theorem dateClass_unanimous (J : Finset ι) (W : ι → Construction.Path k q) (i : Fin k)
    (hi : i ∈ unanimousDates J W) (a : ι) (ha : a ∈ J) : dateClass J W i a = J :=
  filter_true_of_mem fun b hb => (mem_filter.mp hi).2 b hb a ha

theorem five_dates_disjoint (J : Finset ι) (W : ι → Construction.Path k q) (hJ : J.card=5) :
    Disjoint (unanimousDates J W) (fourOneDates J W) := by
  apply disjoint_left.mpr
  intro i hi hz
  obtain ⟨a,ha,hc⟩ := (mem_filter.mp hz).2
  rw [dateClass_unanimous J W i hi a ha,hJ] at hc
  omega

theorem five_date_count_bound (J : Finset ι) (W : ι → Construction.Path k q) (hJ : J.card=5) :
    (unanimousDates J W).card+(fourOneDates J W).card ≤ k := by
  classical
  rw [← card_union_of_disjoint (five_dates_disjoint J W hJ)]
  simpa using card_le_univ (unanimousDates J W ∪ fourOneDates J W)

def eligibleAt (J : Finset ι) (W : ι → Construction.Path k q) (i : Fin k) : Finset ι := by
  classical
  exact J.filter fun a => 2 ≤ (J \ dateClass J W i a).card

private theorem eligible_of_small_class {J : Finset ι} {W : ι → Construction.Path k q} {i : Fin k}
    {a : ι} (ha : a ∈ J) (hJ : J.card=5) (hcard : (dateClass J W i a).card ≤ 3) :
    a ∈ eligibleAt J W i := by
  classical
  refine mem_filter.mpr ⟨ha,?_⟩
  rw [card_sdiff_of_subset (dateClass_subset J W i a),hJ]
  omega

theorem eligibleAt_all_five {J : Finset ι} (W : ι → Construction.Path k q) (hJ : J.card=5)
    (i : Fin k) (hi : i ∉ unanimousDates J W) (hz : i ∉ fourOneDates J W) :
    eligibleAt J W i = J := by
  classical
  apply filter_true_of_mem
  intro a ha
  have hc := card_le_card (dateClass_subset J W i a)
  have hn : (dateClass J W i a).card ≠ 5 := by
    intro h5
    have he : dateClass J W i a = J :=
      (eq_iff_card_le_of_subset (dateClass_subset J W i a)).mp (by rw [h5,hJ])
    have hw (j : ι) (hj : j ∈ J) : W j i = W a i := by
      have hm : j ∈ dateClass J W i a := he.symm ▸ hj
      exact (mem_filter.mp hm).2
    exact hi (mem_filter.mpr ⟨mem_univ _,fun b hb d hd => (hw b hb).trans (hw d hd).symm⟩)
  have h4 : (dateClass J W i a).card ≠ 4 := fun h =>
    hz (mem_filter.mpr ⟨mem_univ _,⟨a,ha,h⟩⟩)
  have hle : (dateClass J W i a).card ≤ 3 := by omega
  exact (mem_filter.mp (eligible_of_small_class ha hJ hle)).2

/-- In a four-plus-one partition the singleton is eligible for the two-rival
rebate. Elsewhere every nonunanimous date has five eligible records. -/
theorem eligibleAt_nonunanimous {J : Finset ι} (W : ι → Construction.Path k q) (hJ : J.card=5)
    (i : Fin k) (hi : i ∉ unanimousDates J W) : 0 < (eligibleAt J W i).card := by
  classical
  by_cases hz : i ∈ fourOneDates J W
  · obtain ⟨a,_,hc⟩ := (mem_filter.mp hz).2
    have hd : (J \ dateClass J W i a).card = 1 := by
      rw [card_sdiff_of_subset (dateClass_subset J W i a),hJ,hc]
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (J \ dateClass J W i a).card)
    have hbJ := (mem_sdiff.mp hb).1
    have hdiff : W b i ≠ W a i := fun he => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbJ,he⟩)
    have hsub : dateClass J W i b ⊆ J \ dateClass J W i a := by
      intro s hs
      have hS := mem_filter.mp hs
      refine mem_sdiff.mpr ⟨hS.1,?_⟩
      exact fun h => hdiff (hS.2.symm.trans (mem_filter.mp h).2)
    have hsmall := card_le_card hsub
    rw [hd] at hsmall
    exact card_pos.mpr ⟨b,eligible_of_small_class hbJ hJ (by omega)⟩
  · rw [eligibleAt_all_five W hJ i hi hz,hJ]
    decide

private def coincidentPairs (S : Finset ι) (W : ι → Construction.Path k q) (i : Fin k) : Finset (ι×ι) := by
  classical
  exact S.offDiag.filter fun a => W a.1 i = W a.2 i

private theorem coincidentPairs_ge_class [DecidableEq ι] {J S : Finset ι} (W : ι → Construction.Path k q)
    (i : Fin k) (a : ι) : ((S ∩ dateClass J W i a).offDiag).card ≤ (coincidentPairs S W i).card := by
  classical
  apply card_le_card
  intro p hp
  have h := mem_offDiag.mp hp
  have ha := mem_inter.mp h.1
  have hb := mem_inter.mp h.2.1
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha.1,hb.1,h.2.2⟩,?_⟩
  exact ((mem_filter.mp ha.2).2).trans ((mem_filter.mp hb.2).2).symm

private theorem pairCount_sum (S : Finset ι) (W : ι → Construction.Path k q) :
    (∑ a ∈ S.offDiag, (pairDates W a.1 a.2).card) =
      ∑ i : Fin k, (coincidentPairs S W i).card := by
  classical
  simp only [pairDates,coincidentPairs,card_eq_sum_ones,sum_filter]
  rw [sum_comm]

private theorem coincident_unanimous {J S : Finset ι} (W : ι → Construction.Path k q)
    (hS : S ⊆ J) (i : Fin k) (hi : i ∈ unanimousDates J W) :
    coincidentPairs S W i = S.offDiag := by
  classical
  apply filter_true_of_mem
  intro p hp
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
  exact (mem_filter.mp hi).2 _ (hS ha) _ (hS hb)

private theorem coincide_on_fourOne {J S : Finset ι} (W : ι → Construction.Path k q)
    (hS : S ⊆ J) (i : Fin k) (hz : i ∈ fourOneDates J W) (hJ : J.card=5) :
    (S.card-1)*(S.card-2) ≤ (coincidentPairs S W i).card := by
  classical
  obtain ⟨a,_,hFour⟩ := (mem_filter.mp hz).2
  have hclass := dateClass_subset J W i a
  have hD := card_sdiff_add_card_inter S (dateClass J W i a)
  have hSub : S \ dateClass J W i a ⊆ J \ dateClass J W i a := sdiff_subset_sdiff_left (dateClass J W i a) hS
  have hC := card_le_card hSub
  rw [card_sdiff_of_subset hclass,hJ,hFour] at hC
  have hl := coincidentPairs_ge_class (J := J) (S := S) W i a
  rw [offDiag_card] at hl
  let s := (S ∩ dateClass J W i a).card
  have hmin : S.card-1 ≤ s := by omega
  have hmin' : S.card-2 ≤ s-1 := by omega
  have hh := Nat.mul_le_mul hmin hmin'
  have he : s*(s-1)=s*s-s := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  rw [he] at hh
  exact hh.trans hl

private theorem coincidence_count_control {J S : Finset ι} (W : ι → Construction.Path k q)
    (hJ : J.card=5) (hS : S⊆J) (cap : ℕ)
    (hcap : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ cap) :
    S.offDiag.card*(unanimousDates J W).card+
        ((S.card-1)*(S.card-2))*(fourOneDates J W).card ≤ S.offDiag.card*cap := by
  classical
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let low := (S.card-1)*(S.card-2)
  have hLower : (∑ i : Fin k, ((if i∈E then S.offDiag.card else 0)+(if i∈Z then low else 0))) ≤
      ∑ i : Fin k, (coincidentPairs S W i).card := by
    apply sum_le_sum
    intro i _
    by_cases he : i∈E
    · have hn : i ∉ Z := fun hz => disjoint_left.mp (five_dates_disjoint J W hJ) he hz
      simp only [if_pos he,if_neg hn,add_zero,coincident_unanimous W hS i he,le_refl]
    · by_cases hz : i∈Z
      · simp only [if_neg he,if_pos hz,zero_add,low]
        exact coincide_on_fourOne W hS i hz hJ
      · simp only [if_neg he,if_neg hz,zero_add,Nat.zero_le]
  have he : (univ.filter fun i => i∈E) = E := by ext i; simp
  have hz : (univ.filter fun i => i∈Z) = Z := by ext i; simp
  rw [sum_add_distrib,← sum_filter,← sum_filter,he,hz,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← pairCount_sum] at hLower
  have hUpper := sum_le_sum hcap
  rw [sum_const,nsmul_eq_mul] at hUpper
  calc
    _ ≤ ∑ a ∈ S.offDiag, (pairDates W a.1 a.2).card := by simpa [E,Z,low,Nat.mul_comm] using hLower
    _ ≤ _ := hUpper

theorem five_main_coincidence_constraint (J : Finset ι) (W : ι → Construction.Path k q)
    (hJ : J.card=5) (σ : ℕ) (hσ : ∀ p ∈ J.offDiag, (pairDates W p.1 p.2).card ≤ σ) :
    20*(unanimousDates J W).card+12*(fourOneDates J W).card ≤ 20*σ := by
  have h := coincidence_count_control W hJ (Subset.rfl (s := J)) σ hσ
  norm_num [offDiag_card,hJ] at h ⊢
  exact h

theorem five_outside_coincidence_constraint {J S : Finset ι} (W : ι → Construction.Path k q)
    (hJ : J.card=5) (hS : S⊆J) (hS₃ : S.card=3) (m : ℕ)
    (hm : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ m) :
    6*(unanimousDates J W).card+2*(fourOneDates J W).card ≤ 6*m := by
  have h := coincidence_count_control W hJ hS m hm
  norm_num [offDiag_card,hS₃] at h ⊢
  exact h

def fiveOutside (J : Finset ι) (a b : ι) : Finset ι := by
  classical
  exact J \ {a,b}

theorem fiveOutside_subset (J : Finset ι) (a b : ι) : fiveOutside J a b ⊆ J := by
  classical
  exact sdiff_subset

theorem card_fiveOutside {J : Finset ι} {a b : ι} (ha : a∈J) (hb : b∈J) (hne : a≠b)
    (hJ : J.card=5) : (fiveOutside J a b).card = 3 := by
  classical
  have hs : ({a,b}:Finset ι) ⊆ J := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  unfold fiveOutside
  rw [card_sdiff_of_subset hs,hJ]
  simp [hne]

private theorem exists_max_pair (S : Finset ι) (W : ι → Construction.Path k q) (hn : S.offDiag.Nonempty) :
    ∃ p ∈ S.offDiag, ∀ s ∈ S.offDiag,
      (pairDates W s.1 s.2).card ≤ (pairDates W p.1 p.2).card := by
  classical
  let A := S.offDiag.image fun p => (pairDates W p.1 p.2).card
  have hA : A.Nonempty := hn.image _
  obtain ⟨p,hp,he⟩ := mem_image.mp ((max'_mem A hA) : A.max' hA ∈ A)
  exact ⟨p,hp,fun s hs => (le_max' A _ (mem_image_of_mem _ hs)).trans_eq he.symm⟩

/-- Pick a largest pair and then a largest pair among its three outsiders. -/
theorem exists_ranked_five_pairs (J : Finset ι) (W : ι → Construction.Path k q) (hJ : J.card=5) :
    ∃ a b, (a,b) ∈ J.offDiag ∧
      (∀ p ∈ J.offDiag, (pairDates W p.1 p.2).card ≤ (pairDates W a b).card) ∧
      ∃ c d, (c,d) ∈ (fiveOutside J a b).offDiag ∧
        ∀ p ∈ (fiveOutside J a b).offDiag, (pairDates W p.1 p.2).card ≤ (pairDates W c d).card := by
  have hn : J.offDiag.Nonempty := card_pos.mp (by rw [offDiag_card,hJ]; decide)
  obtain ⟨⟨a,b⟩,hp,hmax⟩ := exists_max_pair J W hn
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
  let S := fiveOutside J a b
  have hs : S.card=3 := card_fiveOutside ha hb hne hJ
  have hs' : S.offDiag.Nonempty := card_pos.mp (by rw [offDiag_card,hs]; decide)
  obtain ⟨⟨c,d⟩,hq,hmax'⟩ := exists_max_pair S W hs'
  exact ⟨a,b,hp,hmax,c,d,hq,hmax'⟩

private def forbiddenOutsideDates (S : Finset ι) (W : ι → Construction.Path k q) : Finset (Fin k) := by
  classical
  exact (S.powersetCard 2).biUnion fun F =>
    univ.filter fun i => ∃ a ∈ F, ∃ b ∈ F, a≠b ∧ W a i = W b i

theorem forbiddenOutsideDates_card_le (S : Finset ι) (W : ι → Construction.Path k q) (hS : S.card=3)
    (m : ℕ) (hm : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ m) :
    (forbiddenOutsideDates S W).card ≤ 3*m := by
  classical
  unfold forbiddenOutsideDates
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ S.powersetCard 2, m := by
      apply sum_le_sum
      intro F hF
      obtain ⟨hFsub,hFcard⟩ := mem_powersetCard.mp hF
      obtain ⟨a,b,hab,hp⟩ := card_eq_two.mp hFcard
      have hfa : a∈F := by simp [hp]
      have hfb : b∈F := by simp [hp]
      have hf : (univ.filter fun i => ∃ a ∈ F, ∃ b ∈ F, a≠b ∧ W a i=W b i) =
          pairDates W a b := by
        ext i
        simp only [pairDates,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨c,hc,d,hd,hne,he⟩
          rw [hp,mem_insert,mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact (hne rfl).elim
          · exact he
          · exact he.symm
          · exact (hne rfl).elim
        · intro he
          exact ⟨a,hfa,b,hfb,hab,he⟩
      rw [hf]
      exact hm (a,b) (mem_offDiag.mpr ⟨hFsub hfa,hFsub hfb,hab⟩)
    _ = _ := by simp [sum_const,card_powersetCard,hS]

def bonusDates (S : Finset ι) (W : ι → Construction.Path k q) (a b : ι) : Finset (Fin k) :=
  pairDates W a b \ forbiddenOutsideDates S W

theorem bonusDates_card_ge (S : Finset ι) (W : ι → Construction.Path k q) (hS : S.card=3) (a b : ι)
    (m : ℕ) (hm : ∀ p ∈ S.offDiag, (pairDates W p.1 p.2).card ≤ m) :
    (pairDates W a b).card-3*m ≤ (bonusDates S W a b).card := by
  have h := card_sdiff_add_card_inter (pairDates W a b) (forbiddenOutsideDates S W)
  have he := (card_le_card (inter_subset_right : pairDates W a b ∩ forbiddenOutsideDates S W ⊆ forbiddenOutsideDates S W)).trans
    (forbiddenOutsideDates_card_le S W hS m hm)
  change _ ≤ (pairDates W a b \ forbiddenOutsideDates S W).card
  omega

theorem bonusDates_outer_separated {S : Finset ι} {W : ι → Construction.Path k q} {a b : ι}
    {i : Fin k} (hi : i∈bonusDates S W a b) :
    ∀ r∈S, ∀ s∈S, r≠s → W r i ≠ W s i := by
  classical
  intro r hr s hs hne h
  have hF : ({r,s}:Finset ι)∈S.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hr,singleton_subset_iff.mpr hs⟩,by simp [hne]⟩
  exact (mem_sdiff.mp hi).2 <| mem_biUnion.mpr ⟨_,hF,
    mem_filter.mpr ⟨mem_univ _,⟨r,by simp,s,by simp,hne,h⟩⟩⟩

theorem bonusDates_two_eligible {S : Finset ι} {W : ι → Construction.Path k q} {a b : ι}
    {i : Fin k} (hS : S.card=3) (hi : i∈bonusDates S W a b) (j : ι) :
    ∃ r ∈ S, ∃ s ∈ S, r≠s ∧ W r i ≠ W j i ∧ W s i ≠ W j i := by
  classical
  let C := S.filter fun l => W l i=W j i
  have hc : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    by_contra h
    exact (bonusDates_outer_separated hi r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 h)
      ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm)
  have hd : 1 < (S \ C).card := by
    have hsub : C ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset hsub,hS]
    omega
  obtain ⟨r,hr,s,hs,hne⟩ := one_lt_card.mp hd
  refine ⟨r,(mem_sdiff.mp hr).1,s,(mem_sdiff.mp hs).1,hne,?_,?_⟩
  · exact fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩)
  · exact fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)

end
end SubadditiveProphet.Budgets
