import SubadditiveProphet.Budgets.FiniteHarris
import SubadditiveProphet.Budgets.FiveGeometry
import SubadditiveProphet.Budgets.FiveEventBounds

/-! Turn overlap counts and four-plus-one dates into residual Bernoulli tests. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction IndependentTests
noncomputable section

variable {ι : Type} {k q : ℕ}

private theorem slotTest_eq {J : Finset ι} {W : ι → Construction.Path k q}
    {a b : ι} {ha : a∈J} {hb : b∈J} {i l : Fin k}
    (h : slotTest J W a ha i = slotTest J W b hb l) : i=l ∧ W a i=W b l :=
  ⟨congrArg (fun t : Test J W => t.2.val) h,congrArg Sigma.fst h⟩

theorem unanimousDates_subset_pairDates {J : Finset ι} {W : ι → Construction.Path k q}
    {a b : ι} (ha : a∈J) (hb : b∈J) :
    unanimousDates J W ⊆ pairDates W a b := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2 a ha b hb⟩

private theorem recordTests_inter_eq {J : Finset ι} {W : ι → Construction.Path k q}
    {a b : ι} (ha : a∈J) (hb : b∈J) :
    recordTests J W a ∩ recordTests J W b = (pairDates W a b).image (slotTest J W a ha) := by
  classical
  ext t
  simp only [recordTests,dif_pos ha,dif_pos hb,mem_inter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,rfl⟩,⟨l,h⟩⟩
    obtain ⟨rfl,hW⟩ := slotTest_eq h
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,hW.symm⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,⟨i,Sigma.subtype_ext ((mem_filter.mp hi).2).symm rfl⟩⟩

theorem residual_union_card {J : Finset ι} {W : ι → Construction.Path k q}
    {a b j : ι} (ha : a∈J) (hb : b∈J) (hj : j∈J) :
    ((recordTests J W a \ commonTests J W j hj) ∪ (recordTests J W b \ commonTests J W j hj)).card =
      2*k-(pairDates W a b).card-(unanimousDates J W).card := by
  classical
  let C := commonTests J W j hj
  let A := recordTests J W a
  let B := recordTests J W b
  have hI : (A ∩ B).card = (pairDates W a b).card := by
    dsimp only [A,B]
    rw [recordTests_inter_eq ha hb,card_image_of_injective _ (slotTest_inj J W a ha)]
  have hU : (A ∪ B).card+(pairDates W a b).card=2*k := by
    rw [← hI,card_union_add_card_inter]
    dsimp only [A,B]
    rw [card_recordTests J W a ha,card_recordTests J W b hb]
    omega
  change ((A \ C) ∪ (B \ C)).card = _
  rw [← union_sdiff_distrib,card_sdiff_of_subset ((commonTests_subset J W j hj a ha).trans subset_union_left),
    card_commonTests]
  change (A∪B).card-(unanimousDates J W).card = _
  omega

private theorem four_one_witness {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) {i : Fin k} (hi : i∈fourOneDates J W) :
    ∃ a∈J, ∃ j∈J, W j i ≠ W a i ∧ ∀ l∈J, j≠l → W l i=W a i := by
  classical
  obtain ⟨a,ha,hA⟩ := (mem_filter.mp hi).2
  let T := J \ dateClass J W i a
  have hT : T.card=1 := by
    unfold T
    rw [card_sdiff_of_subset (dateClass_subset J W i a),hJ,hA]
  obtain ⟨j,hj⟩ := card_eq_one.mp hT
  have hmem : j∈T := by simp [hj]
  have hJj := (mem_sdiff.mp hmem).1
  refine ⟨a,ha,j,hJj,fun h => (mem_sdiff.mp hmem).2 (mem_filter.mpr ⟨hJj,h⟩),?_⟩
  intro l hl hne
  by_contra hw
  have hm : l∈T := mem_sdiff.mpr ⟨hl,fun h => hw (mem_filter.mp h).2⟩
  rw [hj,mem_singleton] at hm
  exact hne hm.symm

def selectedFourSymbol {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) (i : fourOneDates J W) : ι :=
  (four_one_witness hJ i.property).choose

private theorem selectedFour_mem {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) (i : fourOneDates J W) : selectedFourSymbol hJ i∈J :=
  (four_one_witness hJ i.property).choose_spec.1

def selectedFourOutsider {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) (i : fourOneDates J W) : ι :=
  (four_one_witness hJ i.property).choose_spec.2.choose

private theorem selectedFour_spec {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) (i : fourOneDates J W) :
    selectedFourOutsider hJ i∈J ∧
      W (selectedFourOutsider hJ i) i ≠ W (selectedFourSymbol hJ i) i ∧
      ∀ l∈J, selectedFourOutsider hJ i≠l → W l i=W (selectedFourSymbol hJ i) i :=
  (four_one_witness hJ i.property).choose_spec.2.choose_spec

private def fourOneTest {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) (i : fourOneDates J W) : Test J W :=
  slotTest J W (selectedFourSymbol hJ i) (selectedFour_mem hJ i) i.val

private theorem fourOneTest_inj {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) : Function.Injective (fourOneTest (W := W) hJ) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun t : Test J W => t.2.val) h

def fourOneTests {J : Finset ι} {W : ι → Construction.Path k q} (hJ : J.card=5)
    (j : ι) : Finset (Test J W) := by
  classical
  exact (univ.filter fun i : fourOneDates J W => selectedFourOutsider hJ i=j).image (fourOneTest hJ)

theorem fourOneTests_disjoint_own {J : Finset ι} {W : ι → Construction.Path k q}
    {j : ι} (hJ : J.card=5) (hj : j∈J) :
    Disjoint (fourOneTests (W := W) hJ j) (recordTests J W j) := by
  classical
  apply disjoint_left.mpr
  intro t ht hT
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  simp only [recordTests,dif_pos hj] at hT
  obtain ⟨l,_,hl⟩ := mem_image.mp hT
  obtain ⟨he,hW⟩ := slotTest_eq hl
  rw [he,← (mem_filter.mp hi).2] at hW
  exact (selectedFour_spec hJ i).2.1 hW

theorem fourOneTests_subset_residual {J : Finset ι} {W : ι → Construction.Path k q}
    {j l a : ι} (hJ : J.card=5) (hl : l∈J) (ha : a∈J) (hne : j≠l) :
    fourOneTests (W := W) hJ j ⊆ recordTests J W l \ commonTests J W a ha := by
  classical
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have hO := (mem_filter.mp hi).2
  have hW := (selectedFour_spec hJ i).2.2 l hl (hO.trans_ne hne)
  apply mem_sdiff.mpr
  constructor
  · simp only [recordTests,dif_pos hl]
    exact mem_image.mpr ⟨i,mem_univ _,Sigma.subtype_ext hW rfl⟩
  · intro hC
    obtain ⟨u,hu,he⟩ := mem_image.mp hC
    have he' := (slotTest_eq he).1
    exact disjoint_left.mp (five_dates_disjoint J W hJ) (he' ▸ hu) i.property

theorem card_fourOneTests_union {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) :
    (J.biUnion (fourOneTests (W := W) hJ)).card = (fourOneDates J W).card := by
  classical
  have he : J.biUnion (fourOneTests (W := W) hJ) = univ.image (fourOneTest hJ) := by
    ext a
    constructor
    · intro ha
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem _ (mem_univ i)
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨_,(selectedFour_spec hJ i).1,mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  rw [he,card_image_of_injective _ (fourOneTest_inj hJ),card_univ,Fintype.card_coe]

theorem sum_card_fourOneTests {J : Finset ι} {W : ι → Construction.Path k q}
    (hJ : J.card=5) :
    ∑ j ∈ J, (fourOneTests (W := W) hJ j).card = (fourOneDates J W).card := by
  classical
  rw [← card_fourOneTests_union (W := W) hJ]
  symm
  apply card_biUnion
  intro j _ l _ hne
  apply disjoint_left.mpr
  intro t ht ht'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  obtain ⟨a,ha,he⟩ := mem_image.mp ht'
  obtain rfl := fourOneTest_inj hJ he
  exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp ha).2)

private theorem mem_fiveOutside {J : Finset ι} {a b l : ι} :
    l∈fiveOutside J a b ↔ l∈J ∧ l≠a ∧ l≠b := by
  classical
  simp [fiveOutside,not_or]

theorem five_pair_partition [DecidableEq ι] {J : Finset ι} {a b c d : ι} (hJ : J.card=5)
    (hp : (a,b)∈J.offDiag) (hq : (c,d)∈(fiveOutside J a b).offDiag) :
    ∃ j∈J, J={a,b,c,d,j} := by
  classical
  obtain ⟨ha,hb,hab⟩ := mem_offDiag.mp hp
  obtain ⟨hc,hd,hcd⟩ := mem_offDiag.mp hq
  let S := fiveOutside J a b
  have hsub : ({c,d}:Finset ι) ⊆ S := insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hd⟩
  have hC : (S \ {c,d}).card=1 := by
    rw [card_sdiff_of_subset hsub,card_fiveOutside ha hb hab hJ]
    simp [hcd]
  obtain ⟨j,hj⟩ := card_eq_one.mp hC
  have hjS : j∈S := sdiff_subset (show j∈S \ {c,d} by simp [hj])
  refine ⟨j,fiveOutside_subset J a b hjS,?_⟩
  ext l
  constructor
  · intro hl
    by_cases hla : l=a
    · simp [hla]
    by_cases hlb : l=b
    · simp [hlb]
    by_cases hlc : l=c
    · simp [hlc]
    by_cases hld : l=d
    · simp [hld]
    have hL : l∈S \ {c,d} := mem_sdiff.mpr ⟨mem_fiveOutside.mpr ⟨hl,hla,hlb⟩,by simp [hlc,hld]⟩
    have hl' : l=j := by simpa [hj] using hL
    simp [hl']
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl)
    · exact ha
    · exact hb
    · exact fiveOutside_subset J a b hc
    · exact fiveOutside_subset J a b hd
    · exact fiveOutside_subset J a b hjS

end
end SubadditiveProphet.Budgets
