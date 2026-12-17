import SubadditiveProphet.Refined.FiberTests
import SubadditiveProphet.Refined.SliceSum
import SubadditiveProphet.Refined.OutsidePairAccounting

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition IndependentTests
noncomputable section
variable {k q : ℕ}

def allowedRivalDates (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) : Finset (Fin k) :=
  if Schedule.early i then legalEarlyDates W j i else ∅

def deficitRivalDates (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) : Finset (Fin k) :=
  univ \ (synchronousDates W ∪ allowedRivalDates W j i)

theorem allowedRivalDates_early {W : Fin 2 → Construction.Path k q} {i t : Fin k} {j : Fin 2}
    (h : t ∈ allowedRivalDates W j i) : Schedule.early i ∧ Schedule.early t := by
  classical
  unfold allowedRivalDates at h
  split_ifs at h with hi
  · exact ⟨hi,(mem_cleanEarlyDates.mp (mem_filter.mp h).1).1⟩
  · exact (notMem_empty _ h).elim

theorem allowedRivalDates_nonshared {W : Fin 2 → Construction.Path k q} {i t : Fin k} {j : Fin 2}
    (h : t ∈ allowedRivalDates W j i) : t ∉ synchronousDates W := by
  classical
  have h' := (mem_filter.mp (by simpa [allowedRivalDates,(allowedRivalDates_early h).1] using h :
    t ∈ legalEarlyDates W j i)).1
  exact fun ht => (mem_cleanEarlyDates.mp h').2 ((mem_filter.mp ht).2)

theorem deficitDates_card_lower (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    k ≤ (deficitRivalDates W j i).card + (synchronousDates W).card + Schedule.earlyCount k := by
  classical
  have hAllowed : (allowedRivalDates W j i).card ≤ Schedule.earlyCount k := by
    let e : Fin (Schedule.earlyCount k) ↪ Fin k := Fin.castLEEmb (by unfold Schedule.earlyCount; omega)
    have hSub : allowedRivalDates W j i ⊆ univ.map e := by
      intro t ht
      have h := (allowedRivalDates_early ht).2
      exact mem_map.mpr ⟨⟨t.val,by unfold Schedule.earlyCount; omega⟩,mem_univ _,rfl⟩
    simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card hSub
  have hUnion := card_union_le (synchronousDates W) (allowedRivalDates W j i)
  have h := card_sdiff_add_card_eq_card (subset_univ (synchronousDates W ∪ allowedRivalDates W j i))
  rw [card_univ,Fintype.card_fin] at h
  unfold deficitRivalDates
  omega

theorem complementaryDates_rival_mem {W : Fin 2 → Construction.Path k q} {s t : Fin k}
    (h : (s,t) ∈ complementaryDates W) : t ∈ deficitRivalDates W 0 s ∧ s ∈ deficitRivalDates W 1 t := by
  classical
  obtain ⟨hs,ht,hE⟩ := (mem_filter.mp h).2
  exact ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim ht (fun h => hE (allowedRivalDates_early h))⟩,
    mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hs (fun h =>
      let hh := allowedRivalDates_early h
      hE ⟨hh.2,hh.1⟩)⟩⟩

def pathTest {A : Column k q → Finset (Fin k)} (W : Construction.Path k q)
    (hA : ∀ d, d ∈ A (W d)) : Fin k ↪ (Σ c, A c) where
  toFun d := ⟨W d,⟨d,hA d⟩⟩
  inj' _ _ h := W.injective (congrArg Sigma.fst h)

theorem pathTest_eq_iff {A : Column k q → Finset (Fin k)} (V W : Construction.Path k q)
    (hV : ∀ d, d ∈ A (V d)) (hW : ∀ d, d ∈ A (W d)) (i d : Fin k) :
    pathTest V hV i = pathTest W hW d ↔ i = d ∧ V i = W d := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Σ c, A c => p.2.val) h,congrArg Sigma.fst h⟩
  · rintro ⟨rfl,he⟩
    unfold pathTest
    exact Sigma.subtype_ext he rfl

namespace StageMasks

variable {A : Column k q → Finset (Fin k)} {W : Fin 2 → Construction.Path k q}
variable (hW : ∀ j d, d ∈ A (W j d)) (j : Fin 2) (i : Fin k)

def prefixTests : Finset (Σ c, A c) :=
  (Iio i).map (pathTest (W j) (hW j)) ∪ (synchronousDates W).map (pathTest (W j.rev) (hW j.rev))

def deficit : Finset (Σ c, A c) :=
  (deficitRivalDates W j i).map (pathTest (W j.rev) (hW j.rev))

def allowed : Finset (Σ c, A c) :=
  (allowedRivalDates W j i).map (pathTest (W j.rev) (hW j.rev))

private theorem disjoint_prefix_rival {D : Finset (Fin k)} (hD : Disjoint (synchronousDates W) D) :
    Disjoint (prefixTests hW j i) (D.map (pathTest (W j.rev) (hW j.rev))) := by
  classical
  unfold prefixTests
  apply disjoint_union_left.mpr
  constructor
  · apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨s,_,rfl⟩ := mem_map.mp hu
    obtain ⟨t,ht,he⟩ := mem_map.mp hv
    obtain ⟨rfl,he⟩ := (pathTest_eq_iff (W j.rev) (W j) (hW j.rev) (hW j) t s).mp he
    exact disjoint_left.mp hD ((reverse_eq_iff j t).mp he) ht
  · exact (disjoint_map _).mpr hD

theorem prefix_deficit_disjoint : Disjoint (prefixTests hW j i) (deficit hW j i) := by
  apply disjoint_prefix_rival hW j i
  exact disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp ht).2 (mem_union_left _ h))

theorem prefix_allowed_disjoint : Disjoint (prefixTests hW j i) (allowed hW j i) := by
  apply disjoint_prefix_rival hW j i
  exact disjoint_left.mpr (fun _ h ht => allowedRivalDates_nonshared ht h)

theorem deficit_allowed_disjoint : Disjoint (deficit hW j i) (allowed hW j i) := by
  unfold deficit allowed
  apply (disjoint_map _).mpr
  exact disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp h).2 (mem_union_right _ ht))

theorem union_eq : prefixTests hW j i ∪ deficit hW j i ∪ allowed hW j i =
    (Iio i).map (pathTest (W j) (hW j)) ∪ univ.map (pathTest (W j.rev) (hW j.rev)) := by
  classical
  have hDate : synchronousDates W ∪ deficitRivalDates W j i ∪ allowedRivalDates W j i = univ := by
    ext t
    simp only [deficitRivalDates,mem_union,mem_sdiff,mem_univ,true_and,iff_true]
    tauto
  unfold prefixTests deficit allowed
  rw [union_assoc,union_assoc,← map_union,← map_union]
  congr 1
  rw [← union_assoc,hDate]

theorem union_card : (prefixTests hW j i ∪ deficit hW j i ∪ allowed hW j i).card =
    k+i.val-(synchronousDates W ∩ Iio i).card := by
  classical
  rw [union_eq]
  let O := (Iio i).map (pathTest (W j) (hW j))
  let V := univ.map (pathTest (W j.rev) (hW j.rev))
  have hInter : O ∩ V = (synchronousDates W ∩ Iio i).map (pathTest (W j) (hW j)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,rfl⟩ := mem_map.mp (mem_inter.mp hx).1
      obtain ⟨t,_,ht⟩ := mem_map.mp (mem_inter.mp hx).2
      obtain ⟨rfl,he⟩ := (pathTest_eq_iff (W j.rev) (W j) (hW j.rev) (hW j) t s).mp ht
      exact mem_map.mpr ⟨t,mem_inter.mpr ⟨(reverse_eq_iff j t).mp he,hs⟩,rfl⟩
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
      obtain ⟨htS,htI⟩ := mem_inter.mp ht
      exact mem_inter.mpr ⟨mem_map.mpr ⟨t,htI,rfl⟩,mem_map.mpr ⟨t,mem_univ _,
        (pathTest_eq_iff (W j.rev) (W j) (hW j.rev) (hW j) t t).mpr ⟨rfl,(reverse_eq_iff j t).mpr htS⟩⟩⟩
  have h := card_union_add_card_inter O V
  rw [hInter,card_map] at h
  have hO : O.card = i.val := by simp [O]
  have hV : V.card = k := by simp [V]
  change (O ∪ V).card = _
  omega

end StageMasks

/-- In the baseline piece, all rival hits outside the legal dates are
forbidden, while the legal dates may supply at most one hit. -/
theorem rival_miss_or_sole_iff {X : Construction.TestOracle k q} (W : Construction.Path k q)
    (D : Finset (Fin k)) :
    (Construction.missesIn W X ∨ ∃ d ∈ D, Construction.soleIn W d X) ↔
      (∀ j, X (W j) j → j ∈ D) ∧ (∀ j t, X (W j) j → X (W t) t → j = t) := by
  classical
  constructor
  · rintro (h | ⟨d,hd,h⟩)
    · exact ⟨fun j hj => (h j hj).elim,fun j _ hj _ => (h j hj).elim⟩
    · exact ⟨fun j hj => ((h j).mp hj).symm ▸ hd,fun j t hj ht => ((h j).mp hj).trans ((h t).mp ht).symm⟩
  · rintro ⟨hD,hUnique⟩
    by_cases h : ∃ d, X (W d) d
    · obtain ⟨d,hd⟩ := h
      exact Or.inr ⟨d,hD d hd,fun j => ⟨fun h => hUnique j d h hd,fun he => he.symm ▸ hd⟩⟩
    · exact Or.inl fun j hj => h ⟨j,hj⟩

/-- Characterize the baseline piece on the common label space. This is
valid for independent bit reports as well as categorical reports. -/
theorem baseline_pattern_masks {A : Column k q → Finset (Fin k)} {W : Fin 2 → Construction.Path k q}
    (hW : ∀ j d, d ∈ A (W j d)) (j : Fin 2) (i : Fin k) (bits : Finset (Σ c, A c))
    (X : Construction.TestOracle k q)
    (hOwn : ∀ d < i, X (W j d) d ↔ pathTest (W j) (hW j) d ∈ bits)
    (hRival : ∀ d, X (W j.rev d) d ↔ pathTest (W j.rev) (hW j.rev) d ∈ bits) :
    ((∀ d < i, ¬X (W j d) d) ∧
      (Construction.missesIn (W j.rev) X ∨ ∃ d ∈ allowedRivalDates W j i, Construction.soleIn (W j.rev) d X)) ↔
      Disjoint bits (StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i) ∧
        (bits ∩ StageMasks.allowed hW j i).card ≤ 1 := by
  classical
  rw [rival_miss_or_sole_iff]
  have hPartition (t : Fin k) : t ∉ allowedRivalDates W j i ↔
      t ∈ synchronousDates W ∨ t ∈ deficitRivalDates W j i := by
    simp only [deficitRivalDates,mem_sdiff,mem_univ,true_and,mem_union]
    have h (ht : t ∈ allowedRivalDates W j i) := allowedRivalDates_nonshared ht
    tauto
  have hMiss : Disjoint bits (StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i) ↔
      (∀ d < i, ¬X (W j d) d) ∧ ∀ t, X (W j.rev t) t → t ∈ allowedRivalDates W j i := by
    unfold StageMasks.prefixTests StageMasks.deficit
    simp only [disjoint_union_right]
    constructor
    · rintro ⟨⟨hO,hS⟩,hI⟩
      refine ⟨fun t ht hx => disjoint_left.mp hO ((hOwn t ht).mp hx) (mem_map.mpr ⟨t,mem_Iio.mpr ht,rfl⟩),?_⟩
      intro t ht
      by_contra hn
      rcases (hPartition t).mp hn with hs | hi
      · exact disjoint_left.mp hS ((hRival t).mp ht) (mem_map.mpr ⟨t,hs,rfl⟩)
      · exact disjoint_left.mp hI ((hRival t).mp ht) (mem_map.mpr ⟨t,hi,rfl⟩)
    · rintro ⟨hO,hR⟩
      refine ⟨⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩,disjoint_left.mpr ?_⟩
      · intro x hx hx'
        obtain ⟨t,ht,rfl⟩ := mem_map.mp hx'
        exact hO t (mem_Iio.mp ht) ((hOwn t (mem_Iio.mp ht)).mpr hx)
      · intro x hx hx'
        obtain ⟨t,ht,rfl⟩ := mem_map.mp hx'
        exact allowedRivalDates_nonshared (hR t ((hRival t).mpr hx)) ht
      · intro x hx hx'
        obtain ⟨t,ht,rfl⟩ := mem_map.mp hx'
        exact (mem_sdiff.mp ht).2 (mem_union_right _ (hR t ((hRival t).mpr hx)))
  rw [hMiss]
  constructor
  · rintro ⟨hO,hR,hUnique⟩
    refine ⟨⟨hO,hR⟩,card_le_one.mpr ?_⟩
    intro x hx y hy
    obtain ⟨s,_,rfl⟩ := mem_map.mp (mem_inter.mp hx).2
    obtain ⟨t,_,rfl⟩ := mem_map.mp (mem_inter.mp hy).2
    rw [hUnique s t ((hRival s).mpr (mem_inter.mp hx).1) ((hRival t).mpr (mem_inter.mp hy).1)]
  · rintro ⟨⟨hO,hR⟩,hUnique⟩
    refine ⟨hO,hR,fun s t hs ht => (pathTest (W j.rev) (hW j.rev)).injective ?_⟩
    exact card_le_one.mp hUnique _ (mem_inter.mpr ⟨(hRival s).mp hs,mem_map.mpr ⟨s,hR s hs,rfl⟩⟩)
      _ (mem_inter.mpr ⟨(hRival t).mp ht,mem_map.mpr ⟨t,hR t ht,rfl⟩⟩)

end
end SubadditiveProphet.Refined.TwoBaseline
