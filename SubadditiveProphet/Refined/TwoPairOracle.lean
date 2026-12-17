import SubadditiveProphet.Refined.TwoComplementaryTests

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition Construction
noncomputable section
variable {k q : ℕ}

def pairAnchors (W : Fin 2 → Construction.Path k q) (s t : Fin k) : Good k q :=
  fun c => if c = W 0 s then s else t

def pairColumns (W : Fin 2 → Construction.Path k q) (s t : Fin k) : Finset (Column k q) := {W 0 s,W 1 t}

def soleMissMask {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) : Finset (Σ c, A c) :=
  (univ.erase s).map (pathTest (W 0) (hW 0)) ∪ (univ.erase t).map (pathTest (W 1) (hW 1))

theorem soleMissMask_card_le {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) : (soleMissMask W hW s t).card ≤ 2*k := by
  classical
  unfold soleMissMask
  refine (card_union_le _ _).trans ?_
  simp only [card_map,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

theorem stageMask_subset_soleMiss_left {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) (ht : t ∉ synchronousDates W) :
    StageMasks.prefixTests hW 0 s ⊆ soleMissMask W hW s t := by
  classical
  unfold StageMasks.prefixTests soleMissMask
  apply union_subset_union
  · apply map_subset_map.mpr
    exact fun a ha => mem_erase.mpr ⟨(mem_Iio.mp ha).ne,mem_univ _⟩
  · apply map_subset_map.mpr
    exact fun a ha => mem_erase.mpr ⟨fun he => ht (he ▸ ha),mem_univ _⟩

def pairReport {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (s t : Fin k) (bits : Finset (Σ c, A c)) : Construction.TestOracle k q :=
  insertedTestOracle (pairColumns W s t) (pairAnchors W s t) A bits

private theorem pairPrescribed (W : Fin 2 → Construction.Path k q) (s t : Fin k)
    (h : W 0 s ≠ W 1 t) (c : Column k q) (a : Fin k) :
    (c ∈ pairColumns W s t ∧ pairAnchors W s t c = a) ↔
      (c = W 0 s ∧ s = a) ∨ (c = W 1 t ∧ t = a) := by
  classical
  by_cases hc : c = W 0 s
  · subst c
    simp [pairColumns,pairAnchors,h]
  · simp [pairColumns,pairAnchors,hc]

theorem pairReport_sole_left {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) (h : W 0 s ≠ W 1 t)
    (ht : t ∉ synchronousDates W) (bits : Finset (Σ c, A c)) :
    Construction.soleIn (W 0) s (pairReport W s t bits) ↔
      Disjoint bits ((univ.erase s).map (pathTest (W 0) (hW 0))) := by
  classical
  have hLookup (a : Fin k) : pairReport W s t bits (W 0 a) a ↔
      a = s ∨ pathTest (W 0) (hW 0) a ∈ bits := by
    unfold pairReport insertedTestOracle
    rw [pairPrescribed W s t h]
    have hn : ¬(W 0 a = W 1 t ∧ t = a) := by
      rintro ⟨he,rfl⟩
      exact ht (mem_filter.mpr ⟨mem_univ _,he⟩)
    simp only [hn,or_false]
    have hh : W 0 a = W 0 s ∧ s = a ↔ a = s := by
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨rfl,rfl⟩
    rw [hh]
    exact or_congr_right ⟨fun ⟨_,hmem⟩ => hmem,fun hmem => ⟨hW 0 a,hmem⟩⟩
  unfold Construction.soleIn
  simp_rw [hLookup]
  constructor
  · intro hSub
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hb
    exact (mem_erase.mp hd).1 ((hSub d).mp (Or.inr ha))
  · intro hSub d
    exact ⟨fun h => h.elim id (fun ha => by
      by_contra hd
      exact disjoint_left.mp hSub ha (mem_map.mpr ⟨d,mem_erase.mpr ⟨hd,mem_univ _⟩,rfl⟩)),Or.inl⟩

theorem pairReport_swap {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (s t : Fin k) (h : W 0 s ≠ W 1 t) (bits : Finset (Σ c, A c)) (c : Column k q) (a : Fin k) :
    pairReport W s t bits c a ↔ pairReport (fun j => W j.rev) t s bits c a := by
  have h' : W ((0:Fin 2).rev) t ≠ W ((1:Fin 2).rev) s := by simpa [Fin.rev] using h.symm
  unfold pairReport insertedTestOracle
  rw [pairPrescribed W s t h,pairPrescribed (fun j => W j.rev) t s h']
  simp only [show (0:Fin 2).rev = 1 by decide,show (1:Fin 2).rev = 0 by decide]
  tauto

theorem pairReport_eq_insert_rival {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) (h : W 0 s ≠ W 1 t)
    (bits : Finset (Σ c, A c)) (c : Column k q) (a : Fin k) :
    pairReport W s t bits c a ↔ insertedTestOracle {W 0 s} (fun _ => s) A
      (insert (pathTest (W 1) (hW 1) t) bits) c a := by
  classical
  unfold pairReport insertedTestOracle
  rw [pairPrescribed W s t h,mem_singleton]
  have hTag : (∃ hh : a ∈ A c, Sigma.mk c ⟨a,hh⟩ ∈ insert (pathTest (W 1) (hW 1) t) bits) ↔
      (c = W 1 t ∧ t = a) ∨ ∃ hh : a ∈ A c, Sigma.mk c ⟨a,hh⟩ ∈ bits := by
    constructor
    · rintro ⟨hh,hm⟩
      rcases mem_insert.mp hm with hEq | hOld
      · exact Or.inl ⟨congrArg Sigma.fst hEq,(congrArg (fun z : Σ c, A c => z.2.val) hEq).symm⟩
      · exact Or.inr ⟨hh,hOld⟩
    · rintro (⟨rfl,rfl⟩ | ⟨hh,hm⟩)
      · exact ⟨hW 1 t,mem_insert_self _ _⟩
      · exact ⟨hh,mem_insert_of_mem hm⟩
  rw [hTag]
  tauto

theorem pairReport_eq_insert_focal {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) (h : W 0 s ≠ W 1 t)
    (bits : Finset (Σ c, A c)) (c : Column k q) (a : Fin k) :
    pairReport W s t bits c a ↔ insertedTestOracle {W 1 t} (fun _ => t) A
      (insert (pathTest (W 0) (hW 0) s) bits) c a := by
  have h' : W ((0:Fin 2).rev) t ≠ W ((1:Fin 2).rev) s := by simpa [Fin.rev] using h.symm
  exact (pairReport_swap W s t h bits c a).trans
    (pairReport_eq_insert_rival (fun j => W j.rev) (fun j => hW j.rev) t s h' bits c a)

def allPairTests {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) : Finset (Σ c, A c) :=
  univ.map (pathTest (W 0) (hW 0)) ∪ univ.map (pathTest (W 1) (hW 1))

theorem allPairTests_card_le {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) : (allPairTests W hW).card ≤ 2*k := by
  unfold allPairTests
  refine (card_union_le _ _).trans ?_
  simp [two_mul]

theorem map_path_subset_allPairTests {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (j : Fin 2) (S : Finset (Fin k)) :
    S.map (pathTest (W j) (hW j)) ⊆ allPairTests W hW := by
  have h : S.map (pathTest (W j) (hW j)) ⊆ univ.map (pathTest (W j) (hW j)) :=
    map_subset_map.mpr (subset_univ S)
  fin_cases j
  · exact h.trans subset_union_left
  · exact h.trans subset_union_right

theorem stageMasks_subset_allPairTests {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (j : Fin 2) (i : Fin k) :
    StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i ⊆ allPairTests W hW := by
  unfold StageMasks.prefixTests StageMasks.deficit
  exact union_subset (union_subset (map_path_subset_allPairTests W hW j _) (map_path_subset_allPairTests W hW j.rev _))
    (map_path_subset_allPairTests W hW j.rev _)

theorem pairReport_sole_of_disjoint {A : Column k q → Finset (Fin k)} (W : Fin 2 → Construction.Path k q)
    (hW : ∀ j d, d ∈ A (W j d)) (s t : Fin k) (h : W 0 s ≠ W 1 t)
    (hs : s ∉ synchronousDates W) (ht : t ∉ synchronousDates W) (bits : Finset (Σ c, A c))
    (hB : Disjoint bits (allPairTests W hW)) :
    Construction.soleIn (W 0) s (pairReport W s t bits) ∧
      Construction.soleIn (W 1) t (pairReport W s t bits) := by
  classical
  have hL := (pairReport_sole_left W hW s t h ht bits).mpr (hB.mono_right (by
    unfold allPairTests
    exact (map_subset_map.mpr (erase_subset _ _)).trans subset_union_left))
  have h' : W ((0:Fin 2).rev) t ≠ W ((1:Fin 2).rev) s := by simpa [Fin.rev] using h.symm
  have hs' : s ∉ synchronousDates (fun j => W j.rev) := by
    intro hh
    have hh' := (mem_filter.mp hh).2
    exact hs (mem_filter.mpr ⟨mem_univ _,by simpa [Fin.rev,eq_comm] using hh'⟩)
  have hR := (pairReport_sole_left (fun j => W j.rev) (fun j => hW j.rev) t s h' hs' bits).mpr
    (hB.mono_right (by
      unfold allPairTests
      exact (map_subset_map.mpr (erase_subset _ _)).trans subset_union_right))
  refine ⟨hL,?_⟩
  intro a
  exact (pairReport_swap W s t h bits _ _).trans (hR a)

end
end SubadditiveProphet.Refined.TwoBaseline
