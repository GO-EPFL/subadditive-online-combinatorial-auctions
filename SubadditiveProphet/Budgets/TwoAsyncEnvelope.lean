import SubadditiveProphet.Construction.OverlapProfile
import SubadditiveProphet.Construction.TestPatterns

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Construction CommonPartition IndependentTests
open scoped BigOperators
noncomputable section

variable {k q : ℕ}

private def twoLabelFamily (W : Fin 2 → Construction.Path k q) := overlapLabels (univ : Finset (Fin 2)) W

private def twoBit (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    Σ l, twoLabelFamily W l :=
  ⟨W j i,⟨i,mem_overlapLabels.mpr ⟨j,mem_univ _,rfl⟩⟩⟩

private theorem twoBit_date {W : Fin 2 → Construction.Path k q} {j j' : Fin 2} {i i' : Fin k}
    (h : twoBit W j i = twoBit W j' i') : i=i' :=
  congrArg (fun u : Σ l, twoLabelFamily W l => u.2.val) h

private theorem twoBit_mixed_ne (W : Fin 2 → Construction.Path k q) {i h : Fin k} (hi : W 0 i ≠ W 1 i) :
    twoBit W 0 i ≠ twoBit W 1 h := by
  intro he
  have hd := twoBit_date he
  subst h
  exact hi (congrArg Sigma.fst he)

private def pairPattern (W : Fin 2 → Construction.Path k q) (d : Fin k × Fin k) :
    Finset (Σ l, twoLabelFamily W l) := {twoBit W 0 d.1,twoBit W 1 d.2}

private def twoTestReport (W : Fin 2 → Construction.Path k q) (x : Good k q) :
    Finset (Σ l, twoLabelFamily W l) :=
  sigmaHitsEquiv (fun l => observedHits (twoLabelFamily W l) (x l))

private theorem reportMem (W : Fin 2 → Construction.Path k q) (x : Good k q) (u : Σ l,twoLabelFamily W l) :
    u ∈ twoTestReport W x ↔ x u.1 = u.2.val := by
  simp only [twoTestReport,sigmaHitsEquiv,Equiv.coe_fn_mk,mem_sigma,mem_univ,true_and,mem_observedHits]
  exact eq_comm

private theorem bitMem (W : Fin 2 → Construction.Path k q) (x : Good k q) (j : Fin 2) (h : Fin k) :
    twoBit W j h ∈ twoTestReport W x ↔ x (W j h) = h := reportMem W x _

private theorem exactPairPattern_iff (W : Fin 2 → Construction.Path k q) (x : Good k q)
    (d : Fin k × Fin k) (h₀ : W 0 d.1 ≠ W 1 d.1) (h₁ : W 0 d.2 ≠ W 1 d.2) :
    twoTestReport W x = pairPattern W d ↔ sole (W 0) d.1 x ∧ sole (W 1) d.2 x := by
  constructor
  · intro he
    refine ⟨fun j => ?_,fun j => ?_⟩
    · constructor
      · intro hj
        have hm := (bitMem W x 0 j).mpr hj
        rw [he] at hm
        rcases mem_insert.mp hm with h | h
        · exact twoBit_date h
        · have hd := twoBit_date (mem_singleton.mp h)
          subst j
          exact False.elim (twoBit_mixed_ne W h₁ (mem_singleton.mp h))
      · intro hj
        subst j
        apply (bitMem W x 0 _).mp
        rw [he]
        exact mem_insert_self _ _
    · constructor
      · intro hj
        have hm := (bitMem W x 1 j).mpr hj
        rw [he] at hm
        rcases mem_insert.mp hm with h | h
        · exact False.elim (twoBit_mixed_ne W h₀ h.symm)
        · exact twoBit_date (mem_singleton.mp h)
      · intro hj
        subst j
        apply (bitMem W x 1 _).mp
        rw [he]
        exact mem_insert_of_mem (mem_singleton_self _)
  · rintro ⟨hs0,hs1⟩
    ext u
    constructor
    · intro h
      have hh := (reportMem W x u).mp h
      obtain ⟨j,_,he⟩ := mem_overlapLabels.mp u.2.property
      have hm : u = twoBit W j u.2.val := by
        apply Sigma.ext he.symm
        have hpred (b : Fin k) : b ∈ twoLabelFamily W u.1 ↔
            b ∈ twoLabelFamily W (twoBit W j u.2.val).1 := by
          change b ∈ twoLabelFamily W u.1 ↔ b ∈ twoLabelFamily W (W j u.2.val)
          rw [he]
        exact (Subtype.heq_iff_coe_eq hpred (a1 := u.2)
          (a2 := (twoBit W j u.2.val).2)).mpr rfl
      have hh' : x (W j u.2.val) = u.2.val := by rw [he]; exact hh
      rw [hm]
      fin_cases j
      · have h := (hs0 u.2.val).mp hh'
        rw [h]
        exact mem_insert_self _ _
      · have h := (hs1 u.2.val).mp hh'
        rw [h]
        exact mem_insert_of_mem (mem_singleton_self _)
    · intro h
      rcases mem_insert.mp h with he | he
      · subst u
        exact (bitMem W x 0 _).mpr ((hs0 d.1).mpr rfl)
      · obtain rfl := mem_singleton.mp he
        exact (bitMem W x 1 _).mpr ((hs1 d.2).mpr rfl)

/-- An item is in the asynchronous shared-return envelope when each of the
two records has a sole hit and their dates are a selected pair. -/
def twoAsyncEnvelope (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k)) :
    Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∃ d ∈ F, sole (W 0) d.1 x ∧ sole (W 1) d.2 x

/-- The envelope pays one exact Bernoulli pair probability per selected
date pair and one uniform categorical comparison error for the whole union. -/
theorem twoAsyncEnvelope_approx (hk : 0 < k) (W : Fin 2 → Construction.Path k q)
    (F : Finset (Fin k × Fin k))
    (hleg : ∀ d∈F, W 0 d.1 ≠ W 1 d.1 ∧ W 0 d.2 ≠ W 1 d.2) :
    |inventoryMass (twoAsyncEnvelope W F) -
      (F.card:ℚ)*(1/(k:ℚ))^2*(Schedule.w k)^(overlapTestCount univ W-2)| ≤ 4/(k:ℚ) := by
  classical
  let A := twoLabelFamily W
  let P := F.attach.image (fun d => pairPattern W d.val)
  let f (t : Finset (Σ l, A l)) : ℚ := if t ∈ P then 1 else 0
  have hObs (x : Good k q) :
      twoTestReport W x ∈ P ↔ x ∈ twoAsyncEnvelope W F := by
    simp only [P,twoAsyncEnvelope,mem_image,mem_attach,true_and,mem_filter,mem_univ]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d.val,d.property,(exactPairPattern_iff W x d.val (hleg _ d.property).1
        (hleg _ d.property).2).mp hd.symm⟩
    · rintro ⟨d,hd,hs⟩
      exact ⟨⟨d,hd⟩,((exactPairPattern_iff W x d (hleg _ hd).1 (hleg _ hd).2).mpr hs).symm⟩
  have hCard : P.card=F.card := by
    unfold P
    rw [card_image_of_injective (f := fun d : F => pairPattern W d.val) _ ?_,card_attach]
    intro d e he
    change pairPattern W d.val = pairPattern W e.val at he
    apply Subtype.ext
    apply Prod.ext
    · have H : twoBit W 0 d.val.1 ∈ pairPattern W e.val := he ▸ mem_insert_self _ _
      rcases mem_insert.mp H with h | h
      · exact twoBit_date h
      · exact False.elim (twoBit_mixed_ne W (hleg _ d.property).1 (mem_singleton.mp h))
    · have H : twoBit W 1 d.val.2 ∈ pairPattern W e.val := he ▸
          mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp H with h | h
      · exact False.elim (twoBit_mixed_ne W (hleg _ e.property).1 h.symm)
      · exact twoBit_date (mem_singleton.mp h)
  have hPattern (t : Finset (Σ l, A l)) (ht : t ∈ P) : t.card=2 := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp ht
    have h := twoBit_mixed_ne W (h := d.val.2) (hleg _ d.property).1
    simp [pairPattern,h]
  have hMax (l) : (A l).card ≤ 2 := by
    simpa [A,twoLabelFamily] using overlapLabels_card_le (univ : Finset (Fin 2)) W l
  have hCount : Fintype.card (Σ l, A l) = overlapTestCount univ W :=
    card_overlapLabels_eq_testCount univ W
  have hSum : ∑ l,(A l).card ≤ k*2 := by
    simp only [Fintype.card_sigma,Fintype.card_coe] at hCount
    rw [hCount]
    simpa using overlapTestCount_le (univ : Finset (Fin 2)) W
  have hf (t) : f t ∈ Set.Icc 0 1 := by dsimp [f]; split_ifs <;> norm_num
  have herr := (categorical_columns_expect_error hk A f hf).trans (columnError_le hk A hMax hSum)
  have hC : (categoricalColumns hk A).expect f = inventoryMass (twoAsyncEnvelope W F) := by
    rw [categoricalColumns,Law.expect_pushforward,uniform_columns_expect]
    have hfn : (fun x : Good k q => f (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) =
        saleIndicator (twoAsyncEnvelope W F) := by
      funext x
      exact if_congr (hObs x) rfl rfl
    rw [hfn,Fintype.expect_eq_sum_div_card,saleIndicator_sum]
    rfl
  have hD (hp : 0 ≤ 1/(k:ℚ)) (hp' : 1/(k:ℚ) ≤ 1) :
      (independentHits (1/(k:ℚ)) hp hp').expect f =
        (F.card:ℚ)*(1/(k:ℚ))^2*(Schedule.w k)^(overlapTestCount univ W-2) := by
    simp only [Law.expect,independentHits,f,mul_ite,mul_one,mul_zero,independent,Schedule.w]
    rw [sum_ite_mem,univ_inter]
    simp only [hCount]
    calc
      _ = ∑ _ ∈ P, (1/(k:ℚ))^2*(1-1/(k:ℚ))^(overlapTestCount univ W-2) := by
        apply sum_congr rfl
        intro p hp
        rw [hPattern p hp]
      _ = _ := by simp only [sum_const,nsmul_eq_mul,hCard,mul_assoc]
  rw [hC,hD] at herr
  norm_num at herr ⊢
  exact herr


/-- A pair selector's row in the appropriate record order. -/
def twoAsyncRow (F : Finset (Fin k × Fin k)) (j : Fin 2) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun h => if j=0 then (i,h)∈F else (h,i)∈F

/-- With only ordinary and asynchronous one-rival pieces, every returned
all-hit sale lies in the shared sole-hit envelope of the selector. -/
theorem returned_subset_twoAsyncEnvelope (R : Fin 2 → RegularRecord k q)
    (B : ∀ j, InventoryPieces (R j).val) (F : Finset (Fin k × Fin k))
    (hPieces : ∀ j i, (B j).piece i=∅ ∨
      RealizesInventoryPiece (R j).val i (.one (R j.rev).val.witness) ((B j).piece i) ∨
      RealizesInventoryPiece (R j).val i (.oneDate (R j.rev).val.witness (twoAsyncRow F j i))
        ((B j).piece i)) :
    allHitReturned univ (fun j => (R j).val) B ⊆
      twoAsyncEnvelope (fun j => (R j).val.witness) F := by
  classical
  intro x hx
  have ha : (∀ j : Fin 2, x ∈ opportunities (R j).val) ∧
      ∃ j : Fin 2, x ∈ (B j).charged := by
    simpa [allHitReturned] using hx
  obtain ⟨hAll,j,hCh⟩ := ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hCh
  have hOwn := (B j).unique_hit hi
  have hp := (mem_sdiff.mp (mem_filter.mp hi).1).1
  have hRival : ¬ misses (R j.rev).val.witness x :=
    fun h => (not_mem_opportunities_iff_misses _ _).mpr h (hAll j.rev)
  rcases hPieces j i with h | hp' | hp'
  · exact False.elim (notMem_empty _ (h ▸ hp))
  · exact False.elim (hRival ((hp' x).mp hp).2.2)
  · rcases ((hp' x).mp hp).2.2 with h | ⟨d,hd,hh⟩
    · exact False.elim (hRival h)
    · unfold twoAsyncEnvelope
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      fin_cases j
      · exact ⟨(i,d),by simpa [twoAsyncRow] using hd,hOwn,hh⟩
      · exact ⟨(d,i),by simpa [twoAsyncRow] using hd,hh,hOwn⟩

end
end SubadditiveProphet.Budgets.TwoRecords
