import SubadditiveProphet.Refined.TwoPieces
import SubadditiveProphet.Construction.TestPatterns

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset CommonPartition IndependentTests
open Construction (inventoryMass allHitGoods overlapLabels mem_overlapLabels overlapTestCount sole saleIndicator)
open SubadditiveProphet.Schedule (w)

variable {k q : ℕ}

noncomputable section

private def labels (W : Fin 2 → Construction.Path k q) := overlapLabels (univ : Finset (Fin 2)) W

private def bit (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    Σ l, labels W l :=
  ⟨W j i, ⟨i, mem_overlapLabels.mpr ⟨j, mem_univ _, rfl⟩⟩⟩

private def report (W : Fin 2 → Construction.Path k q) (x : Good k q) :
    Finset (Σ l, labels W l) :=
  sigmaHitsEquiv (fun l => observedHits (labels W l) (x l))

private theorem report_mem (W : Fin 2 → Construction.Path k q) (x : Good k q) (u : Σ l, labels W l) :
    u ∈ report W x ↔ x u.1 = u.2.val := by
  simp only [report,sigmaHitsEquiv,Equiv.coe_fn_mk,mem_sigma,mem_univ,true_and,mem_observedHits]
  exact eq_comm

private theorem bit_date {W : Fin 2 → Construction.Path k q} {j j' : Fin 2} {i i' : Fin k}
    (h : bit W j i = bit W j' i') : i = i' :=
  congrArg (fun u : Σ l, labels W l => u.2.val) h

private theorem exactSharedPattern (W : Fin 2 → Construction.Path k q) (x : Good k q) (i : Fin k)
    (hi : W 0 i = W 1 i) : report W x = {bit W 0 i} ↔ (∀ j, sole (W j) i x) := by
  have hSame (j : Fin 2) : W j i = W 0 i := by fin_cases j <;> first | rfl | exact hi.symm
  constructor
  · intro hr j h
    constructor
    · intro hh
      have hm := (report_mem W x (bit W j h)).mpr hh
      rw [hr] at hm
      exact bit_date (mem_singleton.mp hm)
    · rintro rfl
      rw [hSame j]
      apply (report_mem W x (bit W 0 h)).mp
      rw [hr]
      exact mem_singleton_self _
  · intro hs
    ext u
    constructor
    · intro hu
      have ht := (report_mem W x u).mp hu
      obtain ⟨j,_,he⟩ := mem_overlapLabels.mp u.2.property
      have ht' : x (W j u.2.val) = u.2.val := he.symm ▸ ht
      have hd := (hs j u.2.val).mp ht'
      have hc : u.1 = W 0 i := by rw [← he,hd,hSame j]
      apply mem_singleton.mpr
      apply Sigma.ext hc
      have hpred (b : Fin k) : b ∈ labels W u.1 ↔ b ∈ labels W (bit W 0 i).1 := by
        change b ∈ labels W u.1 ↔ b ∈ labels W (W 0 i)
        rw [hc]
      exact (Subtype.heq_iff_coe_eq hpred (a1 := u.2) (a2 := (bit W 0 i).2)).mpr hd
    · rintro hu
      obtain rfl := mem_singleton.mp hu
      exact (report_mem W x (bit W 0 i)).mpr ((hs 0 i).mpr rfl)

/-- The shared envelope has one prescribed hit bit per selected date.
Each date contributes the same Bernoulli mass, and the categorical comparison
error is charged once for the entire envelope. -/
theorem sharedEnvelope_approx (hk : 0 < k) (W : Fin 2 → Construction.Path k q)
    (S : Finset (Fin k)) (hS : ∀ i ∈ S, W 0 i = W 1 i) :
    |inventoryMass (sharedEnvelope W S) -
      (S.card : ℚ)*(1/(k:ℚ))*(w k)^(overlapTestCount univ W-1)| ≤ 4/(k:ℚ) := by
  classical
  let A := labels W
  let P := S.attach.image (fun i => ({bit W 0 i.val} : Finset (Σ l, A l)))
  let f (t : Finset (Σ l, A l)) : ℚ := if t ∈ P then 1 else 0
  have hObs (x : Good k q) : report W x ∈ P ↔ x ∈ sharedEnvelope W S := by
    simp only [P,sharedEnvelope,mem_image,mem_attach,true_and,mem_filter,mem_univ]
    constructor
    · rintro ⟨i,hi⟩
      have ht := (exactSharedPattern W x i (hS i i.property)).mp hi.symm
      exact ⟨i.val,i.property,ht 0,ht 1⟩
    · rintro ⟨i,hi,h₀,h₁⟩
      have ht : ∀ j, sole (W j) i x := by
        intro j
        fin_cases j
        · exact h₀
        · exact h₁
      exact ⟨⟨i,hi⟩,((exactSharedPattern W x i (hS i hi)).mpr ht).symm⟩
  have hCard : P.card = S.card := by
    unfold P
    rw [card_image_of_injective _ ?_,card_attach]
    intro i j h
    apply Subtype.ext
    exact bit_date (singleton_injective h)
  have hPattern (t : Finset (Σ l,A l)) (ht : t ∈ P) : t.card = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    simp
  have hMax l : (A l).card ≤ 2 := by
    simpa [A,labels] using Construction.overlapLabels_card_le (univ : Finset (Fin 2)) W l
  have hCount : Fintype.card (Σ l,A l) = overlapTestCount univ W :=
    Construction.card_overlapLabels_eq_testCount univ W
  have hSum : ∑ l,(A l).card ≤ k*2 := by
    simp only [Fintype.card_sigma,Fintype.card_coe] at hCount
    rw [hCount]
    simpa using Construction.overlapTestCount_le (univ : Finset (Fin 2)) W
  have hf (t) : f t ∈ Set.Icc 0 1 := by dsimp only [f]; split_ifs <;> norm_num
  have herr := (categorical_columns_expect_error hk A f hf).trans (columnError_le hk A hMax hSum)
  have hC : (categoricalColumns hk A).expect f = inventoryMass (sharedEnvelope W S) := by
    rw [categoricalColumns,Law.expect_pushforward,uniform_columns_expect]
    have hfn : (fun x : Good k q => f (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) =
        (fun x => saleIndicator (sharedEnvelope W S) x) := by
      funext x
      exact if_congr (hObs x) rfl rfl
    rw [hfn,Fintype.expect_eq_sum_div_card,Construction.saleIndicator_sum]
    rfl
  have hD (hp : 0 ≤ 1/(k:ℚ)) (hp' : 1/(k:ℚ) ≤ 1) :
      (independentHits (1/(k:ℚ)) hp hp').expect f =
        (S.card:ℚ)*(1/(k:ℚ))*(w k)^(overlapTestCount univ W-1) := by
    simp only [Law.expect,independentHits,f,mul_ite,mul_one,mul_zero,independent,
      SubadditiveProphet.Schedule.w]
    rw [sum_ite_mem,univ_inter]
    simp only [hCount]
    calc
      _ = ∑ _ ∈ P, (1/(k:ℚ))*(1-1/(k:ℚ))^(overlapTestCount univ W-1) := by
        apply sum_congr rfl
        intro p hp
        rw [hPattern p hp,pow_one]
      _ = _ := by simp only [sum_const,nsmul_eq_mul,hCard,mul_assoc]
  rw [hC,hD] at herr
  norm_num at herr ⊢
  exact herr

theorem asynchronous_shared_disjoint (W : Fin 2 → Construction.Path k q)
    (S : Finset (Fin k)) (hS : ∀ i ∈ S, W 0 i = W 1 i) :
    Disjoint (Budgets.TwoRecords.twoAsyncEnvelope W (cleanEarlyDates W ×ˢ cleanEarlyDates W))
      (sharedEnvelope W S) := by
  classical
  apply disjoint_left.mpr
  intro x ha hs
  obtain ⟨d,hd,h₀,_⟩ := (mem_filter.mp ha).2
  obtain ⟨i,hi,h₀',_⟩ := (mem_filter.mp hs).2
  have he : d.1 = i := (h₀' d.1).mp ((h₀ d.1).mpr rfl)
  exact (mem_cleanEarlyDates.mp (mem_product.mp hd).1).2 (he.symm ▸ hS i hi)

theorem returned_mass_upper (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (hS : ∀ i ∈ S, twoPaths R 0 i = twoPaths R 1 i) (hk : 0 < k) :
    let W := twoPaths R
    let D := cleanEarlyDates W
    let N := overlapTestCount univ W
    inventoryMass (univ.filter fun x => x ∈ Construction.allHitGoods univ (fun j => (R j).val) ∧
      ∃ j ∈ (univ : Finset (Fin 2)), x ∈ (baselinePieces R S j).charged) ≤
      (D.card:ℚ)^2*(1/(k:ℚ))^2*(w k)^(N-2) + (S.card:ℚ)*(1/(k:ℚ))*(w k)^(N-1) + 8/(k:ℚ) := by
  classical
  dsimp only
  let W := twoPaths R
  let D := cleanEarlyDates W
  let async := Budgets.TwoRecords.twoAsyncEnvelope W (D ×ˢ D)
  let shared := sharedEnvelope W S
  have hsubset := returned_subset_envelopes R S
  have hd : Disjoint async shared := asynchronous_shared_disjoint W S hS
  let returned := univ.filter fun x => x ∈ allHitGoods univ (fun j => (R j).val) ∧
      ∃ j ∈ (univ : Finset (Fin 2)), x ∈ (baselinePieces R S j).charged
  have hCard : (returned.card : ℚ) ≤ ((async ∪ shared).card : ℚ) := by exact_mod_cast card_le_card hsubset
  have hm := div_le_div_of_nonneg_right hCard (Nat.cast_nonneg (Fintype.card (Good k q)))
  rw [card_union_of_disjoint hd,Nat.cast_add,add_div] at hm
  change _ ≤ inventoryMass async + inventoryMass shared at hm
  have hasync := (abs_le.mp (Budgets.TwoRecords.twoAsyncEnvelope_approx hk W (D ×ˢ D) (fun p hp =>
    ⟨(mem_cleanEarlyDates.mp (mem_product.mp hp).1).2,(mem_cleanEarlyDates.mp (mem_product.mp hp).2).2⟩))).2
  have hshared := (abs_le.mp (sharedEnvelope_approx hk W S hS)).2
  rw [card_product,Nat.cast_mul,← pow_two] at hasync
  change inventoryMass async - _ ≤ _ at hasync
  change inventoryMass shared - _ ≤ _ at hshared
  apply hm.trans
  change _ ≤ (D.card:ℚ)^2*(1/(k:ℚ))^2*(w k)^(overlapTestCount univ W-2) +
    (S.card:ℚ)*(1/(k:ℚ))*(w k)^(overlapTestCount univ W-1) + 8/(k:ℚ)
  exact (add_le_add (sub_le_iff_le_add.mp hasync) (sub_le_iff_le_add.mp hshared)).trans_eq (by ring)

end

end SubadditiveProphet.Refined.TwoBaseline
