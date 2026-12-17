import SubadditiveProphet.Refined.ThreeDateErasure

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Finset Filter Topology
open scoped BigOperators

set_option maxRecDepth 10000

private def halfCheck (i : ℕ) : Bool := decide (2*units i ≤ scale)

private theorem half_certificate : ((List.range bins).all halfCheck) = true := by decide +kernel

private theorem units_half (i : Fin bins) : 2*units i ≤ scale :=
  of_decide_eq_true (List.all_eq_true.mp half_certificate i.val (List.mem_range.mpr i.isLt))

private theorem weight_le_scale {k : ℕ} (p : GridTriple k) : weight p ≤ scale := by
  have h₀ := units_half (p 0).1
  have h₁ := units_half (p 1).1
  have h₂ := units_half (p 2).1
  unfold weight gridWeight binWeight excess
  omega

private theorem gridDate_card_le (k : ℕ) : Fintype.card (GridDate k) ≤ k := by
  simp only [GridDate,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_div_le _ _

private theorem third_coordinate (j l : Fin 3) (h : j ≠ l) :
    ∃ m : Fin 3, ∀ i, i = j ∨ i = l ∨ i = m := by
  fin_cases j <;> fin_cases l <;> first
  | exact (h rfl).elim
  | exact ⟨0, by decide⟩
  | exact ⟨1, by decide⟩
  | exact ⟨2, by decide⟩

private theorem diagonal_card {k : ℕ} (j l : Fin 3) (h : j ≠ l) :
    ((univ : Finset (GridTriple k)).filter (fun p => p j = p l)).card ≤ k^2 := by
  obtain ⟨m,hm⟩ := third_coordinate j l h
  let S := (univ : Finset (GridTriple k)).filter (fun p => p j = p l)
  let f (p : GridTriple k) := (p j,p m)
  have hinj : Set.InjOn f S := by
    intro p hp q hq he
    have hj := congrArg Prod.fst he
    have hk := congrArg Prod.snd he
    have heP := (mem_filter.mp hp).2
    have heQ := (mem_filter.mp hq).2
    funext i
    rcases hm i with rfl | rfl | rfl
    · exact hj
    · exact heP.symm.trans (hj.trans heQ)
    · exact hk
  have hc : S.card ≤ (univ : Finset (GridDate k × GridDate k)).card :=
    card_le_card_of_injOn f (fun _ _ => mem_univ _) hinj
  rw [card_univ,Fintype.card_prod,←pow_two] at hc
  exact hc.trans (pow_le_pow_left' (gridDate_card_le k) 2)

def finiteSelector {k : ℕ} (D : Finset (Fin k)) : Finset (GridTriple k) :=
  (retained D).filter fun p => 0 < weight p ∧ Function.Injective p

def chosenDates {k : ℕ} (D : Finset (Fin k)) : Finset (Fin 3 → Fin k) :=
  (finiteSelector D).map (dateTuple k)

theorem chosenDates_clean {k : ℕ} (D : Finset (Fin k)) {p : Fin 3 → Fin k}
    (hp : p ∈ chosenDates D) : (∀ j, p j ∉ D) ∧ Function.Injective p := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  exact ⟨(mem_filter.mp (mem_filter.mp hq).1).2,
    fun _ _ he => (mem_filter.mp hq).2.2 (decodeDate_injective he)⟩

private theorem erasure_repeated {k : ℕ} (D : Finset (Fin k)) :
    (∑ p ∈ retained D, weight p) ≤ ∑ p ∈ finiteSelector D, weight p + 9 * (k^2 * scale) := by
  classical
  let S := retained D
  let F := finiteSelector D
  have hsub : F ⊆ S := filter_subset _ _
  let bad (p : GridTriple k) (j l : Fin 3) := j ≠ l ∧ p j = p l
  have hpoint (p : GridTriple k) (hp : p ∈ S \ F) :
      weight p ≤ ∑ j : Fin 3, ∑ l : Fin 3, if bad p j l then weight p else 0 := by
    by_cases hzero : weight p = 0
    · simp [hzero]
    · have hni : ¬ Function.Injective p := by
        intro hj
        exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,Nat.pos_of_ne_zero hzero,hj⟩)
      unfold Function.Injective at hni
      push Not at hni
      obtain ⟨j,l,he,hn⟩ := hni
      have hl := single_le_sum (s := (univ : Finset (Fin 3)))
        (f := fun l => if bad p j l then weight p else 0) (fun _ _ => Nat.zero_le _) (mem_univ l)
      rw [if_pos (show bad p j l from ⟨hn,he⟩)] at hl
      exact hl.trans (single_le_sum (s := (univ : Finset (Fin 3)))
        (f := fun j => ∑ l : Fin 3, if bad p j l then weight p else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j))
  have hdiag (j l : Fin 3) :
      ∑ p ∈ S \ F, (if bad p j l then weight p else 0) ≤ k^2*scale := by
    by_cases hjl : j = l
    · subst l
      simp [bad]
    · rw [← sum_filter]
      let B := (S \ F).filter (fun p => bad p j l)
      have hB : B ⊆ (univ : Finset (GridTriple k)).filter (fun p => p j = p l) :=
        fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.2⟩
      have hc := (card_le_card hB).trans (diagonal_card j l hjl)
      calc
        _ ≤ ∑ _ ∈ B, scale := sum_le_sum fun p _ => weight_le_scale p
        _ ≤ _ := by
          rw [sum_const,Nat.nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ hc
  have hRest : (∑ p ∈ S \ F, weight p) ≤ 9*(k^2*scale) := by
    calc
      _ ≤ ∑ p ∈ S \ F, ∑ j : Fin 3, ∑ l : Fin 3, if bad p j l then weight p else 0 :=
        sum_le_sum hpoint
      _ = ∑ j : Fin 3, ∑ l : Fin 3, ∑ p ∈ S \ F, if bad p j l then weight p else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
      _ ≤ ∑ _j : Fin 3, ∑ _l : Fin 3, k^2*scale :=
        sum_le_sum fun j _ => sum_le_sum fun l _ => hdiag j l
      _ = _ := by simp [sum_const]; ring
  rw [← sum_sdiff hsub]
  exact (add_le_add hRest (le_refl _)).trans_eq (Nat.add_comm _ _)

theorem finite_selector_weight {k : ℕ} (D : Finset (Fin k)) :
    (k/bins)^3 * totalWeight ≤ (∑ p ∈ finiteSelector D, weight p) +
      3 * (D.card * (k/bins)^2 * rowWeight[0]?.getD 0) + 9 * (k^2 * scale) := by
  have h := retained_grid_weight D
  have h' := erasure_repeated D
  omega

end SubadditiveProphet.Refined.ThreeDateCertificate
