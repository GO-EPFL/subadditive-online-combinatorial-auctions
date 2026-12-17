import SubadditiveProphet.Refined.ThreeDateGrid
import SubadditiveProphet.Refined.ThreeDateGain

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Finset
open scoped BigOperators

set_option maxRecDepth 10000

abbrev GridTriple (k : ℕ) := Fin 3 → GridDate k

def tupleEquiv (α : Type) : (Fin 3 → α) ≃ α × α × α where
  toFun p := (p 0,p 1,p 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

def weight {k : ℕ} (p : GridTriple k) : ℕ := gridWeight (p 0) (p 1) (p 2)

private theorem weight_eq_sum {k : ℕ} (p : GridTriple k) :
    weight p = (∑ j : Fin 3, units (p j).1) - scale := by
  simp [weight,gridWeight,binWeight,excess,Fin.sum_univ_three]

def swapCoordinates {k : ℕ} (j : Fin 3) : GridTriple k ≃ GridTriple k where
  toFun p t := p (Equiv.swap 0 j t)
  invFun p t := p (Equiv.swap 0 j t)
  left_inv p := by funext t; simp
  right_inv p := by funext t; simp

theorem swap_at_zero {k : ℕ} (j : Fin 3) (p : GridTriple k) :
    swapCoordinates j p 0 = p j := by simp [swapCoordinates]

theorem weight_swap {k : ℕ} (j : Fin 3) (p : GridTriple k) :
    weight (swapCoordinates j p) = weight p := by
  rw [weight_eq_sum,weight_eq_sum]
  refine congrArg (fun s : ℕ => s - scale) ?_
  exact Fintype.sum_equiv (Equiv.swap 0 j) _ _ (fun _ => rfl)

private theorem sum_filter_first {k : ℕ} (P : GridDate k → Prop) [DecidablePred P] :
    (∑ p ∈ (univ : Finset (GridTriple k)).filter (fun p => P (p 0)), weight p) =
      ∑ a ∈ univ.filter P, ∑ b : GridDate k, ∑ c : GridDate k, gridWeight a b c := by
  rw [sum_filter]
  have h := Fintype.sum_equiv (tupleEquiv (GridDate k))
    (fun p => if P (p 0) then weight p else 0)
    (fun a => if P a.1 then gridWeight a.1 a.2.1 a.2.2 else 0) (fun _ => rfl)
  rw [h,Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : P a <;> simp [ha,Fintype.sum_prod_type]

theorem total_grid_weight (k : ℕ) :
    (∑ p : GridTriple k, weight p) = (k/bins)^3 * totalWeight := by
  have h := sum_filter_first (k := k) (fun _ => True)
  simp only [filter_true_of_mem,implies_true] at h
  exact h.trans (grid_total_weight k)

private theorem rowWeight_cap (a : Fin bins) :
    rowWeight[a.val]?.getD 0 ≤ rowWeight[0]?.getD 0 := by
  rw [← section_weight_exact a]
  exact section_weight_le a

def dateTuple (k : ℕ) : GridTriple k ↪ (Fin 3 → Fin k) where
  toFun p j := decodeDate (p j)
  inj' := fun _ _ h => funext fun j => decodeDate_injective (congrFun h j)

def retained {k : ℕ} (D : Finset (Fin k)) : Finset (GridTriple k) :=
  univ.filter fun p => ∀ j, dateTuple k p j ∉ D

private theorem coordinate_erasure {k : ℕ} (D : Finset (Fin k)) (j : Fin 3) :
    (∑ p ∈ (univ : Finset (GridTriple k)).filter (fun p => dateTuple k p j ∈ D), weight p) ≤
      D.card * (k/bins)^2 * rowWeight[0]?.getD 0 := by
  classical
  let bad (a : GridDate k) : Prop := decodeDate a ∈ D
  have hswap :
      (∑ p ∈ (univ : Finset (GridTriple k)).filter (fun p => dateTuple k p j ∈ D), weight p) =
      ∑ p ∈ (univ : Finset (GridTriple k)).filter (fun p => bad (p 0)), weight p := by
    apply Finset.sum_equiv (swapCoordinates j)
    · intro p
      simp [swap_at_zero, bad, dateTuple]
    · intro p _
      exact (weight_swap j p).symm
  rw [hswap,sum_filter_first bad]
  let erased := (univ : Finset (GridDate k)).filter bad
  have hc : erased.card ≤ D.card := by
    rw [← card_map (dateEmbedding k)]
    apply card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact (mem_filter.mp ha).2
  calc
    _ ≤ ∑ _a ∈ erased, (k/bins)^2 * rowWeight[0]?.getD 0 := by
      apply sum_le_sum
      intro a _
      rw [grid_section_weight]
      exact Nat.mul_le_mul_left _ (rowWeight_cap a.1)
    _ ≤ _ := by
      rw [sum_const,Nat.nsmul_eq_mul,mul_assoc]
      exact Nat.mul_le_mul_right _ hc

set_option maxHeartbeats 2000000 in
theorem retained_grid_weight {k : ℕ} (D : Finset (Fin k)) :
    (k/bins)^3 * totalWeight ≤ (∑ p ∈ retained D, weight p) +
      3 * (D.card * (k/bins)^2 * rowWeight[0]?.getD 0) := by
  classical
  let F := retained D
  let bad (p : GridTriple k) (j : Fin 3) := dateTuple k p j ∈ D
  have hDiff : (univ : Finset (GridTriple k)) \ F =
      univ.filter (fun p => ∃ j, bad p j) := by
    ext p
    simp [F,retained,bad,not_forall]
  have hwhole : (∑ p : GridTriple k, weight p) ≤ (∑ p ∈ F, weight p) +
      ∑ j : Fin 3, ∑ p ∈ (univ : Finset (GridTriple k)).filter (fun p => bad p j), weight p := by
    rw [← sum_sdiff (subset_univ F), hDiff, add_comm (∑ p ∈ univ.filter (fun p => ∃ j, bad p j), weight p)]
    apply Nat.add_le_add_left
    simp_rw [sum_filter]
    rw [sum_comm (s := (univ : Finset (Fin 3)))]
    apply sum_le_sum
    intro p _
    split_ifs with hp
    · obtain ⟨j,hj⟩ := hp
      simpa only [if_pos hj] using
        (single_le_sum (f := fun t : Fin 3 => if bad p t then weight p else 0)
          (fun t _ => Nat.zero_le _) (mem_univ j))
    · exact Nat.zero_le _
  rw [← total_grid_weight]
  have hcoords :
      (∑ j : Fin 3, ∑ p ∈ (univ : Finset (GridTriple k)).filter (fun p => bad p j), weight p) ≤
        3 * (D.card * (k/bins)^2 * rowWeight[0]?.getD 0) := by
    calc
      _ ≤ ∑ _j : Fin 3, D.card * (k/bins)^2 * rowWeight[0]?.getD 0 :=
        sum_le_sum fun j _ => coordinate_erasure D j
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  exact hwhole.trans (add_le_add (le_refl _) hcoords)

end SubadditiveProphet.Refined.ThreeDateCertificate
