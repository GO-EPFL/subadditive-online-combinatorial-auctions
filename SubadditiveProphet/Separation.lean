import Mathlib.Tactic

/-! Integer certificates for affine inequalities on the simplex of the fifteen
partitions of four records. Entries of a row are its values at the vertices. -/
namespace SubadditiveProphet.Separation
open Finset

abbrev Row := List ℤ
abbrev Certificate := List (ℕ × Row)

def coefficient (C : Certificate) (j : ℕ) : ℤ :=
  (C.map fun (w,r) => (w : ℤ) * r[j]?.getD 0).sum

def passes (C : Certificate) : Bool :=
  (List.range 15).all (fun j => decide (0 < coefficient C j)) &&
    C.all (fun z => z.2.length == 15)

def rowValue (p : Fin 15 → ℝ) (r : Row) : ℝ :=
  ∑ j, p j * (r[j.val]?.getD 0 : ℤ)

private theorem sum_identity (C : Certificate) (p : Fin 15 → ℝ) :
    ∑ j, p j * (coefficient C j.val : ℝ) =
      (C.map fun z => (z.1 : ℝ)*rowValue p z.2).sum := by
  induction C with
  | nil => simp [coefficient]
  | cons z tail ih =>
    simp only [coefficient, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, mul_add, sum_add_distrib] at *
    rw [ih]
    congr 1
    unfold rowValue
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

/-- If all vertex coefficients of the weighted row sum are positive, a
probability vector cannot satisfy the selected inequalities simultaneously. -/
theorem excludes (C : Certificate) (ok : passes C = true)
    (p : Fin 15 → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1) :
    ¬ ∀ z ∈ C, rowValue p z.2 ≤ 0 := by
  intro hbad
  have hcol : ∀ j : Fin 15, 0 < coefficient C j.val := by
    intro j
    have h := (Bool.and_eq_true_iff.mp ok).1
    exact of_decide_eq_true (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
  have hpos : 0 < ∑ j, p j * (coefficient C j.val : ℝ) := by
    obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
      by_contra! h
      have hle : ∑ j, p j ≤ 0 := sum_nonpos fun k _ => h k
      linarith
    apply sum_pos' (fun k _ => mul_nonneg (hp k) (by exact_mod_cast (hcol k).le))
    exact ⟨j,mem_univ _,mul_pos hj (by exact_mod_cast hcol j)⟩
  rw [sum_identity] at hpos
  have hnon : (C.map fun z => (z.1 : ℝ)*rowValue p z.2).sum ≤ 0 := by
    apply (List.sum_nonneg (M := ℝᵒᵈ))
    intro v hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hbad _ hz)
  linarith

end SubadditiveProphet.Separation
