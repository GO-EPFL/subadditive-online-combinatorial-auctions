import SubadditiveProphet.Refined.TwoGridAlignment
import SubadditiveProphet.Refined.TwoPieces

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset

/-- On an aligned grid the finite early-window condition is constant on each
date bin, including its right endpoint. -/
theorem early_of_bin_iff {n m : ℕ} (hn : 16 ∣ n) (i : Fin n) (j : Fin m) :
    Schedule.early (binStage i j) ↔ 16*(i.val+1) ≤ 5*n := by
  rcases hn with ⟨a,rfl⟩
  have hle : (binStage i j).val+1 ≤ m*(i.val+1) := by
    change j.val+m*i.val+1 ≤ m*(i.val+1)
    rw [Nat.mul_add,Nat.mul_one]
    have h := j.isLt
    omega
  have hlo : m*i.val < (binStage i j).val+1 := by
    change m*i.val < j.val+m*i.val+1
    omega
  have hm := Nat.zero_lt_of_lt j.isLt
  change 16*((binStage i j).val+1) ≤ 5*(16*a*m) ↔ 16*(i.val+1) ≤ 5*(16*a)
  have he : 5*(16*a*m) = 16*(m*(5*a)) := by ring
  have he' : 5*(16*a) = 16*(5*a) := by ring
  rw [he,he', Nat.mul_le_mul_left_iff (by decide : 0 < 16), Nat.mul_le_mul_left_iff (by decide : 0 < 16)]
  constructor
  · intro h
    have hlt : m*i.val < m*(5*a) := hlo.trans_le h
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hm).mp hlt)
  · intro h
    exact hle.trans (Nat.mul_le_mul_left _ h)

def earlyDates (k : ℕ) : Finset (Fin k) := univ.filter Schedule.early

theorem earlyDates_card (k : ℕ) : (earlyDates k).card = 5*k/16 := by
  let p := 5*k/16
  have hp : p ≤ k := by unfold p; omega
  let e := Fin.castLEEmb hp
  have he : earlyDates k = univ.map e := by
    ext i
    simp only [earlyDates,mem_filter,mem_univ,true_and,mem_map,Schedule.early]
    constructor
    · intro hi
      exact ⟨⟨i.val,by unfold p; omega⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      have hj := j.isLt
      change 16*(j.val+1) ≤ 5*k
      unfold p at hj
      omega
  rw [he,card_map,card_univ,Fintype.card_fin]

def earlySharedDates {k q : ℕ} (W : Fin 2 → Construction.Path k q) : Finset (Fin k) :=
  (synchronousDates W).filter Schedule.early

theorem cleanEarly_add_shared_card {k q : ℕ} (W : Fin 2 → Construction.Path k q) :
    (cleanEarlyDates W).card+(earlySharedDates W).card = 5*k/16 := by
  classical
  let A := earlyDates k
  have hClean : cleanEarlyDates W = A.filter (fun i => W 0 i ≠ W 1 i) := by
    ext i
    simp [A,earlyDates,mem_cleanEarlyDates]
  have hShared : earlySharedDates W = A.filter (fun i => W 0 i = W 1 i) := by
    ext i
    simp [A,earlyDates,earlySharedDates,synchronousDates,and_comm]
  rw [hClean,hShared,add_comm]
  exact (card_filter_add_card_filter_not (s := A) (fun i => W 0 i = W 1 i)).trans (earlyDates_card k)

theorem cleanEarly_budget_exact {k q : ℕ} (hk : 0 < k) (hK : 16 ∣ k) (W : Fin 2 → Construction.Path k q) :
    ((cleanEarlyDates W).card:ℚ)/k + ((earlySharedDates W).card:ℚ)/k = 5/16 := by
  rw [← add_div, ← Nat.cast_add, cleanEarly_add_shared_card]
  rcases hK with ⟨m,hm⟩
  subst k
  have hm : m ≠ 0 := by rintro rfl; simp at hk
  have h : 5*(16*m)/16 = 5*m := by omega
  rw [h]
  push_cast
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  field_simp

end SubadditiveProphet.Refined.TwoBaseline
