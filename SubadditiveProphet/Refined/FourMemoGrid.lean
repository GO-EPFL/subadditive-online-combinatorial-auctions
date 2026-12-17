import SubadditiveProphet.Budgets.Interval

namespace SubadditiveProphet.Refined
open Budgets.Interval

/-! On one affine row, many vertices use the same component interval.
The memo only stores integers already obtained from the corresponding
interval endpoints. -/

abbrev GridKey := ℕ × ℕ

structure GridPart where
  key : Fin 15 → GridKey
  bounds : GridKey → Box

def GridPart.eval (part : GridPart) (z : Fin 15) : Box := part.bounds (part.key z)

def floorLowerEndpoint (x : Box) : ℤ := ⌊(10^18:ℚ)*x.lo⌋

private def readMemo (k : GridKey) : List (GridKey × ℤ) → Option ℤ
  | [] => none
  | (j,n)::xs => if k=j then some n else readMemo k xs

private theorem readMemo_valid {k : GridKey} {n : ℤ} {xs : List (GridKey × ℤ)}
    (h : readMemo k xs = some n) : (k,n) ∈ xs := by
  induction xs with
  | nil => simp [readMemo] at h
  | cons x xs ih =>
    obtain ⟨j,m⟩ := x
    simp only [readMemo] at h
    split_ifs at h with hk
    · cases hk
      cases Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private def withInt {α : Type} (n : ℤ) (f : ℤ → α) : α :=
  match n with
  | .ofNat m => f (.ofNat m)
  | .negSucc m => f (.negSucc m)

private theorem withInt_eq {α : Type} (n : ℤ) (f : ℤ → α) : withInt n f = f n := by cases n <;> rfl

private def addGridPart (part : GridPart) :
    List (Fin 15 × ℤ) → List (GridKey × ℤ) → List (Fin 15 × ℤ)
  | [], _ => []
  | (z,n)::xs, memo =>
    let k := part.key z
    match readMemo k memo with
    | some s => (z,n+s)::addGridPart part xs memo
    | none =>
      withInt (floorLowerEndpoint (part.bounds k)) fun s =>
        (z,n+s)::addGridPart part xs ((k,s)::memo)

private theorem addGridPart_eq (part : GridPart) (xs : List (Fin 15 × ℤ)) (memo : List (GridKey × ℤ))
    (h : ∀ p ∈ memo, p.2 = floorLowerEndpoint (part.bounds p.1)) :
    addGridPart part xs memo =
      xs.map (fun (z,n) => (z,n+floorLowerEndpoint (part.eval z))) := by
  induction xs generalizing memo with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨z,n⟩ := x
    unfold addGridPart
    dsimp only
    cases hm : readMemo (part.key z) memo with
    | none =>
      dsimp only
      rw [withInt_eq, ih]
      · rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact h p hp
    | some s =>
      dsimp only
      have hs : s = floorLowerEndpoint (part.bounds (part.key z)) := h (part.key z,s) (readMemo_valid hm)
      rw [ih memo h,hs]
      rfl

private def accumulateGrid (parts : List GridPart) (xs : List (Fin 15 × ℤ)) : List (Fin 15 × ℤ) :=
  parts.foldl (fun rows part => addGridPart part rows []) xs

private theorem accumulateGrid_eq (parts : List GridPart) (xs : List (Fin 15 × ℤ)) :
    accumulateGrid parts xs =
      xs.map (fun (z,n) => (z,n+(parts.map (fun part => floorLowerEndpoint (part.eval z))).sum)) := by
  induction parts generalizing xs with
  | nil => simp [accumulateGrid]
  | cons p parts ih =>
    change accumulateGrid parts (addGridPart p xs []) = _
    rw [ih,addGridPart_eq p xs [] (by simp),List.map_map]
    apply congrArg (fun f : Fin 15 × ℤ → Fin 15 × ℤ => xs.map f)
    funext x
    obtain ⟨z,n⟩ := x
    simp [add_assoc]

def gridRowPass (parts : List GridPart) (coeff : Fin 15 → ℤ) : Bool :=
  (accumulateGrid parts (List.ofFn fun z => (z,0))).all fun (z,n) => decide (10^6*coeff z ≤ n)

theorem gridRowPass_sound {parts : List GridPart} {coeff : Fin 15 → ℤ}
    (h : gridRowPass parts coeff = true) (z : Fin 15) :
    10^6*coeff z ≤ (parts.map (fun p => floorLowerEndpoint (p.eval z))).sum := by
  unfold gridRowPass at h
  rw [accumulateGrid_eq,List.map_ofFn] at h
  let sumAt (z : Fin 15) := (parts.map (fun p => floorLowerEndpoint (p.eval z))).sum
  have hm : (z,0+sumAt z) ∈ List.ofFn (fun z => (z,0+sumAt z)) :=
    List.mem_ofFn.mpr ⟨z,rfl⟩
  have hz : 10^6*coeff z ≤ 0+sumAt z :=
    of_decide_eq_true (List.all_eq_true.mp h (z,0+sumAt z) hm)
  simpa only [zero_add,sumAt] using hz

end SubadditiveProphet.Refined
