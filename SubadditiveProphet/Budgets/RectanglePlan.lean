import SubadditiveProphet.Budgets.Rectangles

namespace SubadditiveProphet.Budgets.Interval.Rectangle

/-- A suggested subdivision. Only its leaves require numerical evaluation. -/
inductive Plan where
  | leaf
  | split (left right : Plan)

def Plan.passes (accept : Rectangle → Bool) : Plan → ℕ → Rectangle → Bool
  | .leaf, _, R => accept R
  | .split _ _, 0, _ => false
  | .split l r, n+1, R => l.passes accept n R.firstHalf && r.passes accept n R.secondHalf

theorem Plan.check_of_passes (T : Plan) (accept : Rectangle → Bool) (n : ℕ) (R : Rectangle)
    (h : T.passes accept n R = true) : Rectangle.check accept n R = true := by
  induction n generalizing T R with
  | zero =>
    cases T with
    | leaf => exact h
    | split l r => simp [Plan.passes] at h
  | succ n ih =>
    cases T with
    | leaf => exact Bool.or_eq_true_iff.mpr (Or.inl h)
    | split l r =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
        ⟨ih l R.firstHalf hl,ih r R.secondHalf hr⟩))

end SubadditiveProphet.Budgets.Interval.Rectangle
