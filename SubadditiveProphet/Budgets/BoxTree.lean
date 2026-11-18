import SubadditiveProphet.Budgets.Interval

namespace SubadditiveProphet.Budgets.Interval

/-- A finite subdivision along coordinate midpoints. Its leaves carry the
independently checked certificates for the resulting boxes. -/
inductive BoxTree (d : ℕ) (α : Type) where
  | leaf (certificate : α)
  | split (axis : Fin d) (left right : BoxTree d α)

namespace BoxTree
variable {d : ℕ} {α : Type}

def midpoint (b : Box) : ℚ := (b.lo+b.hi)/2

def lowerHalf (R : Fin d → Box) (j : Fin d) : Fin d → Box :=
  Function.update R j ⟨(R j).lo,midpoint (R j)⟩

def upperHalf (R : Fin d → Box) (j : Fin d) : Fin d → Box :=
  Function.update R j ⟨midpoint (R j),(R j).hi⟩

def leaves : BoxTree d α → (Fin d → Box) → List ((Fin d → Box) × α)
  | .leaf a, R => [(R,a)]
  | .split j l r, R => leaves l (lowerHalf R j) ++ leaves r (upperHalf R j)

theorem exists_covering_leaf (T : BoxTree d α) (R : Fin d → Box) (v : Fin d → ℝ)
    (hv : ∀ j, (R j).Contains (v j)) :
    ∃ R' a, (R',a) ∈ T.leaves R ∧ ∀ j, (R' j).Contains (v j) := by
  induction T generalizing R with
  | leaf a => exact ⟨R,a,by simp [leaves],hv⟩
  | split j l r hl hr =>
    rcases le_total (v j) (midpoint (R j):ℝ) with h | h
    · have hL (i) : (lowerHalf R j i).Contains (v i) := by
        by_cases hi : i=j
        · subst i
          simpa only [lowerHalf,Function.update_self] using
            (show (Box.mk (R j).lo (midpoint (R j))).Contains (v j) from ⟨(hv j).1,h⟩)
        · rw [lowerHalf,Function.update_of_ne hi]
          exact hv i
      obtain ⟨W,a,hw,hv⟩ := hl _ hL
      exact ⟨W,a,List.mem_append_left _ hw,hv⟩
    · have hR (i) : (upperHalf R j i).Contains (v i) := by
        by_cases hi : i=j
        · subst i
          simpa only [upperHalf,Function.update_self] using
            (show (Box.mk (midpoint (R j)) (R j).hi).Contains (v j) from ⟨h,(hv j).2⟩)
        · rw [upperHalf,Function.update_of_ne hi]
          exact hv i
      obtain ⟨W,a,hw,hv⟩ := hr _ hR
      exact ⟨W,a,List.mem_append_right _ hw,hv⟩

end BoxTree
end SubadditiveProphet.Budgets.Interval
