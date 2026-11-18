import SubadditiveProphet.Budgets.BoxTree
import Mathlib.Data.Vector.Basic

namespace SubadditiveProphet.Budgets.Interval.BoxTree

variable {d : ℕ} {α : Type}

/-- The same leaf order as `leaves`, with each midpoint update stored
in a vector. Looking up a coordinate does not revisit earlier updates. -/
def vectorLeaves : BoxTree d α → Vector Box d → List (Vector Box d × α)
  | .leaf c, R => [(R,c)]
  | .split j L U, R =>
      let b := R.get j
      let t := midpoint b
      L.vectorLeaves (R.set j ⟨b.lo,t⟩) ++ U.vectorLeaves (R.set j ⟨t,b.hi⟩)

private theorem get_update (R : Vector Box d) (j : Fin d) (b : Box) :
    (R.set j b).get = Function.update R.get j b := by
  funext i
  by_cases h : i=j
  · subst i
    rw [Function.update_self]
    exact Vector.getElem_set_self j.isLt
  · rw [Function.update_of_ne h]
    exact Vector.getElem_set_ne j.isLt i.isLt (fun he => h (Fin.ext he.symm))

theorem vectorLeaves_map (T : BoxTree d α) (R : Vector Box d) :
    (T.vectorLeaves R).map (fun item => (item.1.get,item.2)) = T.leaves R.get := by
  induction T generalizing R with
  | leaf c => rfl
  | split j L U hL hU =>
    simp only [vectorLeaves,leaves,List.map_append,hL,hU,get_update,lowerHalf,upperHalf]

end SubadditiveProphet.Budgets.Interval.BoxTree
