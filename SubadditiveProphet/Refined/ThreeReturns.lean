import SubadditiveProphet.Construction.HitEvents

namespace SubadditiveProphet.Refined.ThreeRecords
open CommonPartition Construction

variable {k q : ℕ}

private theorem pair_intersection :
    ∀ a b c d : Fin 3, a ≠ b → c ≠ d → a = c ∨ a = d ∨ b = c ∨ b = d := by decide

theorem sole_date_unique {W : Construction.Path k q} {i j : Fin k} {x : Good k q}
    (hi : sole W i x) (hj : sole W j x) : i = j :=
  (hj i).mp ((hi i).mpr rfl)

/-- Two returned shared hits in a three-record family must use the same date. -/
theorem shared_return_date_unique {W : Fin 3 → Construction.Path k q} {i j : Fin k}
    {a b c d : Fin 3} {x : Good k q} (hab : a ≠ b) (hcd : c ≠ d)
    (h₁ : sole (W a) i x) (h₂ : sole (W b) i x)
    (h₃ : sole (W c) j x) (h₄ : sole (W d) j x) : i = j := by
  rcases pair_intersection a b c d hab hcd with rfl | rfl | rfl | rfl
  · exact sole_date_unique h₁ h₃
  · exact sole_date_unique h₁ h₄
  · exact sole_date_unique h₂ h₃
  · exact sole_date_unique h₂ h₄

/-- The return on a clean triple of dates is disjoint from a shared-date
return, even when the latter allows a singleton hit on another date. -/
theorem clean_triple_disjoint_shared_return {W : Fin 3 → Construction.Path k q}
    {dates : Fin 3 → Fin k} {i : Fin k} {a b : Fin 3} {x : Good k q}
    (hab : a ≠ b) (hs : W a i = W b i)
    (hsole : sole (W a) i x) (htriple : ∀ j, sole (W j) (dates j) x)
    (hclean : ∀ j, Function.Injective (fun l => W l (dates j))) : False := by
  have he := sole_date_unique hsole (htriple a)
  exact hab (hclean a (by rwa [← he]))

end SubadditiveProphet.Refined.ThreeRecords
