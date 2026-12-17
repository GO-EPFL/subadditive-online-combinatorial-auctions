import SubadditiveProphet.Refined.FourFast

namespace SubadditiveProphet.Refined
open Finset Budgets.FourRecords Budgets.Interval Separation

def rateCheck (R : Fin 11 → Box) (rates : Fin 16 → ℚ) : Bool :=
  (List.finRange 16).all fun i =>
    decide (rates i ≤ 0) || decide (rates i ≤ (thirdRateInterval (pairCap R 0) i).lo)

theorem rateCheck_sound {R : Fin 11 → Box} {rates : Fin 16 → ℚ} (h : rateCheck R rates = true) :
    ∀ i, (rates i:ℝ) ≤ thirdRate (pairCap R 0:ℝ) i := by
  intro i
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_finRange i)) with h₀ | h₁
  · have hq : rates i ≤ 0 := of_decide_eq_true h₀
    exact (by exact_mod_cast hq : (rates i:ℝ) ≤ 0).trans (thirdRate_nonneg _ _)
  · have hq : rates i ≤ (thirdRateInterval (pairCap R 0) i).lo := of_decide_eq_true h₁
    exact ((Rat.cast_le (K := ℝ)).mpr hq).trans (thirdRateInterval_contains (pairCap R 0) i).1

def refinedSourcePass (R : Fin 11 → Box) : RefinedRowSource → Bool
  | .pairOrder j k => decide (SourceCheck R (RowSource.pairOrder j k))
  | .boxLower _ | .boxUpper _ => true
  | .budgetLayer p w ls rates _ => decide (SourceCheck R (RowSource.budgetLayer p w ls)) && rateCheck R rates
  | .budgetFixed p ch rates _ => decide (SourceCheck R (RowSource.budgetFixed p ch)) && rateCheck R rates

theorem refinedSourcePass_sound {R : Fin 11 → Box} {s : RefinedRowSource}
    (h : refinedSourcePass R s = true) : s.Valid R := by
  cases s with
  | pairOrder j k =>
    exact (show SourceCheck R (RowSource.pairOrder j k) from of_decide_eq_true h)
  | boxLower j => trivial
  | boxUpper j => trivial
  | budgetLayer p w ls rates trials =>
    have h' := Bool.and_eq_true_iff.mp h
    have hS : SourceCheck R (RowSource.budgetLayer p w ls) := of_decide_eq_true h'.1
    exact ⟨hS.1,hS.2,rateCheck_sound h'.2⟩
  | budgetFixed p ch rates trials =>
    have h' := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true h'.1,rateCheck_sound h'.2⟩

private def needsGrid : RefinedRowSource → Bool
  | .budgetLayer .. | .budgetFixed .. => true
  | _ => false

def refinedRowPass (R : Fin 11 → Box) (row : RefinedRow) : Bool :=
  let bounds := refinedVertexBoxes R row.source
  let coeff (j : Fin 15) := row.coefficients[j.val]?.getD 0
  refinedSourcePass R row.source &&
    ((needsGrid row.source && refinedGridRowPass R row.source coeff) ||
      (List.finRange 15).all fun j => decide ((coeff j:ℚ) ≤ 10^12 * (bounds j).lo))

def refinedCertificatePass (R : Fin 11 → Box) (C : RefinedCertificate) : Bool :=
  ((List.finRange 11).all fun j => decide ((R j).lo ≤ (R j).hi)) &&
    (passes C.project && C.all (refinedRowPass R))

theorem refinedCertificatePass_sound {R : Fin 11 → Box} {C : RefinedCertificate}
    (h : refinedCertificatePass R C = true) : C.Valid R := by
  have hl := (Bool.and_eq_true_iff.mp h)
  have hC := Bool.and_eq_true_iff.mp hl.2
  refine ⟨hC.1,?_⟩
  intro row hRow
  have hr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hC.2 row hRow)
  refine ⟨refinedSourcePass_sound hr.1,?_⟩
  intro j
  have hpass := Bool.or_eq_true_iff.mp hr.2
  have hj : ((row.coefficients[j.val]?.getD 0 : ℤ):ℚ) ≤ 10^12*(refinedVertexBoxes R row.source j).lo :=
    hpass.elim (fun h => refinedGridRowPass_sound (Bool.and_eq_true_iff.mp h).2 j)
      (fun h => of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j)))
  rw [refinedVertexBoxes_eq] at hj
  have hR (j : Fin 11) := of_decide_eq_true (List.all_eq_true.mp hl.1 j (List.mem_finRange j))
  have h' := (Rat.cast_le (K := ℝ)).mpr hj
  push_cast at h'
  exact h'.trans (mul_le_mul_of_nonneg_left ((refinedVertexBox_contains R j row.source hR).1) (by norm_num))

def refinedTreePass : BoxTree 11 RefinedCertificate → (Fin 11 → Box) → Bool
  | .leaf C, R => refinedCertificatePass R C
  | .split j l r, R => refinedTreePass l (BoxTree.lowerHalf R j) && refinedTreePass r (BoxTree.upperHalf R j)

theorem refinedTreePass_sound {T : BoxTree 11 RefinedCertificate} {R : Fin 11 → Box}
    (h : refinedTreePass T R = true) :
    ∀ B C, (B,C) ∈ T.leaves R → C.Valid B := by
  induction T generalizing R with
  | leaf C =>
    intro B C' hmem
    change (B,C') ∈ [(R,C)] at hmem
    have hEq := List.mem_singleton.mp hmem
    cases hEq
    exact refinedCertificatePass_sound h
  | split j l r hl hr =>
    intro B C hmem
    have hp := Bool.and_eq_true_iff.mp h
    rcases List.mem_append.mp hmem with hm | hm
    · exact hl hp.1 B C hm
    · exact hr hp.2 B C hm

structure VerifiedSubtree (root : Fin 11 → Box) where
  tree : BoxTree 11 RefinedCertificate
  pass : refinedTreePass tree root = true

def boxAlong (root : Fin 11 → Box) (path : List (Fin 11 × Bool)) : Fin 11 → Box :=
  path.foldl (fun b (j,right) => if right then BoxTree.upperHalf b j else BoxTree.lowerHalf b j) root

def VerifiedSubtree.joinAt (root : Fin 11 → Box) (path : List (Fin 11 × Bool)) (j : Fin 11)
    (l : VerifiedSubtree (boxAlong root (path ++ [(j,false)])))
    (r : VerifiedSubtree (boxAlong root (path ++ [(j,true)]))) :
    VerifiedSubtree (boxAlong root path) where
  tree := .split j l.tree r.tree
  pass := by
    have hl := l.pass
    have hr := r.pass
    simp only [boxAlong,List.foldl_append,List.foldl_cons,List.foldl_nil,if_true,if_false, Bool.false_eq_true] at hl hr
    change (refinedTreePass l.tree (BoxTree.lowerHalf (boxAlong root path) j) &&
      refinedTreePass r.tree (BoxTree.upperHalf (boxAlong root path) j)) = true
    exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

end SubadditiveProphet.Refined
