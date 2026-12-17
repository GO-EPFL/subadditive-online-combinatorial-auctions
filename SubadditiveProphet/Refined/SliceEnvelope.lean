import SubadditiveProphet.Interpolation
import SubadditiveProphet.Refined.ComplementaryRebate

namespace SubadditiveProphet.Refined
open SliceProduct

noncomputable section

private theorem cappedRebate_eq_tangent {b m : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : m ≤ b) :
    cappedRebate b m = b*(2-b)*m := by
  have h₁ := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sub_nonneg.mpr hm)
  have h₂ := mul_nonneg (mul_nonneg hb (show 0 ≤ 2-b by linarith)) (sub_nonneg.mpr hm)
  have h₃ := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb')
  unfold cappedRebate
  exact min_eq_left (le_min (by nlinarith only [h₁]) (by nlinarith only [h₂,h₃]))

private theorem cappedSaving_aux {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (xs : List Piece)
    (h : ∀ x ∈ xs, 0 ≤ x.mass ∧ x.mass ≤ 1 ∧ x.rebate = cappedRebate b x.mass) :
    saving xs ≤ b^2*(3-2*b) := by
  let P (x : Piece) := b ≤ x.mass ∧ x.mass ≤ 1 ∧ x.rebate = cappedRebate b x.mass
  let base := b^2*(2-b)
  apply interpolation_preserves_cap (P := P)
  · apply saving_le_of_vertex_bounds P b b base (b^2*(3-2*b)) hb hb'
    · have h := mul_nonneg hb (sub_nonneg.mpr hb')
      nlinarith only [h]
    · dsimp [base]
      have h := mul_nonneg (sq_nonneg b) (sq_nonneg (1-b))
      nlinarith only [h]
    · exact mul_nonneg (sq_nonneg b) (by linarith)
    · dsimp [base]
      ring_nf
      exact le_rfl
    · intro x hx
      refine ⟨hx.1, hx.2.1, ?_⟩
      rw [hx.2.2]
      dsimp [base]
      linarith only [cappedRebate_le_middle b x.mass]
    · intro x hx
      rw [hx.2.2]
      exact cappedRebate_le_plateau b x.mass
    · intro x y hx hy
      rw [hx.2.2,hy.2.2]
      have hm := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)
      nlinarith only [hm, cappedRebate_le_middle b x.mass, cappedRebate_le_middle b y.mass]
  · intro x hx
    obtain ⟨hm,hm',hr⟩ := h x hx
    by_cases hxb : b ≤ x.mass
    · exact Interpolated.point ⟨hxb,hm',hr⟩
    have hbpos : 0 < b := lt_of_le_of_lt hm (lt_of_not_ge hxb)
    have hbb : cappedRebate b b = base := by
      rw [cappedRebate_eq_tangent hb hb' le_rfl]
      dsimp [base]
      ring
    have hv : Interpolated P ⟨b,base⟩ := Interpolated.point ⟨le_rfl,hb',hbb.symm⟩
    have hi := interpolated_segment_at (x := ⟨0,0⟩) Interpolated.zero hv hm (lt_of_not_ge hxb).le hbpos
    have he : x.rebate = base*x.mass/b := by
      rw [hr, cappedRebate_eq_tangent hb hb' (lt_of_not_ge hxb).le]
      dsimp [base]
      field_simp
    have het : Piece.mk x.mass x.rebate = x := by cases x; rfl
    simpa only [zero_add, sub_zero, ← he, het] using hi

/-- Bound the normalized saving on a full part by the plateau rebate,
given the product lower bound on uncovered mass. -/
theorem cappedSaving_le {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (xs : List Piece)
    (h : ∀ x ∈ xs, 0 ≤ x.mass ∧ x.mass ≤ 1 ∧ x.rebate ≤ cappedRebate b x.mass) :
    saving xs ≤ b^2*(3-2*b) := by
  let replace (x : Piece) : Piece := ⟨x.mass, cappedRebate b x.mass⟩
  let ys := xs.map replace
  have hs := cappedSaving_aux hb hb' ys (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨(h x hx).1,(h x hx).2.1,rfl⟩)
  apply le_trans _ hs
  unfold saving
  have hm : ys.map Piece.mass = xs.map Piece.mass := by simp [ys, replace, Function.comp_def]
  have hu : miss ys = miss xs := by simp [ys, miss, replace, Function.comp_def]
  rw [hm,hu]
  apply sub_le_sub_right
  simp only [ys,List.map_map]
  apply List.sum_le_sum
  intro i hi
  exact (h i hi).2.2

end

end SubadditiveProphet.Refined
