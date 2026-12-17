import SubadditiveProphet.Refined.TwoVerifiedSubdivision
import SubadditiveProphet.Refined.TwoGridProof

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval

private def Inside (R : Rectangle) : Prop :=
  0 ≤ R.x.lo ∧ R.x.lo ≤ R.x.hi ∧ R.x.hi ≤ 5/16 ∧
  0 ≤ R.y.lo ∧ R.y.lo ≤ R.y.hi ∧ R.y.hi ≤ 11/16

private theorem midpoint_between {B : Box} (h : B.lo ≤ B.hi) :
    B.lo ≤ Rectangle.midpoint B ∧ Rectangle.midpoint B ≤ B.hi := by
  unfold Rectangle.midpoint
  constructor <;> linarith only [h]

private theorem Inside.first {R : Rectangle} (h : Inside R) : Inside R.firstHalf := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨hxl,hxh⟩ := midpoint_between h₂
  obtain ⟨hyl,hyh⟩ := midpoint_between h₅
  unfold Rectangle.firstHalf
  split_ifs
  · exact ⟨h₁,hxl,hxh.trans h₃,h₄,h₅,h₆⟩
  · exact ⟨h₁,h₂,h₃,h₄,hyl,hyh.trans h₆⟩

private theorem Inside.second {R : Rectangle} (h : Inside R) : Inside R.secondHalf := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨hxl,hxh⟩ := midpoint_between h₂
  obtain ⟨hyl,hyh⟩ := midpoint_between h₅
  unfold Rectangle.secondHalf
  split_ifs
  · exact ⟨h₁.trans hxl,hxh,h₃,h₄,h₅,h₆⟩
  · exact ⟨h₁,h₂,h₃,h₄.trans hyl,hyh,h₆⟩

private theorem Subdivision.cover_inside {R : Rectangle} {u v : ℝ} {S : Subdivision}
    (hInside : Inside R) (h : S.Valid R) (hu : R.x.Contains u) (hv : R.y.Contains v) :
    ∃ B : Rectangle, B.x.Contains u ∧ B.y.Contains v ∧ Inside B ∧
      ∃ fine te tz, leafPasses fine B te tz = true := by
  induction S generalizing R with
  | leaf fine te tz => exact ⟨R, hu, hv, hInside, fine, te, tz, h⟩
  | split l r il ir =>
    change l.Valid R.firstHalf ∧ r.Valid R.secondHalf at h
    rcases Rectangle.half_cover hu hv with h' | h'
    · exact il hInside.first h.1 h'.1 h'.2
    · exact ir hInside.second h.2 h'.1 h'.2

/-- For every overlap profile choose a checked box and its compatible grid.
The tests certify the arithmetic margin once the physical losses are
majorized by the corresponding two lists of per-bin bounds. -/
theorem certified_box {e z : ℝ} (he : 0 ≤ e ∧ e ≤ 5/16) (hz : 0 ≤ z ∧ z ≤ 11/16) :
    ∃ n : ℕ, ∃ bins : List Bin, ∃ R : Rectangle, ∃ te tz : ℚ,
      (n = 128 ∨ n = 512) ∧ bins = (List.range n).map (makeBin n) ∧
      (∀ i < n, binGeometryValid n i = true) ∧
      R.x.Contains e ∧ R.y.Contains z ∧ 0 ≤ R.x.lo ∧ 0 ≤ R.y.lo ∧ R.x.hi ≤ 5/16 ∧
      passesWith n bins R te tz = true := by
  have hE : domain.x.Contains e := by simpa [domain,Box.Contains] using he
  have hZ : domain.y.Contains z := by simpa [domain,Box.Contains] using hz
  obtain ⟨R,hER,hZR,hR,fine,te,tz,h⟩ :=
    Subdivision.cover_inside (by norm_num [Inside,domain]) verifiedSubdivision_valid hE hZ
  by_cases hf : fine
  · refine ⟨512,bins512,R,te,tz,Or.inr rfl,bins512_correct,fun _ hi => binGeometryValid_512 hi,
      hER,hZR,hR.1,hR.2.2.2.1,hR.2.2.1,?_⟩
    simpa only [leafPasses,hf,if_true] using h
  · refine ⟨128,bins128,R,te,tz,Or.inl rfl,bins128_correct,fun _ hi => binGeometryValid_128 hi,
      hER,hZR,hR.1,hR.2.2.2.1,hR.2.2.1,?_⟩
    simpa [leafPasses,hf] using h

end SubadditiveProphet.Refined.TwoBaseline
