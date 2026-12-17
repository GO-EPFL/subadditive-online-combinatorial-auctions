import SubadditiveProphet.Budgets.FineExponential
import SubadditiveProphet.Refined.FiveExpData

namespace SubadditiveProphet.Budgets.Interval.Box

/-- Use fixed-denominator interval arithmetic on the unit interval.
The fallback handles the few boxes reaching outside that interval. -/
def fiveExp (I : Box) : Box :=
  let G := Grid.fromBox I
  if |G.lo| ≤ Grid.unit ∧ |G.hi| ≤ Grid.unit then G.expTight.toBox else I.fineExp

theorem Contains.fiveExp {I : Box} {x : ℝ} (h : I.Contains x) : I.fiveExp.Contains (Real.exp x) := by
  dsimp only [Box.fiveExp]
  split_ifs with hG
  · exact (Grid.Contains.fromBox h).expTight hG.1 hG.2
  · exact h.fineExp

end SubadditiveProphet.Budgets.Interval.Box

namespace SubadditiveProphet.Budgets.Interval.Grid

private def fiveTight (I : Grid) : Grid :=
  ⟨(checkedFiveExps.lookup I.lo).lo,(checkedFiveExps.lookup I.hi).hi⟩

private theorem fiveTight_eq (I : Grid) : fiveTight I = I.expTight := by
  unfold fiveTight expTight
  rw [checkedFiveExps.lookup_eq,checkedFiveExps.lookup_eq]

/-- Keep exponential evaluation on the integer lattice. Halving extends
its fast range without invoking rational Taylor arithmetic. -/
def fiveExp (I : Grid) : Grid :=
  if |I.lo| ≤ unit ∧ |I.hi| ≤ unit then fiveTight I
  else
    let H := I.divInt 2
    if |H.lo| ≤ unit ∧ |H.hi| ≤ unit then (fiveTight H).pow 2
    else fromBox I.toBox.fineExp

theorem Contains.fiveExp {I : Grid} {x : ℝ} (h : I.Contains x) : I.fiveExp.Contains (Real.exp x) := by
  unfold Grid.fiveExp
  split_ifs with hI
  · rw [fiveTight_eq]
    exact h.expTight hI.1 hI.2
  · let H := I.divInt 2
    dsimp only
    split_ifs with hH
    · rw [fiveTight_eq]
      have hp : H.Contains (x/2) := by
        simpa [H] using h.divInt 2 (by decide)
      have he := ((hp.expTight hH.1 hH.2).pow 2)
      have he' : (Real.exp (x/2))^2 = Real.exp x := by
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      rwa [he'] at he
    · exact Grid.Contains.fromBox (Box.Contains.fineExp h)

end SubadditiveProphet.Budgets.Interval.Grid
