import SubadditiveProphet.Refined.ThreeScalarReplay

namespace SubadditiveProphet.Refined.ThreeScalarReplay.GridCache
open ThreeDyadic

/-- A literal segment of the checker grid with its exact index range. -/
structure Chunk (n start count : ℕ) where
  bins : List Bin
  correct : bins = (List.range' start count).map (makeBin n)

def Chunk.append {n start left right : ℕ} (a : Chunk n start left)
    (b : Chunk n (start+left) right) : Chunk n start (left+right) where
  bins := a.bins ++ b.bins
  correct := by rw [a.correct,b.correct,← List.map_append,List.range'_append_1]

/-- Calculate the aggregate fields from literal bins, using the same
integer rounding as the original checker. -/
def materialize (n : ℕ) (bins : List Bin) : Grid :=
  let ml := ((bins.map Bin.loss).sum+n-1)/n
  let ms := ((bins.map Bin.sharp).sum+n-1)/n
  let first := makeBin n 0
  ⟨n,bins,ml,ms,first.loss,first.slope,bins.all (fun b => decide (0≤b.room)) &&
    decide (ml < r2 ∧ ms < r2)⟩

theorem Chunk.materialize_eq {n : ℕ} (C : Chunk n 0 n) : materialize n C.bins = makeGrid n := by
  change materialize n C.bins = materialize n ((List.range n).map (makeBin n))
  rw [C.correct,List.range_eq_range']

end SubadditiveProphet.Refined.ThreeScalarReplay.GridCache
