import SubadditiveProphet.Refined.ThreeScalarSubdivision

namespace SubadditiveProphet.Refined.ThreeScalarReplay.FusedChecker
open ThreeDyadic

/-- The threshold formulas need only the positive excess and the
pointwise validity flag, not the complete loss column. -/
structure ThresholdLedger where
  excess : ℤ := 0
  valid : Bool := true

def ThresholdLedger.add (ledger : ThresholdLedger) (threshold entry : ℤ) : ThresholdLedger :=
  ⟨max 0 (entry-threshold)+ledger.excess, decide (entry≤threshold) && ledger.valid⟩

def columnLedger (threshold : ℤ) (xs : List ℤ) : ThresholdLedger :=
  ⟨(xs.map fun x => max 0 (x-threshold)).sum,xs.all fun x => decide (x≤threshold)⟩

theorem columnLedger_cons (t x : ℤ) (xs : List ℤ) :
    columnLedger t (x::xs) = (columnLedger t xs).add t x := by
  simp only [columnLedger,ThresholdLedger.add,List.map_cons,List.sum_cons,List.all_cons]

private def eraseColumns (a : Acc) : Acc := {a with pairs := [], common := [], diff := []}

private def firstColumn (T : Thresholds) (a : Acc) : List ℤ :=
  match T with
  | .separate _ _ => a.common
  | .coupled _ _ => a.diff

private def firstThreshold : Thresholds → ℤ
  | .separate e _ => e
  | .coupled e _ => e

private def secondThreshold : Thresholds → ℤ
  | .separate _ p => p
  | .coupled _ p => p

/-- Retain the original scalar stage accumulator without its columns.
The two threshold ledgers are updated once per stage. -/
structure Accumulator where
  scalar : Acc
  first : ThresholdLedger
  second : ThresholdLedger

private def summarize (T : Thresholds) (a : Acc) : Accumulator :=
  ⟨eraseColumns a,columnLedger (firstThreshold T) (firstColumn T a),
    columnLedger (secondThreshold T) a.pairs⟩

def step (B : Bounds) (g : Grid) (c : Conditions) (p : Policy) (T : Thresholds)
    (a : Accumulator) (b : Bin × ℕ) : Accumulator :=
  let next := stage B g c p a.scalar b
  ⟨eraseColumns next,
    a.first.add (firstThreshold T) ((firstColumn T next).headD 0),
    a.second.add (secondThreshold T) (next.pairs.headD 0)⟩

private theorem summarize_stage (B : Bounds) (g : Grid) (c : Conditions) (p : Policy)
    (T : Thresholds) (a : Acc) (b : Bin × ℕ) :
    summarize T (stage B g c p a b) = step B g c p T (summarize T a) b := by
  cases T <;> simp only [summarize,step,firstColumn,firstThreshold,secondThreshold,stage,
    eraseColumns,columnLedger_cons,List.headD_cons]

private theorem summarize_fold (B : Bounds) (g : Grid) (c : Conditions) (p : Policy)
    (T : Thresholds) (xs : List (Bin × ℕ)) (a : Acc) :
    summarize T (xs.foldl (stage B g c p) a) =
      xs.foldl (step B g c p T) (summarize T a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih,summarize_stage]

def compute (B : Bounds) (g : Grid) (c : Conditions) (p : Policy) (T : Thresholds) : Accumulator :=
  g.bins.zipIdx.reverse.foldl (step B g c p T) (summarize T {})

private theorem compute_eq (B : Bounds) (g : Grid) (c : Conditions) (p : Policy) (T : Thresholds) :
    compute B g c p T = summarize T (computeAcc B g c p) :=
  (summarize_fold B g c p T g.bins.zipIdx.reverse {}).symm

private def ThresholdLedger.average (a : ThresholdLedger) (n : ℕ) (mass threshold : ℤ) : ℤ :=
  if mass*n≤unit then threshold else threshold+divHi a.excess (mass*n)

private def ThresholdLedger.acceptable (a : ThresholdLedger) (n : ℕ) (mass : ℤ) : Bool :=
  if mass*n≤unit then a.valid else true

/-- Exact scalar replay using threshold summaries instead of constructing
and scanning the accumulator's three loss lists. -/
def passes (B : Bounds) (g : Grid) (policy : Policy) (T : Thresholds) : Bool :=
  if unit < B.x0+B.y0 then true else
    let c := conditions B g
    let a := compute B g c policy T
    let target := if c.near then 0 else -(725*unit/1000000+1)
    let py := c.K-c.M+up a.scalar.pmax B.y1/6+1+(if c.near then 182*unit/10000+1 else 0)
    let common := 2*c.K-3*c.M+(cost a.scalar.wmax B.x0 B.x1).tdiv 2+1+up a.scalar.pmax B.y1
      +(if c.near then 266*unit/10000+1 else 0)
    g.valid && a.scalar.valid && decide (0 < c.Rvar) &&
    match T with
    | .separate e p =>
      a.first.acceptable g.n B.x0 && a.second.acceptable g.n B.y0 &&
        decide (cost (common+a.first.average g.n B.x0 e) B.x0 B.x1+
          cost (py+a.second.average g.n B.y0 p) B.y0 B.y1≤target)
    | .coupled e p =>
      let joint := a.second.average g.n (B.x0+B.y0) p
      a.first.acceptable g.n B.x0 && a.second.acceptable g.n (B.x0+B.y0) &&
        decide (cost (common+a.first.average g.n B.x0 e+joint) B.x0 B.x1+
          cost (py+joint) B.y0 B.y1≤target)

set_option maxRecDepth 6000 in
theorem passes_eq (B : Bounds) (g : Grid) (policy : Policy) (T : Thresholds) :
    passes B g policy T = ThreeScalarReplay.passes B g policy T := by
  cases T <;> simp only [passes,ThreeScalarReplay.passes,compute_eq,summarize,
    eraseColumns,firstColumn,firstThreshold,secondThreshold,ThresholdLedger.average,
    ThresholdLedger.acceptable,columnLedger,thresholdAverage,thresholdValid,Bool.and_assoc]
  all_goals rfl

/-- The exact same subdivision checked using fused threshold summaries. -/
def checks (grid : ℕ → Grid) : ProposedSubdivision → Bounds → Bool
  | .leaf n policy T, B => passes B (grid n) policy T
  | .split l r, B => checks grid l B.left && checks grid r B.right

theorem checks_eq (grid : ℕ → Grid) (tree : ProposedSubdivision) (B : Bounds) :
    checks grid tree B = tree.checks grid B := by
  induction tree generalizing B with
  | leaf n p T => exact passes_eq B (grid n) p T
  | split l r hl hr => simp only [checks,ProposedSubdivision.checks,hl,hr]

end SubadditiveProphet.Refined.ThreeScalarReplay.FusedChecker
