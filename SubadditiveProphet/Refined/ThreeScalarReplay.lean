import SubadditiveProphet.Refined.ThreeDyadic

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

structure Bin where
  X0lo : ℤ
  Y : ℤ
  delta : ℤ
  loss : ℤ
  sharp : ℤ
  slope : ℤ
  room : ℤ
  h : ℤ
  Rb : ℤ
deriving DecidableEq

def makeBin (n i : ℕ) : Bin :=
  let v := if 16*i < 5*n then unit+window else unit
  let a := mul r (exponential (-((i+1:ℕ):ℤ)*(unit/n)) false)
  let ah := up rhi (exponential (-(i:ℤ)*(unit/n)) true)
  let b := mul a v
  let bh := up ah v
  let Rb := mul r2 v
  let Rbh := up r2hi v
  let h := mul b (2*unit-b)
  let X0lo := mul r2 h
  let Y := up Rbh (up bh (unit-bh)+up ah (2*unit-r))
  let delta := up Rbh (up ah (unit-r+up (v-unit) (unit-b)))
  let loss := divHi (up delta rhi) (unit-rhi)
  let sharp := up rhi (up Rbh ah)
  let slope := mul Rb a
  let room := mul Rb (mul a (2*v-up v bh-(2*unit-r)))
  ⟨X0lo,Y,delta,loss,sharp,slope,room,h,Rb⟩

structure Grid where
  n : ℕ
  bins : List Bin
  meanLoss : ℤ
  meanSharp : ℤ
  maxLoss : ℤ
  firstSlope : ℤ
  valid : Bool
deriving DecidableEq

def makeGrid (n : ℕ) : Grid :=
  let bins := (List.range n).map (makeBin n)
  let ml := ((bins.map Bin.loss).sum+n-1)/n
  let ms := ((bins.map Bin.sharp).sum+n-1)/n
  let first := makeBin n 0
  ⟨n,bins,ml,ms,first.loss,first.slope,bins.all (fun b => decide (0≤b.room)) &&
    decide (ml < r2 ∧ ms < r2)⟩

structure Bounds where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
deriving DecidableEq

inductive Policy where
  | omit
  | bestConstant
  | earlyPair
deriving DecidableEq

/-- The supplied thresholds select supporting lines for either the
separate average or the coupled average. Their numerical bounds are
computed directly with no assumption on how the thresholds were found. -/
inductive Thresholds where
  | separate (common pair : ℤ)
  | coupled (difference joint : ℤ)
deriving DecidableEq

structure Conditions where
  v : ℤ
  higher : Bool
  roomLength : ℤ
  K : ℤ
  M : ℤ
  S : ℤ
  fHi : ℤ
  first : ℤ
  second : ℤ
  eligible : ℤ
  merit : ℤ
  pUpper : ℤ
  Rvar : ℤ
  varianceCoeff : ℤ
  e0 : ℤ
  thirdFactor : ℤ
  twoFee : ℤ
  near : Bool
deriving DecidableEq

def conditions (B : Bounds) (g : Grid) : Conditions :=
  let v := unit-exponential (min unit (B.x1+B.y1)-unit) true
  let higher := decide (window ≤ v)
  let roomLength := up (unit+v) B.x1+up v B.y1
  let z := min (2*unit) (2*B.x1+B.y1)
  let K := up r3hi (phi z true)
  let M := mul (r2-(if higher then g.meanSharp else g.meanLoss)) (phi (B.x0+B.y0/3) false)
  let S := 3*(exponential (B.x0+B.y0/3) false-unit)
  let fHi := up r3hi (exponential z true)
  let first := exponential (-3*unit+B.x0+B.y0/3) false
  let second := exponential (-B.x1-(2*B.y1+2)/3) false
  let eligible := min (max 0 (unit-B.x1-B.y1))
    (divLo (max 0 (window-B.x1)) (up rhi (exponential B.x1 true)))
  let merit := mul (mul r2 r) (exponential B.x0 false)
  let pUpper := 2*mul v g.firstSlope
  let Rvar := r2-(if higher then g.meanSharp else g.meanLoss)-pUpper
  let varianceCoeff := max 0 ((2*unit-divHi g.maxLoss Rvar)/3)
  let e0 := exponential B.x0 false-unit
  let thirdFactor := exponential (-B.x1) false
  let twoFee := exponential (-2*unit+B.x1+(B.y1+2)/3) true
  let near := decide (2*B.x1+B.y1≤85*unit/1000 ∧ B.x1+B.y1≤50*unit/1000)
  ⟨v,higher,roomLength,K,M,S,fHi,first,second,eligible,merit,pUpper,Rvar,
    varianceCoeff,e0,thirdFactor,twoFee,near⟩

def capped (slope room length : ℤ) : ℤ :=
  if length=0 ∨ up slope length≤room then slope else divLo room length

structure Acc where
  W : ℤ := 0
  P : ℤ := 0
  pmax : ℤ := 0
  wmax : ℤ := -unit
  pairs : List ℤ := []
  common : List ℤ := []
  diff : List ℤ := []
  valid : Bool := true
deriving DecidableEq

inductive CommonDecision where
  | omitAll
  | all
  | pair
deriving DecidableEq

structure UnanimousTerms where
  decision : CommonDecision
  coefficient : ℤ
  fee : ℤ

def unanimousTerms (B : Bounds) (c : Conditions) (policy : Policy)
    (b : Bin) (early : Bool) (q : ℤ) : UnanimousTerms :=
  let sync := 3*mul b.h (min c.first (mul b.Rb c.second))
  let third := mul b.h (min c.first (mul b.Rb c.thirdFactor))
  let choosePair := (policy == .earlyPair && early) ||
    (policy == .bestConstant && decide (sync-c.fHi < 2*b.X0lo+third-c.twoFee))
  let sq := if early then mul b.X0lo (divLo window (max window B.x1)) else q
  if choosePair then ⟨.pair,third+2*sq,c.twoFee-2*b.X0lo+2*sq⟩
  else if policy == .omit then ⟨.omitAll,0,0⟩
  else ⟨.all,sync,c.fHi⟩

def mixedMerit (c : Conditions) (b : Bin) : ℤ := 2*mul b.h c.merit-c.fHi

def stage (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy) (acc : Acc)
    (ib : Bin × ℕ) : Acc :=
  let b := ib.1
  let i := ib.2
  let early := decide (16*i < 5*g.n)
  let q := capped b.slope b.room c.roomLength
  let w := 3*mul (unit+c.v) q
  let p := 2*mul c.v q
  let d := if c.higher then b.sharp else b.loss
  let pairLoss := 2*b.delta-acc.P-2*mul d c.e0-mul (mul d (mul (unit+c.e0) B.y0)) c.varianceCoeff
    -(if early then mul c.eligible (max 0 (mixedMerit c b)) else 0)
  let u := unanimousTerms B c policy b early q
  let loss := 3*b.Y-mul c.S d-acc.W+u.fee-u.coefficient
  ⟨acc.W+w/g.n,acc.P+p/g.n,max acc.pmax p,max acc.wmax (w-u.coefficient),
    pairLoss::acc.pairs,loss::acc.common,(loss-pairLoss)::acc.diff,
    acc.valid && decide (d≤g.maxLoss ∧ p≤c.pUpper)⟩

def computeAcc (B : Bounds) (g : Grid) (c : Conditions) (p : Policy) : Acc :=
  g.bins.zipIdx.reverse.foldl (stage B g c p) {}

def thresholdAverage (n : ℕ) (mass threshold : ℤ) (xs : List ℤ) : ℤ :=
  if mass*n≤unit then threshold
  else threshold+divHi ((xs.map fun x => max 0 (x-threshold)).sum) (mass*n)

def thresholdValid (n : ℕ) (mass threshold : ℤ) (xs : List ℤ) : Bool :=
  if mass*n≤unit then xs.all (fun x => decide (x≤threshold)) else true

def cost (coef lo hi : ℤ) : ℤ := up coef (if 0 < coef then hi else lo)

def passes (B : Bounds) (g : Grid) (policy : Policy) (T : Thresholds) : Bool :=
  if unit < B.x0+B.y0 then true else
    let c := conditions B g
    let a := computeAcc B g c policy
    let target := if c.near then 0 else -(725*unit/1000000+1)
    let py := c.K-c.M+up a.pmax B.y1/6+1+(if c.near then 182*unit/10000+1 else 0)
    let common := 2*c.K-3*c.M+(cost a.wmax B.x0 B.x1).tdiv 2+1+up a.pmax B.y1
      +(if c.near then 266*unit/10000+1 else 0)
    g.valid && a.valid && decide (0 < c.Rvar) &&
    match T with
    | .separate e p =>
      thresholdValid g.n B.x0 e a.common && thresholdValid g.n B.y0 p a.pairs &&
        decide (cost (common+thresholdAverage g.n B.x0 e a.common) B.x0 B.x1+
          cost (py+thresholdAverage g.n B.y0 p a.pairs) B.y0 B.y1≤target)
    | .coupled e p =>
      let joint := thresholdAverage g.n (B.x0+B.y0) p a.pairs
      thresholdValid g.n B.x0 e a.diff && thresholdValid g.n (B.x0+B.y0) p a.pairs &&
        decide (cost (common+thresholdAverage g.n B.x0 e a.diff+joint) B.x0 B.x1+
          cost (py+joint) B.y0 B.y1≤target)

end SubadditiveProphet.Refined.ThreeScalarReplay
