import SubadditiveProphet.Refined.TwoBaseline
import SubadditiveProphet.Budgets.DyadicExponential

namespace SubadditiveProphet.Refined.TwoBaseline

open Budgets.Interval

def scale : ℚ := 10^10

def lowerGrid (v : ℚ) : ℚ := (⌊v*scale⌋ : ℚ)/scale

def upperGrid (v : ℚ) : ℚ := (⌈v*scale⌉ : ℚ)/scale

theorem lowerGrid_le (v : ℚ) : lowerGrid v ≤ v := by
  unfold lowerGrid
  exact (div_le_iff₀ (by norm_num [scale])).2 (Int.floor_le _)

theorem le_upperGrid (v : ℚ) : v ≤ upperGrid v := by
  unfold upperGrid
  exact (le_div_iff₀ (by norm_num [scale])).2 (Int.le_ceil _)

def rInterval : Box :=
  let box := Box.dyadicExpPoint (-1)
  ⟨lowerGrid box.lo,upperGrid box.hi⟩

theorem rInterval_sound : rInterval.Contains r := by
  simpa [r] using (Box.dyadicExpPoint_contains (-1)).weaken (J := rInterval) (lowerGrid_le _) (le_upperGrid _)

structure Bin where
  early : Bool
  Xhi : ℚ
  X0lo : ℚ
  X0hi : ℚ
  slopeLo : ℚ
  roomLo : ℚ
deriving DecidableEq

def makeBin (n i : ℕ) : Bin :=
  let early := decide (16*(i+1) ≤ 5*n)
  let factor : ℚ := if early then 21/16 else 1
  let left := (Box.dyadicExpPoint (-(i:ℚ)/n)).hi
  let right := (Box.dyadicExpPoint (-((i:ℚ)+1)/n)).lo
  let aLo := rInterval.lo * right
  let bLo := factor * aLo
  let bHi := factor * rInterval.hi * left
  let r2Lo := rInterval.lo^2
  let r2Hi := rInterval.hi^2
  ⟨early, upperGrid (r2Hi*factor*bHi*(2-bHi)),
    lowerGrid (r2Lo*bLo*(2-bLo)), upperGrid (r2Hi*bHi*(2-bHi)),
    lowerGrid (r2Lo*factor*aLo), lowerGrid (r2Lo*factor*bLo*(1-bLo))⟩

def binRate (xHi : ℚ) (b : Bin) : ℚ :=
  if xHi = 0 then b.slopeLo else min b.slopeLo (lowerGrid (b.roomLo/xHi))

def binLossHi (eLo xHi hitHi tail : ℚ) (b : Bin) : ℚ :=
  let q := binRate xHi b
  upperGrid (2*(b.Xhi - if b.early then eLo*b.X0lo else 0) - 2*tail -
    max (-2*q*xHi) (2*b.X0lo-hitHi))

/-- Stepwise loss bounds and a running lower bound on the future rebate
integral. The input bins are listed in chronological order. -/
def losses (n : ℕ) (eLo xHi hitHi : ℚ) (bins : List Bin) : List (Bool × ℚ) × ℚ :=
  bins.foldr (fun b acc =>
    let tail := acc.2
    ((b.early,binLossHi eLo xHi hitHi tail b) :: acc.1,
      tail + lowerGrid (binRate xHi b/n))) ([],0)

def threshold (n : ℕ) (mass : ℚ) (values : List ℚ) : ℚ :=
  let ordered := values.mergeSort (fun a b => decide (b ≤ a))
  ordered[⌊mass*n⌋.toNat]?.getD (ordered.getLastD 0)

def averageUpper (n : ℕ) (mass t : ℚ) (values : List ℚ) : ℚ :=
  if mass = 0 then values.max?.getD 0
  else upperGrid (t + (values.map (fun v => max 0 (v-t))).sum / n / mass)

def cornerProductUpper (lo hi coefficient : ℚ) : ℚ :=
  upperGrid (max (coefficient*lo) (coefficient*hi))

def boxLossCoeffs (n : ℕ) (bins : List Bin) (R : Rectangle) (te tz : ℚ) : ℚ × ℚ :=
  let xLo := R.x.lo + R.y.lo
  let xHi := R.x.hi + R.y.hi
  let fLo := lowerGrid (rInterval.lo^2 * (Box.dyadicExpPoint xLo).lo)
  let fHi := upperGrid (rInterval.hi^2 * (Box.dyadicExpPoint xHi).hi)
  let ls := (losses n R.x.lo xHi fHi bins).1
  let earlyLoss := averageUpper n R.x.lo te ((ls.filter Prod.fst).map Prod.snd)
  let lateLoss := averageUpper n R.y.lo tz ((ls.filter (fun p => !p.1)).map Prod.snd)
  let Z := upperGrid (((bins.filter Bin.early).map Bin.X0hi).sum / n)
  let φ := lowerGrid (rInterval.lo^2*(1-(5/16)^2)*expSlopeLower 12 xLo)
  (earlyLoss+2*Z - fLo*(2*(5/16)-R.x.hi)-φ,lateLoss-φ)

def passesWith (n : ℕ) (bins : List Bin) (R : Rectangle) (te tz : ℚ) : Bool :=
  let (ce,cz) := boxLossCoeffs n bins R te tz
  let upper := fun a b => cornerProductUpper R.x.lo R.x.hi a + cornerProductUpper R.y.lo R.y.hi b
  if R.x.hi + R.y.hi ≤ 1/16 then decide (upper (ce+1/500) (cz+1/500) ≤ 0)
  else decide (upper ce cz ≤ -(31/100000))

def domain : Rectangle := ⟨⟨0,5/16⟩,⟨0,11/16⟩⟩


end SubadditiveProphet.Refined.TwoBaseline
