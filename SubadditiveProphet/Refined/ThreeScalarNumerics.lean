import SubadditiveProphet.Refined.ThreeScalarArithmetic

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (a : ℤ) : ℝ := (value a:ℚ)

private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring

def commonHead (B : Bounds) (c : Conditions) (a : Acc) : ℤ :=
  2*c.K-3*c.M+(cost a.wmax B.x0 B.x1).tdiv 2+1+up a.pmax B.y1

def pairHead (B : Bounds) (c : Conditions) (a : Acc) : ℤ :=
  c.K-c.M+up a.pmax B.y1/6+1

def commonTail (B : Bounds) (g : Grid) (a : Acc) : Thresholds → ℤ
  | .separate e _ => thresholdAverage g.n B.x0 e a.common
  | .coupled e p =>
    thresholdAverage g.n B.x0 e a.diff+thresholdAverage g.n (B.x0+B.y0) p a.pairs

def pairTail (B : Bounds) (g : Grid) (a : Acc) : Thresholds → ℤ
  | .separate _ p => thresholdAverage g.n B.y0 p a.pairs
  | .coupled _ p => thresholdAverage g.n (B.x0+B.y0) p a.pairs

private def xPenalty (c : Conditions) : ℤ := if c.near then 266*unit/10000+1 else 0
private def yPenalty (c : Conditions) : ℤ := if c.near then 182*unit/10000+1 else 0
private def numericTarget (c : Conditions) : ℤ := if c.near then 0 else -(725*unit/1000000+1)

theorem rounded_affine_of_passes (B : Bounds) (g : Grid) (policy : Policy) (T : Thresholds)
    (hIn : B.x0+B.y0 ≤ unit) (hPass : passes B g policy T = true) {x y : ℝ} (h : B.has x y) :
    let c := conditions B g
    let a := computeAcc B g c policy
    x*R (commonHead B c a+commonTail B g a T)+y*R (pairHead B c a+pairTail B g a T)+
      x*R (xPenalty c)+y*R (yPenalty c) ≤ R (numericTarget c) := by
  let c := conditions B g
  let a := computeAcc B g c policy
  let cx := commonHead B c a+commonTail B g a T+xPenalty c
  let cy := pairHead B c a+pairTail B g a T+yPenalty c
  have hNumeric : cost cx B.x0 B.x1+cost cy B.y0 B.y1 ≤ numericTarget c := by
    change cost cx B.x0 B.x1+cost cy B.y0 B.y1 ≤
      (if (conditions B g).near then 0 else -(725*unit/1000000+1))
    simp only [passes,if_neg (not_lt_of_ge hIn),Bool.and_eq_true_iff] at hPass
    have hNum := hPass.2
    cases T with
    | separate e p =>
      simp only [Bool.and_eq_true_iff] at hNum
      obtain ⟨_,hCheck⟩ := hNum
      have hCheck := of_decide_eq_true hCheck
      convert hCheck using 1
      dsimp only [cx,cy,commonHead,pairHead,commonTail,pairTail,xPenalty,yPenalty]
      congr 1 <;> congr 1 <;> ring
    | coupled e p =>
      simp only [Bool.and_eq_true_iff] at hNum
      obtain ⟨_,hCheck⟩ := hNum
      have hCheck := of_decide_eq_true hCheck
      convert hCheck using 1
      dsimp only [cx,cy,commonHead,pairHead,commonTail,pairTail,xPenalty,yPenalty]
      congr 1 <;> congr 1 <;> ring
  have hA := signed_rectangle_bound h hNumeric
  change x*R (commonHead B c a+commonTail B g a T+xPenalty c)+
    y*R (pairHead B c a+pairTail B g a T+yPenalty c) ≤ R (numericTarget c) at hA
  rw [R_add (commonHead B c a+commonTail B g a T) (xPenalty c),
    R_add (pairHead B c a+pairTail B g a T) (yPenalty c)] at hA
  change x*R (commonHead B c a+commonTail B g a T)+y*R (pairHead B c a+pairTail B g a T)+
    x*R (xPenalty c)+y*R (yPenalty c) ≤ R (numericTarget c)
  linarith only [hA]

/-- Once the two date-bin averages enclose the real loss, a passing leaf
implies either the full saving or the two near-origin deductions. -/
theorem checked_loss_deduction (B : Bounds) (g : Grid) (policy : Policy) (T : Thresholds)
    (hIn : B.x0+B.y0 ≤ unit) (hPass : passes B g policy T = true) {x y loss : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : B.has x y)
    (hLoss : let c := conditions B g
      let a := computeAcc B g c policy
      loss ≤ x*R (commonHead B c a+commonTail B g a T)+y*R (pairHead B c a+pairTail B g a T)) :
    if (conditions B g).near then loss ≤ -(266/10000)*x-(182/10000)*y
      else loss ≤ -(725/1000000) := by
  have hh := rounded_affine_of_passes B g policy T hIn hPass h
  let c := conditions B g
  change if c.near then _ else _
  split_ifs with hNear
  · have hb : (266/10000:ℝ) ≤ R (266*unit/10000+1) := by norm_num [R,value,unit]
    have hq : (182/10000:ℝ) ≤ R (182*unit/10000+1) := by norm_num [R,value,unit]
    change _ + x*R (xPenalty c)+y*R (yPenalty c) ≤ R (numericTarget c) at hh
    simp only [xPenalty,yPenalty,numericTarget,hNear,ite_true] at hh
    have h0 : R 0=0 := by norm_num [R,value]
    rw [h0] at hh
    have hxB := mul_le_mul_of_nonneg_left hb hx
    have hyB := mul_le_mul_of_nonneg_left hq hy
    linarith only [hh,hLoss,hxB,hyB]
  · change _ + x*R (xPenalty c)+y*R (yPenalty c) ≤ R (numericTarget c) at hh
    simp only [xPenalty,yPenalty,numericTarget,if_neg hNear] at hh
    have h0 : R 0=0 := by norm_num [R,value]
    rw [h0,mul_zero,mul_zero,add_zero,add_zero] at hh
    exact (hLoss.trans hh).trans (by norm_num [R,value,unit])

end SubadditiveProphet.Refined.ThreeScalarReplay
