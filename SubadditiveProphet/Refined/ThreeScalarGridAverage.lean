import SubadditiveProphet.Refined.ThreeScalarAccumulator
import SubadditiveProphet.Refined.ThreeScalarThreshold
import SubadditiveProphet.Refined.ThreeScalarNumerics

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open Finset ThreeDyadic
open scoped BigOperators

private abbrev R (a : ℤ) : ℝ := (value a:ℚ)

private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring
private theorem R_sub (a b : ℤ) : R (a-b)=R a-R b := by unfold R value; push_cast; ring

noncomputable def weightedColumn (n : ℕ) (xs : List ℤ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, f i*R (xs[i]?.getD 0)

private theorem column_threshold {n : ℕ} (hn : 0<n) (xs : List ℤ) (hLen : xs.length=n)
    (mass threshold : ℤ) (hValid : thresholdValid n mass threshold xs = true)
    (f : ℕ → ℝ) (hF : ∀ i<n, 0 ≤ f i ∧ f i ≤ 1/(n:ℝ))
    (hMass : R mass ≤ ∑ i ∈ range n, f i) :
    weightedColumn n xs f ≤ R (thresholdAverage n mass threshold xs)*(∑ i ∈ range n, f i) := by
  have hCast : (∑ i : Fin xs.length, f i.val) = ∑ i ∈ range n, f i := by
    rw [Fin.sum_univ_eq_sum_range,hLen]
  have hFin := thresholdAverage_sound hn xs mass threshold hValid
    (fun i => f i.val) (fun i => hF i.val (hLen ▸ i.isLt)) (by rwa [hCast])
  change (∑ i : Fin xs.length, f i.val*R xs[i]) ≤ _ at hFin
  rw [hCast] at hFin
  have hEq : weightedColumn n xs f = ∑ i : Fin xs.length, f i.val*R xs[i] := by
    unfold weightedColumn
    rw [← hLen,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
    simp only [Fin.getElem_fin]
  rw [hEq]
  exact hFin

private theorem column_coupling {n : ℕ} {p q d : List ℤ}
    (hp : p.length=n) (hq : q.length=n) (hd : d.length=n)
    (hDiff : d = List.zipWith (·-·) p q) (a b : ℕ → ℝ) :
    weightedColumn n p a+weightedColumn n q b =
      weightedColumn n d a+weightedColumn n q (fun i => a i+b i) := by
  unfold weightedColumn
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hPi : i < p.length := by rw [hp]; exact mem_range.mp hi
  have hQi : i < q.length := by rw [hq]; exact mem_range.mp hi
  have hDi : i < d.length := by rw [hd]; exact mem_range.mp hi
  have hZ : i < (List.zipWith (·-·) p q).length := by rw [←hDiff]; exact hDi
  have he : d[i] = p[i]-q[i] := by
    subst d
    rw [List.getElem_zipWith]
  rw [List.getElem?_eq_getElem hPi,List.getElem?_eq_getElem hQi,List.getElem?_eq_getElem hDi]
  simp only [Option.getD_some,he,R_sub]
  ring

/-- The passing checker bounds actual partial-bin date masses. The coupled
threshold uses the same pair column on both collections of dates and
uses the difference column only on the common dates. -/
theorem checked_grid_loss (B : Bounds) (n : ℕ) (policy : Policy) (T : Thresholds)
    (hn : 0 < n) (hIn : B.x0+B.y0 ≤ unit) (hPass : passes B (makeGrid n) policy T = true)
    {x y loss : ℝ} (h : B.has x y) (f g : ℕ → ℝ)
    (hMass : ∀ i<n, 0 ≤ f i ∧ 0 ≤ g i ∧ f i+g i ≤ 1/(n:ℝ))
    (hX : ∑ i ∈ range n, f i = x) (hY : ∑ i ∈ range n, g i = y)
    (hLoss : let grid := makeGrid n
      let c := conditions B grid
      let a := computeAcc B grid c policy
      loss ≤ x*R (commonHead B c a)+y*R (pairHead B c a)+
        weightedColumn n a.common f+weightedColumn n a.pairs g) :
    if (conditions B (makeGrid n)).near then loss ≤ -(266/10000)*x-(182/10000)*y
      else loss ≤ -(725/1000000) := by
  let grid := makeGrid n
  let c := conditions B grid
  let a := computeAcc B grid c policy
  have hG : grid.bins.length=n := by simp [grid,makeGrid]
  obtain ⟨hp,hq,hd,hDiff⟩ := computeAcc_columns B grid c policy
  rw [hG] at hp hq hd
  have hx : 0 ≤ x := hX ▸ sum_nonneg (fun i hi => (hMass i (mem_range.mp hi)).1)
  have hy : 0 ≤ y := hY ▸ sum_nonneg (fun i hi => (hMass i (mem_range.mp hi)).2.1)
  have hF (i : ℕ) (hi : i<n) : 0 ≤ f i ∧ f i ≤ 1/(n:ℝ) := by
    obtain ⟨ha,hb,hc⟩ := hMass i hi
    exact ⟨ha,by linarith only [hb,hc]⟩
  have hGm (i : ℕ) (hi : i<n) : 0 ≤ g i ∧ g i ≤ 1/(n:ℝ) := by
    obtain ⟨ha,hb,hc⟩ := hMass i hi
    exact ⟨hb,by linarith only [ha,hc]⟩
  have hJ (i : ℕ) (hi : i<n) : 0 ≤ f i+g i ∧ f i+g i ≤ 1/(n:ℝ) := by
    obtain ⟨ha,hb,hc⟩ := hMass i hi
    exact ⟨add_nonneg ha hb,hc⟩
  have hJsum : ∑ i ∈ range n, (f i+g i) = x+y := by rw [sum_add_distrib,hX,hY]
  have hMf : R B.x0 ≤ ∑ i ∈ range n, f i := hX.symm ▸ h.1
  have hMg : R B.y0 ≤ ∑ i ∈ range n, g i := hY.symm ▸ h.2.2.1
  have hMj : R (B.x0+B.y0) ≤ ∑ i ∈ range n, (f i+g i) := by
    rw [R_add,hJsum]
    exact add_le_add h.1 h.2.2.1
  apply checked_loss_deduction B grid policy T hIn hPass hx hy h
  change loss ≤ x*R (commonHead B c a+commonTail B grid a T)+y*R (pairHead B c a+pairTail B grid a T)
  change loss ≤ x*R (commonHead B c a)+y*R (pairHead B c a)+weightedColumn n a.common f+
    weightedColumn n a.pairs g at hLoss
  simp only [passes,if_neg (not_lt_of_ge hIn),Bool.and_eq_true_iff] at hPass
  have hCheck := hPass.2
  cases T with
  | separate e p =>
    simp only [Bool.and_eq_true_iff] at hCheck
    have hf := column_threshold hn a.common hp B.x0 e hCheck.1.1 f hF hMf
    have hg := column_threshold hn a.pairs hq B.y0 p hCheck.1.2 g hGm hMg
    rw [hX] at hf
    rw [hY] at hg
    simp only [commonTail,pairTail,R_add]
    change _ ≤ x*(R _+R (thresholdAverage n B.x0 e a.common))+
      y*(R _+R (thresholdAverage n B.y0 p a.pairs))
    nlinarith only [hf,hg,hLoss]
  | coupled e p =>
    simp only [Bool.and_eq_true_iff] at hCheck
    have hf := column_threshold hn a.diff hd B.x0 e hCheck.1.1 f hF hMf
    have hg := column_threshold hn a.pairs hq (B.x0+B.y0) p hCheck.1.2 _ hJ hMj
    have hR := column_coupling hp hq hd hDiff f g
    rw [hX] at hf
    rw [hJsum] at hg
    simp only [commonTail,pairTail,R_add]
    change _ ≤ x*(R _+(R (thresholdAverage n B.x0 e a.diff)+R (thresholdAverage n (B.x0+B.y0) p a.pairs)))+
      y*(R _+R (thresholdAverage n (B.x0+B.y0) p a.pairs))
    nlinarith only [hf,hg,hLoss,hR]

end SubadditiveProphet.Refined.ThreeScalarReplay
