import SubadditiveProphet.Refined.ThreeCheckedStageProfile
import SubadditiveProphet.Refined.ThreeScalarAlignedSuffix
import SubadditiveProphet.Refined.ThreeScalarNumerics

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction ThreeScalarReplay ThreeDyadic
open scoped BigOperators

private abbrev scaled (a : ℤ) : ℝ := (value a:ℚ)
private theorem scaled_add (a b : ℤ) : scaled (a+b)=scaled a+scaled b := by unfold scaled value; push_cast; ring
private theorem scaled_sub (a b : ℤ) : scaled (a-b)=scaled a-scaled b := by unfold scaled value; push_cast; ring
private theorem scaled_zero : scaled 0=0 := by norm_num [scaled,value]
private theorem scaled_pos {a : ℤ} (h : 0<a) : 0<scaled a := Rat.cast_pos.mpr
  (div_pos (by exact_mod_cast h) (by norm_num [unit]))
private theorem scaled_order {a b : ℤ} (h : a≤b) : scaled a≤scaled b := Rat.cast_le.mpr
  (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit]))

private theorem scaled_nonneg_int {a : ℤ} (h : 0≤scaled a) : 0≤a := by
  have hq : (0:ℚ)≤value a := Rat.cast_nonneg.mp h
  unfold value at hq
  have h' := (le_div_iff₀ (show (0:ℚ)<unit by norm_num [unit])).mp hq
  rw [zero_mul] at h'
  exact_mod_cast h'

theorem passes_grid_validity (B : Bounds) (g : Grid) (policy : ThreeScalarReplay.Policy) (T : Thresholds)
    (hIn : B.x0+B.y0≤unit) (h : passes B g policy T=true) :
    let c := conditions B g
    let acc := computeAcc B g c policy
    g.valid=true ∧ acc.valid=true ∧ 0<c.Rvar := by
  simp only [passes,if_neg (not_lt_of_ge hIn),Bool.and_eq_true_iff,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2⟩

private theorem scaled_r2_le : scaled r2≤r^2 := by
  have he : value (-unit)=(-1:ℚ) := by norm_num [value,unit]
  have hl : scaled ThreeDyadic.r≤r := by
    simpa only [ThreeDyadic.r,he,Rat.cast_neg,Rat.cast_one,r] using
      (exponential_sound (-unit) (by rw [he]; norm_num)).1
  have h := (Rat.cast_le (K:=ℝ)).mpr (value_mul_le ThreeDyadic.r ThreeDyadic.r)
  rw [Rat.cast_mul] at h
  have hNonneg : 0≤scaled ThreeDyadic.r := scaled_zero ▸ scaled_order (by decide +kernel)
  rw [pow_two]
  exact h.trans (mul_le_mul hl hl hNonneg (Real.exp_pos _).le)

private theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum=∑ j : Fin n, f j.val := by
  classical
  rw [sum_list_map_count,Fin.sum_univ_eq_sum_range]
  have hF : (List.range n).toFinset=range n := by ext j; simp
  rw [← hF]
  apply sum_congr rfl
  intro j hj
  rw [List.count_eq_one_of_mem (List.nodup_range : (List.range n).Nodup) (List.mem_toFinset.mp hj),one_nsmul]

private theorem checked_miss_mean {n m : ℕ} (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (hn : 0<n) (hm : 0<m) :
    let g := makeGrid n
    let c := conditions B g
    let stage : StageProfile (n*m) := checkedStageProfile B policy
    normalizedDateSum univ stage.miss≤scaled (if c.higher then g.meanSharp else g.meanLoss) := by
  let g := makeGrid n
  let c := conditions B g
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  let f (j : ℕ) := scaled (if c.higher then (makeBin n j).sharp else (makeBin n j).loss)
  dsimp only
  unfold normalizedDateSum
  change (∑ i, f (dateBin i).val)/((n*m:ℕ):ℝ) ≤ _
  rw [whole_grid_average hm (fun j => f j.val),← list_range_sum]
  have h := grid_mean_sound n hn c.higher
  cases hHigher : c.higher <;> simpa [f,g,makeGrid,List.map_map,Function.comp_def,hHigher] using h

/-- The stage ledger’s empirical maximums and residual exponential loss
satisfy the corresponding fixed-point comparisons. -/
theorem checked_grid_rates {n m : ℕ} (B : Bounds) (policy : ThreeScalarReplay.Policy) (T : Thresholds)
    (hn : 0<n) (hm : 0<m) (hIn : B.x0+B.y0≤unit)
    (hPass : passes B (makeGrid n) policy T=true)
    (hAlign : 16∣n) (hDyadic : (n:ℤ)∣unit)
    {x y : ℝ} (h : B.has x y) (hx : 0≤x) (hy : 0≤y) (hTotal : x+y≤1) :
    let g := makeGrid n
    let c := conditions B g
    let acc := computeAcc B g c policy
    let stage : StageProfile (n*m) := checkedStageProfile B policy
    let dStar := r^2-normalizedDateSum univ stage.miss
    0≤scaled acc.pmax ∧
      scaled c.Rvar ≤ dStar-scaled acc.pmax ∧ 0<scaled c.Rvar ∧
      ∀ i,
        (0≤stage.miss i ∧ stage.miss i≤scaled g.maxLoss) ∧
        0≤stage.commonRate i ∧ 0≤stage.pairRate i ∧
        stage.pairRate i≤scaled acc.pmax ∧ stage.commonRate i-stage.commonSlope i≤scaled acc.wmax := by
  let g := makeGrid n
  let c := conditions B g
  let acc := computeAcc B g c policy
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  have hOK := passes_grid_validity B g policy T hIn hPass
  change g.valid=true ∧ acc.valid=true ∧ 0<c.Rvar at hOK
  let data := g.bins.zipIdx
  have hData : acc=foldStages B g c policy data := rfl
  have hValid : (foldStages B g c policy data).valid=true := hData ▸ hOK.2.1
  have hRoom := conditions_room_sound B g h hx hy hTotal
  change 0≤scaled c.v ∧ _ at hRoom
  have hvZ := scaled_nonneg_int hRoom.1
  have hPup : 0≤c.pUpper := by
    change 0≤2*mul c.v (makeBin n 0).slope
    exact mul_nonneg (by norm_num) (Int.ediv_nonneg
      (Int.mul_nonneg hvZ (makeBin_slope_nonneg n 0)) (by norm_num [unit]))
  have hPmax := foldStages_pair_max_upper B g c policy data hPup hValid
  have hMean := checked_miss_mean B policy hn hm
  change normalizedDateSum univ stage.miss ≤ scaled (if c.higher then g.meanSharp else g.meanLoss) at hMean
  have hResid : scaled c.Rvar ≤ r^2-normalizedDateSum univ stage.miss-scaled acc.pmax := by
    change scaled (r2-(if c.higher then g.meanSharp else g.meanLoss)-c.pUpper) ≤ _
    rw [scaled_sub,scaled_sub]
    have hP := scaled_order hPmax
    rw [← hData] at hP
    linarith only [scaled_r2_le,hMean,hP]
  have hStep (i : Fin (n*m)) :
      (0≤stage.miss i ∧ stage.miss i≤scaled g.maxLoss) ∧
        0≤stage.commonRate i ∧ 0≤stage.pairRate i ∧
        stage.pairRate i≤scaled acc.pmax ∧ stage.commonRate i-stage.commonSlope i≤scaled acc.wmax := by
    let j := dateBin i
    let b := (checkedBin i,j.val)
    have hb : b ∈ data := by
      have hi : j.val < data.length := by simp [data,g,makeGrid,j.isLt]
      have hGet := List.getElem_mem (l := data) (n := j.val) hi
      rw [makeGrid_indexed_bin n j] at hGet
      exact hGet
    have hBin := cover_date_bin_enclosed hAlign hDyadic i
    have hRates := checked_stage_rates_real B policy hAlign hDyadic i hOK.1 h hx hy hTotal
    have hMax := foldStages_bin_maxima B g c policy data b hb
    have hVal := foldStages_bin_valid B g c policy data b hb hValid
    have hD : 0≤stage.miss i := by
      change 0≤scaled (if c.higher then (checkedBin i).sharp else (checkedBin i).loss)
      have hNonneg := stage_breakpoint_bounds i
      have hV := stage_factor_bounds i
      have hA : 0≤stageBaseMass i := by unfold stageBaseMass r; positivity
      have hr₀ : 0≤r := (Real.exp_pos _).le
      have hr₁ : r<1 := Real.exp_lt_one_iff.mpr (by norm_num [r])
      split_ifs with hCase
      · exact (by positivity [hV.1] : 0≤r*(stageFactor i*r^2*stageBaseMass i)).trans hBin.sharpHi
      · have hh : 0≤1-r+(stageFactor i-1)*(1-stageB i) := add_nonneg (sub_nonneg.mpr hr₁.le)
          (mul_nonneg (sub_nonneg.mpr hV.1) (sub_nonneg.mpr hNonneg.2))
        have hdPos := mul_nonneg (div_nonneg hr₀ (sub_nonneg.mpr hr₁.le))
          (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hV.1]) (sq_nonneg r)) hA) hh)
        exact hdPos.trans hBin.lossHi
    have hMaxP := scaled_order hMax.1
    have hMaxW := scaled_order hMax.2
    rw [scaled_sub,← hData] at hMaxW
    rw [← hData] at hMaxP
    change stage.pairRate i≤scaled acc.pmax at hMaxP
    change stage.commonRate i-stage.commonSlope i≤scaled acc.wmax at hMaxW
    have hDR := scaled_order hVal.1
    exact ⟨⟨hD,hDR⟩,by rw [hRates.2.2.2.2.2.1]; positivity [hRates.1,hRates.2.2.1],
      by rw [hRates.2.2.2.2.2.2]; positivity [hRates.1,hRates.2.2.1],hMaxP,hMaxW⟩
  have hPmax₀ : 0≤scaled acc.pmax := by
    let i : Fin (n*m) := ⟨0,Nat.mul_pos hn hm⟩
    exact (hStep i).2.2.1.trans (hStep i).2.2.2.1
  exact ⟨hPmax₀,hResid,scaled_pos hOK.2.2,hStep⟩


theorem checked_grid_miss_coefficient {n m : ℕ} (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (hn : 0<n) (hm : 0<m) (hGrid : (makeGrid n).valid=true) :
    let g := makeGrid n
    let c := conditions B g
    let stage : StageProfile (n*m) := checkedStageProfile B policy
    let d := r2-(if c.higher then g.meanSharp else g.meanLoss)
    0≤d ∧ scaled d≤r^2-normalizedDateSum univ stage.miss := by
  let g := makeGrid n
  let c := conditions B g
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  have hValid : (g.bins.all (fun b => decide (0≤b.room)) &&
      decide (g.meanLoss<r2 ∧ g.meanSharp<r2))=true := hGrid
  have hd := of_decide_eq_true (Bool.and_eq_true_iff.mp hValid).2
  have hMean := checked_miss_mean B policy hn hm
  change normalizedDateSum univ stage.miss≤scaled (if c.higher then g.meanSharp else g.meanLoss) at hMean
  change 0≤r2-(if c.higher then g.meanSharp else g.meanLoss) ∧
    scaled (r2-(if c.higher then g.meanSharp else g.meanLoss))≤r^2-normalizedDateSum univ stage.miss
  constructor
  · split_ifs
    · exact sub_nonneg.mpr hd.2.le
    · exact sub_nonneg.mpr hd.1.le
  · rw [scaled_sub]
    exact sub_le_sub scaled_r2_le hMean

end SubadditiveProphet.Refined.ThreeRecords
