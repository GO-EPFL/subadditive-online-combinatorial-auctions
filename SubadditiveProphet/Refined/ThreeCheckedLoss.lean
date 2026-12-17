import SubadditiveProphet.Refined.ThreeCheckedGridFacts
import SubadditiveProphet.Refined.ThreeScalarGridAverage

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction ThreeScalarReplay
open SubadditiveProphet.Budgets.ThreeInventory (commonDates pairDates common_pair_disjoint)
open scoped BigOperators

private abbrev scaled (a : ℤ) : ℝ := (ThreeDyadic.value a:ℚ)

private theorem scaled_add (a b : ℤ) : scaled (a+b)=scaled a+scaled b := by
  unfold scaled ThreeDyadic.value
  push_cast
  ring

private theorem scaled_sub (a b : ℤ) : scaled (a-b)=scaled a-scaled b := by
  unfold scaled ThreeDyadic.value
  push_cast
  ring

private theorem scaled_scale (n a : ℤ) : scaled (n*a)=(n:ℝ)*scaled a := by
  unfold scaled ThreeDyadic.value
  push_cast
  ring

private noncomputable def plainArea {n m : ℕ} (D : Finset (Fin (n*m))) (j : ℕ) : ℝ :=
  ((D.filter (fun i => (dateBin i).val=j)).card:ℝ)/(n*m:ℕ)

private theorem plainArea_eq_binMass {n m : ℕ} (D : Finset (Fin (n*m))) (j : Fin n) :
    plainArea D j.val=binMass D j := by
  unfold plainArea binMass
  have he : D.filter (fun i => (dateBin i).val=j.val) = D.filter (fun i => dateBin i=j) := by
    ext i
    simp only [mem_filter,Fin.ext_iff]
  rw [he]
  norm_num

private theorem normalized_column_upper {n m : ℕ} (D : Finset (Fin (n*m)))
    (xs : List ℤ) (f : Fin (n*m) → ℝ)
    (h : ∀ i∈D, f i≤scaled (xs[(dateBin i).val]?.getD 0)) :
    normalizedDateSum D f≤weightedColumn n xs (plainArea D) := by
  have hh := div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg (n*m))
  unfold normalizedDateSum weightedColumn
  refine hh.trans_eq ?_
  have h := weighted_binMass_eq D (fun j => scaled (xs[j.val]?.getD 0))
  rw [← Fin.sum_univ_eq_sum_range]
  rw [Nat.cast_mul,h]
  apply sum_congr rfl
  intro j _
  rw [plainArea_eq_binMass]

set_option maxRecDepth 6000 in
/-- The actual finite deficit profile satisfies the scalar checker bound
up to the signed diagonal correction in its strict prefix counts. -/
theorem checked_finite_ledger_loss {n m q : ℕ} (hn : 0<n) (hm : 0<m) (hAlign : 16∣n)
    (hDyadic : (n:ℤ)∣ThreeDyadic.unit) (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (T : Thresholds) (hN : B.WellFormed)
    (hPass : passes B (makeGrid n) policy T=true)
    (W : Fin 3 → Construction.Path (n*m) q)
    (hBox : B.has (dateLength (commonDates W)) (dateLength (pairDates W))) :
    let stage : StageProfile (n*m) := checkedStageProfile B policy
    let E := commonDates W
    let P := singletonDates W
    let x := dateLength E
    let y := dateLength (pairDates W)
    let Φ := ∑ s : Fin 3, (Real.exp (x+dateLength (P s))-1)
    let c := conditions B (makeGrid n)
    let acc := computeAcc B (makeGrid n) c policy
    let diagonal := |scaled acc.wmax| *x/(2*((n*m:ℕ):ℝ))
    let loss := -(r^2)*Φ+r^3*(Real.exp (2*x+y)-1)+normalizedDateSum univ (stageDeficit E P stage)-diagonal
    if c.near then loss≤ -(266/10000)*x-(182/10000)*y else loss≤ -(725/1000000) := by
  classical
  let g := makeGrid n
  let c := conditions B g
  let acc := computeAcc B g c policy
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  let E := commonDates W
  let P := singletonDates W
  let A := pairDates W
  let x := dateLength E
  let y := dateLength A
  let Φ := ∑ s : Fin 3, (Real.exp (x+dateLength (P s))-1)
  let dStar := r^2-normalizedDateSum univ stage.miss
  let dMax := scaled g.maxLoss
  let pMax := scaled acc.pmax
  let wMax := scaled acc.wmax
  let S := 3*(Real.exp (x+y/3)-1)
  let ζ := max 0 ((2-dMax/(dStar-pMax))/3)
  let joint := r^3*(Real.exp (2*x+y)-1)
  let diagonal := |wMax| *x/(2*((n*m:ℕ):ℝ))
  let loss := -(r^2)*Φ+joint+normalizedDateSum univ (stageDeficit E P stage)-diagonal
  have hk : 0<n*m := Nat.mul_pos hn hm
  have hTri : 0≤x ∧ 0≤y ∧ x+y≤1 :=
    SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hk
  have hIn : B.x0+B.y0≤ThreeDyadic.unit := by
    by_contra hh
    exact (not_lt_of_ge hTri.2.2) (excluded_rectangle B hBox (lt_of_not_ge hh))
  obtain ⟨hX0,_,hX1,hY0,_,hY1⟩ := hN
  have hFacts := checked_grid_rates B policy T hn hm hIn hPass hAlign hDyadic hBox hTri.1 hTri.2.1 hTri.2.2
  have hOK := passes_grid_validity B g policy T hIn hPass
  change g.valid=true ∧ acc.valid=true ∧ 0<c.Rvar at hOK
  change 0≤pMax ∧ scaled c.Rvar≤dStar-pMax ∧ 0<scaled c.Rvar ∧ _ at hFacts
  have hDP : 0<dStar-pMax := hFacts.2.2.1.trans_le hFacts.2.1
  have hE : Disjoint E A := common_pair_disjoint W
  have hA : (univ : Finset (Fin 3)).biUnion P=A := (pairDates_eq_singletonDates W).symm
  have hDis : ∀ a b, a≠b → Disjoint (P a) (P b) := fun _ _ h => singletonDates_disjoint W h
  have hO := finite_stage_loss_algebra hk E P hDis (hA.symm ▸ hE)
    stage.commonRate stage.pairRate stage.commonSlope stage.miss stage.nominal stage.delta
    stage.commonCredit stage.pairCredit wMax pMax dMax joint
    (fun i _ => (hFacts.2.2.2 i).2.2.2.2)
    (fun i => (hFacts.2.2.2 i).2.2.2.1) hFacts.1
    (fun i => (hFacts.2.2.2 i).1) hDP
  dsimp only at hO
  rw [hA] at hO
  have hExact := normalized_stageDeficit E P hDis stage
  dsimp only at hExact
  rw [hA] at hExact
  let LE (i : Fin (n*m)) := 3*stage.nominal i-S*stage.miss i-normalizedSuffix stage.commonRate i-stage.commonCredit i
  let LP (i : Fin (n*m)) := 2*stage.delta i-normalizedSuffix stage.pairRate i-
    2*stage.miss i*(Real.exp x-1)-ζ*Real.exp x*y*stage.miss i-stage.pairCredit i
  have hLoss : loss≤ -dStar*S+normalizedDateSum E LE+normalizedDateSum A LP+
      wMax*x^2/2+pMax*(x*y+y^2/6)+joint := by
    unfold loss diagonal
    rw [hExact]
    dsimp only [dStar,S,ζ,LE,LP]
    nlinarith only [hO]
  have hDmax : 0≤dMax := by
    let i : Fin (n*m) := ⟨0,hk⟩
    exact (hFacts.2.2.2 i).1.1.trans (hFacts.2.2.2 i).1.2
  have hVar : scaled c.varianceCoeff≤ζ :=
    conditions_variance_sound B g hDmax le_rfl hOK.2.2 hFacts.2.1
  have hwBin (j : Fin n) : 0≤scaled (commonRate c (makeBin n j.val)) := by
    let i : Fin (n*m) := finProdFinEquiv (j,⟨0,hm⟩)
    have hh := (hFacts.2.2.2 i).2.1
    change 0≤scaled (commonRate c (makeBin n (dateBin i).val)) at hh
    simpa [i,dateBin] using hh
  have hpBin (j : Fin n) : 0≤scaled (pairRate c (makeBin n j.val)) := by
    let i : Fin (n*m) := finProdFinEquiv (j,⟨0,hm⟩)
    have hh := (hFacts.2.2.2 i).2.2.1
    change 0≤scaled (pairRate c (makeBin n (dateBin i).val)) at hh
    simpa [i,dateBin] using hh
  let data := g.bins.zipIdx
  have hColumns (i : Fin (n*m)) :
      LE i≤scaled (acc.common[(dateBin i).val]?.getD 0) ∧
      LP i≤scaled (acc.pairs[(dateBin i).val]?.getD 0) := by
    let j := dateBin i
    let a := foldStages B g c policy (data.drop (j.val+1))
    have hz : j.val<data.length := by simp [data,g,makeGrid,j.isLt]
    have hAt := folded_stage_columns B g c policy data j.val hz
    dsimp only at hAt
    rw [makeGrid_indexed_bin n j] at hAt
    have hTail := aligned_accumulator_suffix B policy hn hm i hwBin hpBin
    have hBin := cover_date_bin_enclosed hAlign hDyadic i
    have hC := shared_conditions_sound B g hBox hX0 hY0 hX1 hY1 hTri.2.2
    have hLo := stage_common_loss_sound B g c policy a (checkedBin i) j.val hBin.YHi
      hC.uniformGain hTail.1 (hFacts.2.2.2 i).1.1
    have hLP := stage_mixed_loss_sound B g a policy (checkedBin i) j.val hBox
      hX0 hY0 hX1 hY1 hTri.2.2 hBin.deltaHi hTail.2 hVar (hFacts.2.2.2 i).1.1
    change LE i ≤ scaled ((ThreeScalarReplay.stage B g c policy a ((makeBin n j.val),j.val)).common.headD 0) at hLo
    change LP i ≤ scaled ((ThreeScalarReplay.stage B g c policy a ((makeBin n j.val),j.val)).pairs.headD 0) at hLP
    have he (l : List ℤ) : l.headD 0=l.head?.getD 0 := by cases l <;> rfl
    rw [he,← hAt.1] at hLo
    rw [he,← hAt.2.1] at hLP
    exact ⟨hLo,hLP⟩
  have hECol := normalized_column_upper E acc.common LE (fun i _ => (hColumns i).1)
  have hPCol := normalized_column_upper A acc.pairs LP (fun i _ => (hColumns i).2)
  have hExpHi := conditions_K_sound B g hBox hX0 hY0 hTri.2.2
  have hCoef := checked_grid_miss_coefficient B policy hn hm hOK.1
  have hExpLo := conditions_M_sound B g hBox hX0 hY0 hTri.2.2 hCoef.1 hCoef.2
  change joint ≤ scaled c.K*(2*x+y) at hExpHi
  change scaled c.M*(3*x+y) ≤ dStar*S at hExpLo
  let wX := scaled ((cost acc.wmax B.x0 B.x1).tdiv 2+1)
  let pY := scaled (ThreeDyadic.up acc.pmax B.y1)
  let pY6 := scaled (ThreeDyadic.up acc.pmax B.y1/6+1)
  have hEnd := overlap_terms_sound B acc hBox
  change wMax*x ≤ 2*wX ∧ pMax*scaled B.y1 ≤ pY ∧ pMax*scaled B.y1/6 ≤ pY6 at hEnd
  have hyHi : y≤scaled B.y1 := hBox.2.2.2
  have hyW : pMax*y≤pY := (mul_le_mul_of_nonneg_left hyHi hFacts.1).trans hEnd.2.1
  have hyW6 : pMax*y/6≤pY6 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyHi hFacts.1) (by norm_num)).trans hEnd.2.2
  have hW := mul_le_mul_of_nonneg_right hEnd.1 hTri.1
  have hPx := mul_le_mul_of_nonneg_right hyW hTri.1
  have hPy := mul_le_mul_of_nonneg_right hyW6 hTri.2.1
  have hCommon : scaled (commonHead B c acc)=2*scaled c.K-3*scaled c.M+wX+pY := by
    unfold commonHead wX pY
    simp only [scaled_add,scaled_sub,scaled_scale,Int.cast_ofNat]
    ring
  have hPair : scaled (pairHead B c acc)=scaled c.K-scaled c.M+pY6 := by
    unfold pairHead pY6
    simp only [scaled_add,scaled_sub]
    ring
  have hHead : loss ≤ x*scaled (commonHead B c acc)+y*scaled (pairHead B c acc)+
      weightedColumn n acc.common (plainArea E)+weightedColumn n acc.pairs (plainArea A) := by
    rw [hCommon,hPair]
    nlinarith only [hLoss,hExpHi,hExpLo,hECol,hPCol,hW,hPx,hPy]
  have hXsum : ∑ i ∈ range n, plainArea E i=x := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [plainArea_eq_binMass]
    simpa only [x,dateLength,Nat.cast_mul] using sum_binMass E
  have hYsum : ∑ i ∈ range n, plainArea A i=y := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [plainArea_eq_binMass]
    simpa only [y,dateLength,Nat.cast_mul] using sum_binMass A
  have hArea (j : ℕ) (hj : j<n) :
      0≤plainArea E j ∧ 0≤plainArea A j ∧ plainArea E j+plainArea A j≤1/(n:ℝ) := by
    let l : Fin n := ⟨j,hj⟩
    have hU := (binMass_range hn hm (E∪A) l).2
    have hEA : binMass (E∪A) l=binMass E l+binMass A l := by
      unfold binMass
      rw [filter_union,card_union_of_disjoint (hE.mono (filter_subset ..) (filter_subset ..)),
        Nat.cast_add,add_div]
    rw [hEA] at hU
    exact ⟨by unfold plainArea; positivity,by unfold plainArea; positivity,
      by simpa only [← plainArea_eq_binMass] using hU⟩
  exact checked_grid_loss B n policy T hn hIn hPass hBox _ _ hArea hXsum hYsum hHead

end SubadditiveProphet.Refined.ThreeRecords
