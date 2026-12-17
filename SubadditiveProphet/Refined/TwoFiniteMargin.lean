import SubadditiveProphet.Refined.TwoAlignedMargin
import SubadditiveProphet.Refined.TwoCoefficientLimit
import SubadditiveProphet.Refined.TwoStageAreas
import SubadditiveProphet.Refined.Pricing

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset Filter Topology Budgets.Interval
open Construction (inventoryMass allHitGoods)

noncomputable section

variable {k q : ℕ}

private theorem return_error {n m : ℕ} (hk : 0 < n*m) (hK : 16 ∣ n*m)
    (R : Fin 2 → RegularRecord (n*m) q) {δ : ℝ} (hδ : 0 ≤ δ)
    (hReturn : |(SubadditiveProphet.Schedule.w (n*m):ℝ)^
      (Construction.overlapTestCount univ (twoPaths R)-2)-r^2*Real.exp (overlapFraction (twoPaths R))| ≤ δ) :
    (asynchronousPrice R:ℝ) ≤ (window-earlyOverlap (twoPaths R))^2 *
      (r^2*Real.exp (overlapFraction (twoPaths R))) + δ := by
  have hE := (overlap_domain hk hK (twoPaths R)).1
  have hW : 0 ≤ window-earlyOverlap (twoPaths R) ∧ window-earlyOverlap (twoPaths R) ≤ 1 := by
    unfold window
    constructor <;> linarith only [hE.1,hE.2]
  have hW' := pow_le_one₀ hW.1 hW.2 (n := 2)
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hReturn).2 (sq_nonneg (window-earlyOverlap (twoPaths R)))
  have h' := mul_le_of_le_one_left hδ hW'
  rw [asynchronousPrice_eq hk hK]
  nlinarith only [h,h']

private theorem finite_checker_stage_bounds {n m : ℕ} (hk : 1 < n*m) (hK : 16 ∣ n*m) (hN : 16 ∣ n)
    (hr : SubadditiveProphet.Schedule.r (n*m) ≤ 3/8) (R : Fin 2 → RegularRecord (n*m) q)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hCoeff : ∀ (i : Fin (n*m)) (b : Bool), (b = true ↔ Schedule.early i) →
        |onGridX0 i - basicRebate b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε ∧
        |onGridX i - breakpointRebate b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε ∧
        |onGridSlope i - incrementSlope b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε ∧
        |onGridRoom i - incrementRoom b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε)
    (hSync : (synchronousPrice R:ℝ) ≤ r^2*Real.exp (overlapFraction (twoPaths R))+δ)
    (qStage : Fin (n*m) → ℝ)
    (hRates : ∀ i, 0 ≤ qStage i ∧ qStage i ≤ incrementSlope (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ)) ∧
      qStage i*overlapFraction (twoPaths R) ≤ incrementRoom (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ))) :
    let W := twoPaths R
    let E := synchronousDates W
    let e := earlyOverlap W
    let x := overlapFraction W
    let f := r^2*Real.exp x
    let L := referenceLoss e x f qStage
    let Err := 24/((n*m:ℕ):ℝ)+6*ε+δ
    2*((∑ i : Fin (n*m), referenceX i)/(n*m:ℝ)) - 2*e*((∑ i ∈ earlyDates (n*m), referenceX₀ i)/(n*m:ℝ)) -
      ((∑ i ∈ earlySharedDates W, L i)/(n*m:ℝ)) - ((∑ i ∈ lateSharedDates W, L i)/(n*m:ℝ)) - Err ≤
      ((∑ i ∈ univ \ E, (stagePairRebate R ∅ i:ℝ)) + ∑ i ∈ E, max 0 (synchronousGain R i:ℝ))/(n*m:ℝ) := by
  dsimp only
  let W := twoPaths R
  let E := synchronousDates W
  let e := earlyOverlap W
  let x := overlapFraction W
  let f := r^2*Real.exp x
  let L := referenceLoss e x f qStage
  let P (i : Fin (n*m)) := if Schedule.early i then 2*e*referenceX₀ i else 0
  let Err := 24/((n*m:ℕ):ℝ)+6*ε+δ
  have he : 0 ≤ e ∧ e ≤ 1 := by
    have hE := (overlap_domain (by omega : 0<n*m) hK W).1
    exact ⟨hE.1,hE.2.trans (by norm_num)⟩
  have hErr : 0 ≤ Err := by unfold Err; positivity
  have hChoice (i : Fin (n*m)) :
      qStage i*prefixFraction E i ≤ onGridSlope i*prefixFraction E i+ε ∧
      qStage i*prefixFraction E i ≤ onGridRoom i+ε := by
    have h := hCoeff i _ (indexed_bin_early hN i)
    have hq := hRates i
    have hl := prefix_le_total E i
    have hl1 := hl.trans (overlap_le_one W)
    have hl0 : 0 ≤ prefixFraction E i := by unfold prefixFraction; positivity
    have hSlope : qStage i ≤ onGridSlope i+ε := by linarith only [hq.2.1,(abs_le.mp h.2.2.1).1]
    have hR := mul_le_mul_of_nonneg_right hSlope hl0
    have hε' := mul_le_of_le_one_right hε hl1
    constructor
    · nlinarith only [hR,hε']
    · have hM := (mul_le_mul_of_nonneg_left hl hq.1).trans hq.2.2
      linarith only [hM,(abs_le.mp h.2.2.2).1]
  have hDistinct (i : Fin (n*m)) (hi : i ∉ E) :
      2*referenceX i - P i + 2*qStage i*prefixFraction E i - Err ≤ (stagePairRebate R ∅ i:ℝ) := by
    have hCh := hChoice i
    have h := distinct_stage_bound hk hK hr R i hi hCh.1 hCh.2
    have hC := hCoeff i _ (indexed_bin_early hN i)
    change |onGridX0 i-referenceX₀ i| ≤ ε ∧ |onGridX i-referenceX i| ≤ ε ∧ _ at hC
    have hX := (abs_le.mp hC.2.1).1
    have hX₀ := mul_le_mul_of_nonneg_left (abs_le.mp hC.1).2 he.1
    have hε' := mul_le_of_le_one_left hε he.2
    unfold P Err
    by_cases hE : Schedule.early i
    · simp only [hE,if_true] at h ⊢
      have heq : 2*((earlySharedDates (twoPaths R)).card:ℝ)/((n*m:ℕ):ℝ) = 2*e := by unfold e earlyOverlap W; ring
      rw [heq] at h
      nlinarith only [h,hX,hX₀,hε',hδ]
    · simp only [hE,if_false] at h ⊢
      nlinarith only [h,hX,hε,hδ]
  have hShared (i : Fin (n*m)) (hi : i ∈ E) :
      2*referenceX₀ i + 2*qStage i*prefixFraction E i-f-Err ≤ (synchronousGain R i:ℝ) := by
    have hCh := hChoice i
    have h := shared_stage_bound hk hr R i hi hCh.1 hCh.2
    have hC := hCoeff i _ (indexed_bin_early hN i)
    have hX : -ε ≤ onGridX0 i-referenceX₀ i := (abs_le.mp hC.1).1
    unfold Err
    nlinarith only [h,hX,hε,hSync]
  have h := discrete_rebate_bound E hErr (fun i => (hRates i).1) hDistinct hShared
  have hp (i : Fin (n*m)) : P i = if (makeBin n (stageBin i).val).early then 2*e*referenceX₀ i else 0 := by
    simp [P,indexed_bin_early hN i]
  have hL : (∑ i ∈ E, ((2*referenceX i-P i)-2*discreteTail qStage i-
      max (-2*qStage i*((E.card:ℝ)/((n*m:ℕ):ℝ))) (2*referenceX₀ i-f))) = ∑ i ∈ E, L i := by
    apply sum_congr rfl
    intro i _
    unfold L referenceLoss x overlapFraction
    rw [hp]
    split_ifs <;> ring
  have hSp : (∑ i ∈ E, L i) = (∑ i ∈ earlySharedDates W,L i)+(∑ i ∈ lateSharedDates W,L i) :=
    (sum_filter_add_sum_filter_not E Schedule.early L).symm
  have hP : (∑ i, P i) = 2*e*∑ i ∈ earlyDates (n*m),referenceX₀ i := by
    simp [P,earlyDates,sum_filter, mul_sum, mul_ite]
  rw [hL,hSp,sum_sub_distrib,← mul_sum,hP] at h
  have hk' : (0:ℝ) < (n*m:ℕ) := by exact_mod_cast (show 0<n*m by omega)
  have h' := div_le_div_of_nonneg_right h hk'.le
  rw [sub_div,mul_div_cancel_left₀ _ hk'.ne'] at h'
  simp only [sub_div,add_div,mul_div_assoc,Nat.cast_mul,sub_add_eq_sub_sub] at h'
  simpa only [add_div] using h'


set_option maxHeartbeats 2800000 in
/-- The exact baseline earns the checked profile-dependent margin, with
explicit slack for the finite stage coefficients and event approximations. -/
theorem exactTwoBase_aligned_bound {n m : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 16 ∣ n)
    (hk : 1 < n*m) (hr : SubadditiveProphet.Schedule.r (n*m) ≤ 3/8)
    (R : Fin 2 → RegularRecord (n*m) q) (B : Rectangle) (te tz : ℚ)
    (hGeo : ∀ i < n, binGeometryValid n i = true) (hcheck : passesWith n ((List.range n).map (makeBin n)) B te tz = true)
    (he : B.x.Contains (earlyOverlap (twoPaths R))) (hz : B.y.Contains (lateOverlap (twoPaths R)))
    (helo : 0 ≤ B.x.lo) (hzlo : 0 ≤ B.y.lo) (hehi : B.x.hi ≤ 5/16)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hCoeff : ∀ (i : Fin (n*m)) (b : Bool), (b = true ↔ Schedule.early i) →
        |onGridX0 i - basicRebate b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε ∧
        |onGridX i - breakpointRebate b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε ∧
        |onGridSlope i - incrementSlope b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε ∧
        |onGridRoom i - incrementRoom b ((i.val:ℝ)/(n*m:ℝ))| ≤ ε)
    (hSync : |(synchronousPrice R:ℝ)-r^2*Real.exp (overlapFraction (twoPaths R))| ≤ δ)
    (hAsync : |(SubadditiveProphet.Schedule.w (n*m):ℝ)^
      (Construction.overlapTestCount univ (twoPaths R)-2)-r^2*Real.exp (overlapFraction (twoPaths R))| ≤ δ)
    (hHit : c^2+r^2*(Real.exp (overlapFraction (twoPaths R))-1)-ε ≤
      (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ))
    (hArea : firstRebateIntegral-ε ≤ fullBreakpointAverage (n*m))
    (hOpen : opening-c-ε ≤ (Schedule.openingOnGrid (n*m):ℝ)-(SubadditiveProphet.Schedule.c (n*m):ℝ)) :
    let x := overlapFraction (twoPaths R)
    baseCover+2*complementaryCredit + (if x ≤ 1/16 then x/500 else complementaryCredit) -
      (13*ε+2*δ+96/(n*m:ℝ)+4/(n*m:ℝ)^2) ≤ exactTwoBase R := by
  dsimp only
  let W := twoPaths R
  let E := synchronousDates W
  let e := earlyOverlap W
  let z := lateOverlap W
  let x := overlapFraction W
  let f := r^2*Real.exp x
  let qStage (i : Fin (n*m)) : ℝ := binRate (B.x.hi+B.y.hi) (makeBin n (stageBin i).val)
  let L := referenceLoss e x f qStage
  let J := (∑ i ∈ earlyDates (n*m), referenceX₀ i)/(n*m:ℝ)
  let A := (∑ i : Fin (n*m), referenceX i)/(n*m:ℝ)
  let LE := (∑ i ∈ earlySharedDates W, L i)/(n*m:ℝ)
  let LZ := (∑ i ∈ lateSharedDates W, L i)/(n*m:ℝ)
  let V := ((∑ i ∈ univ \ E, (stagePairRebate R ∅ i:ℝ)) + ∑ i ∈ E, max 0 (synchronousGain R i:ℝ))/((n*m:ℕ):ℝ)
  have hK : 16 ∣ n*m := Nat.dvd_mul_right_of_dvd hN _
  have hAligned := aligned_box_margin hm hn hN W B te tz hGeo hcheck he hz helo hzlo hehi
  have hM : (if x ≤ 1/16 then x/500 else complementaryCredit) ≤ excess e z J LE LZ := hAligned.2
  have hStage : 2*A-2*e*J-LE-LZ-(24/(n*m:ℝ)+6*ε+δ) ≤ V := by
    have hh := finite_checker_stage_bounds hk hK hN hr R hε hδ hCoeff
      (by linarith only [(abs_le.mp hSync).2]) qStage hAligned.1
    simpa only [V,Nat.cast_mul] using hh
  have hReturn : (asynchronousPrice R:ℝ) ≤ (window-e)^2*f+δ := return_error (by omega) hK R hδ hAsync
  have hA : firstRebateIntegral-2*ε ≤ A := by
    have hSum : (∑ i, onGridX i) ≤ ∑ i : Fin (n*m), (referenceX i+ε) :=
      sum_le_sum (fun i _ => by
        have h := (abs_le.mp (hCoeff i _ (indexed_bin_early hN i)).2.1).2
        change onGridX i-referenceX i ≤ ε at h
        linarith only [h])
    have h' := div_le_div_of_nonneg_right hSum (show 0 ≤ (n*m:ℝ) by positivity)
    have hk' : (n*m:ℝ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hm.ne')
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,add_div,
      mul_div_cancel_left₀ _ hk'] at h'
    have hh : fullBreakpointAverage (n*m) ≤ A+ε := by
      simpa only [fullBreakpointAverage, A, Nat.cast_mul] using h'
    linarith only [hh,hArea]
  have hX : e+z = x := overlap_split W
  unfold excess at hM
  rw [hX] at hM
  change _ ≤ r^2*(1-window^2)*(Real.exp x-1)+f*e*(2*window-e)-2*e*J-LE-LZ at hM
  have hAlg : r^2*(Real.exp x-1)-(window-e)^2*f+r^2*window^2 =
      r^2*(1-window^2)*(Real.exp x-1)+f*e*(2*window-e) := by unfold f; ring
  rw [← hAlg] at hM
  let margin := if x ≤ 1/16 then x/500 else complementaryCredit
  change margin ≤ _ at hM
  change c^2+r^2*(Real.exp x-1)-ε ≤ _ at hHit
  have hBudget := two_budget_identity
  unfold twoRecordBudget at hBudget
  have hOpen' : opening = baseOpening+complementaryCredit := rfl
  unfold exactTwoBase
  change baseCover+2*complementaryCredit+margin-(13*ε+2*δ+96/(n*m:ℝ)+4/(n*m:ℝ)^2) ≤
    2*((Schedule.openingOnGrid (n*m):ℝ)-(SubadditiveProphet.Schedule.c (n*m):ℝ)) +
    (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) + V - (asynchronousPrice R:ℝ) -
    (72/((n*m:ℕ):ℝ)+4/((n*m:ℕ):ℝ)^2)
  simp only [Nat.cast_mul,div_eq_mul_inv] at hStage ⊢
  linarith only [hM,hStage,hReturn,hA,hHit,hBudget,hOpen,hOpen']

/-- The two-record baseline transfer is uniform over market width and record
pair on the common subsequence of stage counts. -/
theorem eventual_exactTwoBase_margin :
    ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, 6144 ∣ k → ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
      let x := overlapFraction (twoPaths R)
      baseCover+2*complementaryCredit + (if x ≤ 1/16 then x/500 else complementaryCredit) - ε ≤ exactTwoBase R := by
  intro ε hε
  let η := ε/16
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨p,hp,hHit⟩ := uniform_two_jointHit
  obtain ⟨t,ht,hReturn⟩ := uniform_return_survival
  have hR : r < ((3/8:ℚ):ℝ) := by push_cast; linarith only [r_coarse.2]
  have hκ : Tendsto (fun k : ℕ => 96/(k:ℝ)+4/(k:ℝ)^2) atTop (𝓝 0) := by
    have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv,inv_pow] using (hi.const_mul (96:ℝ)).add ((hi.pow 2).const_mul (4:ℝ))
  have hc : Tendsto (fun k : ℕ => (SubadditiveProphet.Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [SubadditiveProphet.Schedule.c,c] using SubadditiveProphet.Schedule.tendsto_r.const_sub (1:ℝ)
  filter_upwards [uniform_grid_coefficients η hη,hHit,hReturn,hp.eventually_lt_const hη,
    ht.eventually_lt_const hη, fullBreakpointAverage_limit.eventually_const_lt (sub_lt_self _ hη),
    (openingOnGrid_tendsto.sub hc).eventually_const_lt (sub_lt_self _ hη),hκ.eventually_lt_const hη,
    SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hR,eventually_ge_atTop 2] with
    k hCoeff hHit hReturn hp ht hArea hOpen hκ hR hk hD q R
  have hK : 16 ∣ k := (by decide : 16 ∣ 6144).trans hD
  have hDom := overlap_domain (by omega : 0<k) hK (twoPaths R)
  obtain ⟨n,bins,B,te,tz,hn,hbins,hGeo,he,hz,hlo,hzlo,hhi,hCheck⟩ := certified_box hDom.1 hDom.2
  have hNk : n ∣ k := (show n ∣ 6144 by rcases hn with rfl|rfl <;> decide).trans hD
  have hN : 16 ∣ n := by rcases hn with rfl|rfl <;> decide
  have hn' : 0 < n := by rcases hn with rfl|rfl <;> decide
  rcases hNk with ⟨m,rfl⟩
  have hm : 0 < m := by
    by_contra! h
    have hm' : m=0 := by omega
    simp [hm'] at hk
  subst bins
  have hC (i : Fin (n*m)) (b : Bool) (hb : b=true ↔ Schedule.early i) :=
    let h := hCoeff i b hb
    And.intro h.1.le (And.intro h.2.1.le (And.intro h.2.2.1.le h.2.2.2.le))
  have hS : |(synchronousPrice R:ℝ)-r^2*Real.exp (overlapFraction (twoPaths R))| ≤ η := by
    have h := hReturn q (twoPaths R) 1 (by decide)
    simpa only [synchronousPrice,Rat.cast_pow] using h.trans ht.le
  have hA := (hReturn q (twoPaths R) 2 (by decide)).trans ht.le
  have hJ := hHit q R
  have hJ' : c^2+r^2*(Real.exp (overlapFraction (twoPaths R))-1)-η ≤
      (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) := by linarith only [hJ,hp]
  have h := exactTwoBase_aligned_bound hm hn' hN (by omega) (by exact_mod_cast hR.le)
    R B te tz hGeo hCheck he hz hlo hzlo hhi hη.le hη.le (by simpa only [Nat.cast_mul] using hC)
    hS hA hJ' hArea.le hOpen.le
  push_cast at hκ
  dsimp only at h ⊢
  linarith only [h,hκ,show 16*η = ε by dsimp [η]; ring]


private def twoDeficiencies (k : ℕ) : Set ℝ := {v | v=0 ∨
  6144 ∣ k ∧ ∃ (q : ℕ) (R : Fin 2 → RegularRecord k q),
    let x := overlapFraction (twoPaths R)
    v = baseCover+2*complementaryCredit + (if x ≤ 1/16 then x/500 else complementaryCredit)-exactTwoBase R}

/-- The uniform finite-stage loss may also be represented by a single
nonnegative sequence tending to zero. -/
theorem uniform_exactTwoBase_margin :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, 6144 ∣ k → ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
        let x := overlapFraction (twoPaths R)
        baseCover+2*complementaryCredit + (if x ≤ 1/16 then x/500 else complementaryCredit)-e k ≤ exactTwoBase R := by
  let e (k : ℕ) := sSup (twoDeficiencies k)
  have hNonempty (k : ℕ) : (twoDeficiencies k).Nonempty := ⟨0,Or.inl rfl⟩
  have hBound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ v ∈ twoDeficiencies k, v ≤ ε := by
    filter_upwards [eventual_exactTwoBase_margin ε hε] with k h v hv
    rcases hv with he | ⟨hk,q,R,hR⟩
    · simpa only [he] using hε.le
    · have h' := h hk q R
      dsimp only at hR h'
      linarith only [h',hR]
  have hBdd : ∀ᶠ k : ℕ in atTop, BddAbove (twoDeficiencies k) :=
    (hBound 1 zero_lt_one).mono fun _ h => ⟨1,h⟩
  refine ⟨e,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [hBdd,hBound (ε/2) (half_pos hε)] with k hk h
    have hE₀ : 0 ≤ e k := le_csSup hk (Or.inl rfl)
    have hE : e k ≤ ε/2 := csSup_le (hNonempty k) h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hE₀]
    linarith only [hE,hε]
  · filter_upwards [hBdd] with k hk hD q R
    let x := overlapFraction (twoPaths R)
    let D := baseCover+2*complementaryCredit+(if x ≤ 1/16 then x/500 else complementaryCredit)
    have hE : D-exactTwoBase R ≤ e k := le_csSup hk (Or.inr ⟨hD,q,R,rfl⟩)
    change D-e k ≤ exactTwoBase R
    linarith only [hE]

end

end SubadditiveProphet.Refined.TwoBaseline
