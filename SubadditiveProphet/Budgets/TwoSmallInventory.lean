import SubadditiveProphet.Budgets.TwoSmallPieces

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Construction CommonPartition Filter Topology
noncomputable section

private theorem uniform_async_survival :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ (∀ k, 0≤u k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (W : Fin 2 → Construction.Path k q),
        (Schedule.w k:ℝ)^(overlapTestCount univ W-2) ≤
          r^2*Real.exp (((twoCoincidenceDates W).card:ℝ)/k)+u k := by
  obtain ⟨e,he,hE⟩ := Schedule.uniform_survival_limit 2
  let u (k : ℕ) := |e k|+|Real.exp ((2:ℝ)/k)-1|
  have hv : Tendsto (fun k : ℕ => Real.exp ((2:ℝ)/k)) atTop (𝓝 1) := by
    have h : Tendsto (fun k : ℕ => (2:ℝ)/k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2:ℝ)
    have he : Tendsto Real.exp (𝓝 (0:ℝ)) (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt
    simpa [div_eq_mul_inv,Function.comp_def] using he.comp h
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (hv.sub_const (1:ℝ)).abs
    simpa [u] using he.abs.add h
  refine ⟨u,hu,fun k => add_nonneg (abs_nonneg _) (abs_nonneg _),?_⟩
  filter_upwards [hE,eventually_ge_atTop 2] with k hk hK q W
  let N := overlapTestCount (univ : Finset (Fin 2)) W
  let E := twoCoincidenceDates W
  let x := (E.card:ℝ)/k
  have hN : N+E.card=2*k := twoTotal_count W
  have hEc : E.card≤k := by simpa using card_le_univ E
  have hn : N-2≤2*k := by omega
  have hN₂ : 2≤N := by omega
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hNc : (N:ℝ)+(E.card:ℝ)=2*(k:ℝ) := by exact_mod_cast hN
  have hExp : -(↑(N-2):ℝ)/k = -2+x+2/(k:ℝ) := by
    rw [Nat.cast_sub hN₂]
    dsimp [x]
    field_simp
    linarith only [hNc]
  have hx₁ : x≤1 := (div_le_one hk').mpr (Nat.cast_le.mpr hEc)
  have hrx : r^2*Real.exp x = Real.exp (-2+x) := by
    rw [r,← Real.exp_nat_mul,← Real.exp_add]
    norm_num
  have hBase0 : 0≤r^2*Real.exp x := by positivity
  have hBase1 : r^2*Real.exp x≤1 := by
    rw [hrx,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [hx₁])
  have h := (abs_le.mp (hk (N-2) hn)).2
  rw [hExp,Real.exp_add,← hrx] at h
  have h' := mul_le_mul_of_nonneg_left (le_abs_self (Real.exp ((2:ℝ)/k)-1)) hBase0
  have h'' := mul_le_of_le_one_left (abs_nonneg (Real.exp ((2:ℝ)/k)-1)) hBase1
  change (Schedule.w k:ℝ)^(N-2) ≤ _
  dsimp [u]
  nlinarith only [h,h',h'',le_abs_self (e k)]

private def dateKernelMax (k : ℕ) : ℝ :=
  max 0 (2*(1+(Schedule.c k:ℝ))*(Schedule.r k:ℝ)-1)

private def limitKernelMax : ℝ := 2*(1+c)*r-1

private theorem limitKernelMax_pos : 0 < limitKernelMax := by
  unfold limitKernelMax c
  have h1 : (36/100:ℝ) < r := lt_trans (by norm_num) r_coarse.1
  have h₂ : r < (37/100:ℝ) := lt_trans r_coarse.2 (by norm_num)
  have h3 : (163/100:ℝ) ≤ 1+(1-r) := by linarith only [h₂]
  have h := mul_le_mul h3 h1.le (by norm_num) (by linarith : 0≤1+(1-r))
  nlinarith only [h]

private theorem dateKernelMax_tendsto : Tendsto dateKernelMax atTop (𝓝 limitKernelMax) := by
  have hc : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)
  have h := (((hc.const_add (1:ℝ)).mul Schedule.tendsto_r).const_mul (2:ℝ)).sub_const 1
  have hv : Tendsto (fun k => 2*(1+(Schedule.c k:ℝ))*(Schedule.r k:ℝ)-1) atTop
      (𝓝 limitKernelMax) := by simpa only [limitKernelMax,mul_assoc] using h
  have h' := (tendsto_const_nhds (x := (0:ℝ))).max hv
  rw [max_eq_right limitKernelMax_pos.le] at h'
  exact h'

private theorem stage_A_bounds {k : ℕ} (hk : 1 < k) (i : Fin k) :
    0≤(Schedule.A i:ℝ) ∧
      (Schedule.A i:ℝ)≤(1+(Schedule.c k:ℝ))*(Schedule.r k:ℝ) ∧ (Schedule.A i:ℝ)≤2 := by
  have hr : 0≤Schedule.r k := pow_nonneg (Schedule.w_pos hk).le _
  have hr₁ : Schedule.r k≤1 := pow_le_one₀ (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le
  have hc : 0≤Schedule.c k := (Schedule.c_pos hk).le
  have h := mul_le_mul_of_nonneg_left (Schedule.u_le_one hk i) hr
  have hR : Schedule.A i ≤ (1+Schedule.c k)*Schedule.r k := by
    unfold Schedule.A Schedule.a
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using h) (by positivity)
  have h0 : 0≤Schedule.A i := mul_nonneg (by positivity) (Schedule.a_pos hk i).le
  have h1 : (1+Schedule.c k)*Schedule.r k ≤ 2 := by
    have h := mul_le_of_le_one_right (show 0≤1+Schedule.c k by positivity) hr₁
    unfold Schedule.c at h ⊢
    linarith only [h,hr]
  refine ⟨by exact_mod_cast h0,?_,by exact_mod_cast hR.trans h1⟩
  exact_mod_cast hR

private theorem kernel_erasure_finite {k q : ℕ} (hk : 1 < k)
    (W : Fin 2 → Construction.Path k q) (F : Finset (Fin k × Fin k))
    (hF : ∀ i j, (i,j)∈F ↔ (j,i)∈F)
    (p : ℝ) (hp : 0≤p) (hRow : ∀ i : Fin k, ((dateSelectorRow F i).card:ℝ)/k≤p) :
    r^2 * (∑ d∈F, ((Schedule.A d.1:ℝ)+(Schedule.A d.2:ℝ)-1))/(k:ℝ)^2 -
      r^2 * (∑ d∈legalDatePairs W F, ((Schedule.A d.1:ℝ)+(Schedule.A d.2:ℝ)-1))/(k:ℝ)^2 ≤
      2*r^2*dateKernelMax k*p*(((twoCoincidenceDates W).card:ℝ)/k)+3*r^2*dateKernelMax k/(k:ℝ) := by
  let L := ⌊(k:ℝ)*p⌋₊
  let f (d : Fin k × Fin k) := (Schedule.A d.1:ℝ)+(Schedule.A d.2:ℝ)-1
  let K := dateKernelMax k
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hK : 0≤K := le_max_left _ _
  have hf (d) (_ : d∈F) : f d≤K := by
    have h₁ := (stage_A_bounds hk d.1).2.1
    have h₂ := (stage_A_bounds hk d.2).2.1
    dsimp only [f,K,dateKernelMax]
    have hK' := le_max_right 0 (2*(1+(Schedule.c k:ℝ))*(Schedule.r k:ℝ)-1)
    nlinarith only [h₁,h₂,hK']
  have hCount (i : Fin k) : (F.filter fun d => d.1=i).card≤L := by
    rw [dateSelectorRow_card_eq]
    apply Nat.le_floor
    have h := (div_le_iff₀ hk').mp (hRow i)
    simpa [mul_comm] using h
  have hEr := legalDatePairs_weight_loss W F hF L (fun i _=>hCount i) f hK hf
  have hL : (L:ℝ)≤(k:ℝ)*p := Nat.floor_le (mul_nonneg hk'.le hp)
  have hCard : 0≤((twoCoincidenceDates W).card:ℝ) := Nat.cast_nonneg _
  have hBounds := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
    (show (0:ℝ)≤2*((twoCoincidenceDates W).card:ℝ) by positivity)) hK
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show _ ≤ 2*((twoCoincidenceDates W).card:ℝ)*((k:ℝ)*p)*K+3*(k:ℝ)*K
      from hEr.trans (add_le_add_left hBounds _)) (sq_nonneg r)) (sq_nonneg (k:ℝ))
  change _-_≤2*r^2*K*p*(((twoCoincidenceDates W).card:ℝ)/k)+3*r^2*K/(k:ℝ)
  simp only [mul_sub,sub_div] at h
  refine h.trans (le_of_eq ?_)
  field_simp

private theorem inventory_area_le_one {k : ℕ} (hk : 0 < k) (F : Finset (Fin k × Fin k)) :
    ((F.card:ℝ)/(k:ℝ)^2) ≤ 1 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  apply (div_le_one (pow_pos hk' 2)).mpr
  exact_mod_cast (show F.card ≤ k^2 by simpa [pow_two] using card_le_univ F)

/-- The gain after legal pair deletion and the shared return are bounded
uniformly by the un-erased kernel, minus the manuscript's two erasure
terms and an error vanishing on the finite grid. -/
private theorem uniform_selector_after_return (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 0))
    (hv0 : ∀ k, 0≤v k) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (W : Fin 2 → Construction.Path k q)
        (F : Finset (Fin k × Fin k)),
        (∀ i j, (i,j)∈F ↔ (j,i)∈F) →
        (∀ i : Fin k, ((dateSelectorRow F i).card:ℝ)/k≤rowLength T+v k) →
        ((F.card:ℝ)/(k:ℝ)^2 ≤ earlyArea+v k) →
        ((twoCoincidenceDates W).card:ℝ)/k≤1/50 →
        let S := legalDatePairs W F
        let x := ((twoCoincidenceDates W).card:ℝ)/k
        r^2*(∑ p∈F, ((Schedule.A p.1:ℝ)+(Schedule.A p.2:ℝ)-1))/(k:ℝ)^2 -
          2*r^2*limitKernelMax*rowLength T*x -
          r^2*Real.exp (1/50)*earlyArea*x - err k ≤
          (Schedule.r k:ℝ)^2*(∑ p∈S, ((Schedule.A p.1:ℝ)+(Schedule.A p.2:ℝ)))/(k:ℝ)^2 -
          ((S.card:ℝ)/(k:ℝ)^2)*(Schedule.w k:ℝ)^(overlapTestCount univ W-2) := by
  obtain ⟨u,hu,hu0,hprob⟩ := uniform_async_survival
  let a (k : ℕ) := 2*r^2*dateKernelMax k*(rowLength T+v k)
  let a₀ := 2*r^2*limitKernelMax*rowLength T
  let c₀ := r^2*Real.exp (1/50)
  let b (k : ℕ) := 3*r^2*dateKernelMax k/(k:ℝ)
  let d (k : ℕ) := 4*|(Schedule.r k:ℝ)^2-r^2|
  let err (k : ℕ) := |a k-a₀|+b k+c₀*v k+u k+d k
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ha : Tendsto a atTop (𝓝 a₀) := by
    simpa [a,a₀] using ((dateKernelMax_tendsto.const_mul (2*r^2)).mul (hv.const_add (rowLength T)))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b,div_eq_mul_inv] using (dateKernelMax_tendsto.const_mul (3*r^2)).mul hinv
  have hd : Tendsto d atTop (𝓝 0) := by
    have h : Tendsto (fun k => (Schedule.r k:ℝ)^2) atTop (𝓝 (r^2)) :=
      Schedule.tendsto_r.pow 2
    have h' := h.sub_const (r^2)
    rw [sub_self] at h'
    simpa [d] using h'.abs.const_mul (4:ℝ)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (((((ha.sub_const a₀).abs.add hb).add (hv.const_mul c₀)).add hu).add hd)
  refine ⟨err,he,?_⟩
  filter_upwards [hprob,eventually_ge_atTop 2] with k hP hk q W F hF hRow hArea hx
  let E := twoCoincidenceDates W
  let S := legalDatePairs W F
  let x := (E.card:ℝ)/k
  let area := (S.card:ℝ)/(k:ℝ)^2
  let A (i : Fin k) := (Schedule.A i:ℝ)
  let wsum := (∑ p∈S, (A p.1 + A p.2))/(k:ℝ)^2
  have hk₀ : 0<k := by omega
  have hk' : (0:ℝ)<k := by exact_mod_cast hk₀
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := hx.trans (by norm_num)
  have hS₀ : 0≤area := by dsimp [area]; positivity
  have hS₁ : area≤1 := inventory_area_le_one hk₀ S
  have hAreaS : area≤earlyArea+v k := by
    apply le_trans _ hArea
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (legalDatePairs_subset W F))) (sq_nonneg _)
  have hEr := kernel_erasure_finite hk W F hF (rowLength T+v k)
    (add_nonneg (rowLength_nonneg (by norm_num [T])) (hv0 k)) hRow
  change _-_≤a k*x+b k at hEr
  have hrow := mul_le_mul_of_nonneg_right (le_abs_self (a k-a₀)) hx0
  have hrow' := mul_le_of_le_one_right (abs_nonneg (a k-a₀)) hx1
  have hRel := hP q W
  change (Schedule.w k:ℝ)^(overlapTestCount univ W-2) ≤ r^2*Real.exp x+u k at hRel
  have hP' : area*(Schedule.w k:ℝ)^(overlapTestCount univ W-2)-r^2*area ≤ area*(c₀*x+u k) := by
    have hxE := exp_excess_le hx0 hx
    have h := mul_le_mul_of_nonneg_left hxE (sq_nonneg r)
    have h' : (Schedule.w k:ℝ)^(overlapTestCount univ W-2)-r^2 ≤ c₀*x+u k := by
      dsimp [c₀]
      linarith only [h,hRel]
    simpa only [mul_sub,mul_comm area (r^2)] using mul_le_mul_of_nonneg_left h' hS₀
  have hcx : 0≤c₀*x := by dsimp [c₀]; positivity
  have hRetErr₁ := mul_le_mul_of_nonneg_right hAreaS hcx
  have hRetErr₂ := mul_le_mul_of_nonneg_right hS₁ (hu0 k)
  have hRetErr₃ := mul_le_mul_of_nonneg_left hx1
    (show 0≤c₀*v k from mul_nonneg (by dsimp [c₀]; positivity) (hv0 k))
  have hRet : area*(Schedule.w k:ℝ)^(overlapTestCount univ W-2)-r^2*area ≤
      c₀*earlyArea*x+c₀*v k+u k := by
    nlinarith only [hP',hRetErr₁,hRetErr₂,hRetErr₃]
  have hWs0 : 0≤wsum := by
    dsimp [wsum]
    apply div_nonneg _ (sq_nonneg _)
    apply sum_nonneg
    intro p _
    exact add_nonneg (stage_A_bounds hk p.1).1 (stage_A_bounds hk p.2).1
  have hWs1 : wsum≤4 := by
    have hh := sum_le_sum (s := S) (fun p _ => add_le_add (stage_A_bounds hk p.1).2.2 (stage_A_bounds hk p.2).2.2)
    have h := div_le_div_of_nonneg_right hh (sq_nonneg (k:ℝ))
    simp only [show (2+2:ℝ)=4 by norm_num,sum_const,nsmul_eq_mul] at h
    change wsum ≤ (S.card:ℝ)*4/(k:ℝ)^2 at h
    have h' := mul_le_of_le_one_left (show (0:ℝ) ≤4 by norm_num) hS₁
    change (S.card:ℝ)/(k:ℝ)^2 * 4 ≤ 4 at h'
    rw [mul_comm _ (4:ℝ),mul_div_assoc] at h
    exact h.trans (by simpa only [mul_comm (4:ℝ)] using h')
  have hRg : r^2*wsum-(Schedule.r k:ℝ)^2*wsum≤d k := by
    have hAbs : r^2-(Schedule.r k:ℝ)^2≤|(Schedule.r k:ℝ)^2-r^2| := by
      calc
        _ = -((Schedule.r k:ℝ)^2-r^2) := by ring
        _ ≤ _ := neg_le_abs _
    have h := mul_le_mul_of_nonneg_right hAbs hWs0
    have h' := mul_le_mul_of_nonneg_left hWs1 (abs_nonneg ((Schedule.r k:ℝ)^2-r^2))
    dsimp [d]
    nlinarith only [h,h']
  have hSum :
      r^2*(∑ p∈S, (A p.1+A p.2-1))/(k:ℝ)^2 = r^2*wsum-r^2*area := by
    dsimp [wsum,area]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sub,sub_div]
    ring
  change _ - r^2*(∑ p∈S, (A p.1+A p.2-1))/(k:ℝ)^2 ≤ _ at hEr
  rw [hSum] at hEr
  change _-a₀*x-c₀*earlyArea*x-err k ≤
    (Schedule.r k:ℝ)^2*(∑ p∈S, (A p.1+A p.2))/(k:ℝ)^2 -
      area*(Schedule.w k:ℝ)^(overlapTestCount univ W-2)
  rw [mul_div_assoc ((Schedule.r k:ℝ)^2)]
  change _ ≤ (Schedule.r k:ℝ)^2*wsum - _
  dsimp [err]
  nlinarith only [hEr,hrow,hrow',hRet,hRg]

/-- Actual normalized prices meet the two-record budget uniformly for
small overlaps. The selector is constructed from the finite schedule. -/
theorem eventual_two_small_cover_budget :
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j : Fin 2 => (R j).val.leftover) →
      ((twoCoincidenceDates (twoPaths R)).card:ℝ)/k≤1/50 →
      G+3*b₂ ≤ (twoCoverCost R:ℝ) := by
  obtain ⟨margin,hm,v,hv,hv0,hSelector⟩ := exists_finite_two_selector
  obtain ⟨o,ho,hOrd⟩ := ordinary_reference_uniform
  obtain ⟨s,hs,hs0,hStage⟩ := two_stage_uniform
  obtain ⟨a,ha,hLoss⟩ := uniform_selector_after_return v hv hv0
  obtain ⟨l,hl,_,hLocal⟩ := uniform_two_local_losses
  let δ (k : ℕ) := o k+a k+2*l k+2*s k+64/(k:ℝ)+4/(k:ℝ)^2
  have hInv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hd := ((((ho.add ha).add (hl.const_mul (2:ℝ))).add (hs.const_mul (2:ℝ))).add
      (hInv.const_mul (64:ℝ))).add ((hInv.pow 2).const_mul (4:ℝ))
    simpa [δ,div_eq_mul_inv,inv_pow] using hd
  filter_upwards [hSelector,hOrd,hStage,hLoss,hLocal,Schedule.eventually_slice_parameters,
    hδ.eventually_lt_const hm] with k hSel hOrd hStage hLoss hLocal hk hδlt q R hCover hx
  obtain ⟨hk,hr,hT⟩ := hk
  obtain ⟨F,hSymm,hEarly,hRow,hRowMax,hArea,hGain⟩ := hSel
  let W := twoPaths R
  let E := twoCoincidenceDates W
  let x := (E.card:ℝ)/k
  let S := legalDatePairs W F
  obtain ⟨hCap,hLocal⟩ := hLocal E hx
  have hO := hOrd q R
  have hL := hLoss q W F hSymm hRowMax hArea hx
  have hF := finite_two_async_cover_lower hk hr hT R hCover F hSymm hEarly (hs0 k)
    (fun i => (hStage i).2) hRow hCap
  let ret := ((S.card:ℝ)/(k:ℝ)^2)*(Schedule.w k:ℝ)^(overlapTestCount univ W-2)
  let gain := (Schedule.r k:ℝ)^2*(∑ p∈S, ((Schedule.A p.1:ℝ)+(Schedule.A p.2:ℝ)))/(k:ℝ)^2
  let lost := (∑ i∈univ.filter (fun i : Fin k => Schedule.early i), finiteLocalLoss E i)/(k:ℝ)
  let ordinary := 2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
    (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ)+
    2*(totalBaseAverage k-lostAverage E+prefixPremiumAverage E)
  let rowCost := 2*r^2*limitKernelMax*rowLength T*x
  let kernelCost := r^2*Real.exp (1/50)*earlyArea*x
  let localCost := 2*limitLossCoeff*Real.exp (1/50)*x
  change G+2*b₂+(8/1000:ℝ)*x-o k ≤ ordinary at hO
  change _-rowCost-kernelCost-a k ≤ gain-ret at hL
  change ordinary+gain-ret-2*lost-2*s k-64/(k:ℝ)-4/(k:ℝ)^2 ≤ _ at hF
  have hLocal' : 2*lost ≤ localCost+2*l k := by
    change lost ≤ limitLossCoeff*Real.exp (1/50)*x+l k at hLocal
    dsimp only [localCost]
    linarith only [hLocal]
  have hEr := erasure_loss_upper (x := x) (rowLoss := rowCost) (kernelLoss := kernelCost)
    (localLoss := localCost) (by rfl) (by rfl) (by
      dsimp [localCost,limitLossCoeff]
      apply le_of_eq
      ring)
  have hx₀ : 0≤x := by dsimp [x]; positivity
  have hEr' := mul_le_mul_of_nonneg_right erasure_coefficient_upper.le hx₀
  dsimp only [δ] at hδlt
  linarith only [hO,hL,hF,hLocal',hGain,hEr,hEr',hδlt]

/-- The two-record cover bound for every overlap profile. -/
theorem eventual_two_cover_budget :
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j : Fin 2 => (R j).val.leftover) →
      G+3*b₂ ≤ (twoCoverCost R:ℝ) := by
  filter_upwards [eventual_two_small_cover_budget,eventual_two_large_cover_budget] with
    k hsmall hlarge q R hCover
  rcases le_total (((twoCoincidenceDates (twoPaths R)).card:ℝ)/k) (1/50) with h | h
  · exact hsmall q R hCover h
  · exact hlarge q R hCover h

end
end SubadditiveProphet.Budgets.TwoRecords
