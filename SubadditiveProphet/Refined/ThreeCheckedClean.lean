import SubadditiveProphet.Refined.ThreeDateNet
import SubadditiveProphet.Refined.ThreeActualOverlap
import SubadditiveProphet.Refined.ThreeActualTwoRivals
import SubadditiveProphet.Refined.ThreeCheckedStageProfile

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction ThreeScalarReplay
open SubadditiveProphet.Budgets.ThreeInventory (rivals commonDates pairDates commonFraction pairOnlyFraction)
open SubadditiveProphet.Budgets.ThreeSelector (selectorSection)
open scoped BigOperators

variable {n m q : ℕ}

private abbrev scaled (a : ℤ) : ℝ := (ThreeDyadic.value a:ℚ)

noncomputable def cleanStageBonus (plan : CoverPlan (n*m))
    (i : Fin (n*m)) : ℝ :=
  ∑ j : Fin 3, r^3*stageB i*
    (((selectorSection plan.triples j (rivals j).1 (rivals j).2 i).card:ℝ)/((n*m:ℕ):ℝ)^2)

private theorem clean_offer (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (R : Fin 3 → RegularRecord (n*m) q) (F : Finset (Fin (n*m))) (i : Fin (n*m))
    (j : Fin 3) (hI : i ∉ overlapDates (fun l => (R l).val.witness)) :
    let W (l : Fin 3) := (R l).val.witness
    let plan := planOfRectangle B policy W F
    (plan.selected R j).rival i = some (.twoDates (W (rivals j).1) (W (rivals j).2)
      (selectorSection plan.triples j (rivals j).1 (rivals j).2 i)) := by
  let W (l : Fin 3) := (R l).val.witness
  let plan := planOfRectangle B policy W F
  have hi := clean_of_not_mem_overlapDates W hI
  change plan.offer W i j (dateShape W i)=_
  cases hShape : dateShape W i with
  | clean h => rfl
  | paired s h =>
    exact (((by decide : ∀ s : Fin 3, (rivals s).1≠(rivals s).2) s) (hi h.shared)).elim
  | unanimous h => exact ((by decide : (0:Fin 3)≠1) (hi (h 0 1))).elim

set_option maxRecDepth 6000 in
/-- On an actual fully distinct date the selected cover policy earns the
ordinary two-rival stage credits and the clean triple bonus. -/
theorem uniform_checked_clean_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (n m q : ℕ), n*m=k → 16∣n → (n:ℤ)∣ThreeDyadic.unit →
        ∀ (B : Bounds) (policy : ThreeScalarReplay.Policy) (R : Fin 3 → RegularRecord (n*m) q)
          (F : Finset (Fin (n*m))) (i : Fin (n*m)),
          (makeGrid n).valid=true →
          let W (j : Fin 3) := (R j).val.witness
          let x := dateLength (commonDates W)
          let y := dateLength (pairDates W)
          let stage : StageProfile (n*m) := checkedStageProfile B policy
          let plan := planOfRectangle B policy W F
          B.has x y → i ∉ overlapDates W →
          3*stageNominal i - stage.miss i*(∑ j : Fin 3, (Real.exp (x+recordPairLength W j)-1))+
            stage.commonRate i*normalizedPrefix (commonDates W) i+
            stage.pairRate i*normalizedPrefix (pairDates W) i+cleanStageBonus plan i-e k ≤
            (plan.stageRebate R i:ℝ) := by
  classical
  obtain ⟨e,he,hE⟩ := uniform_selected_two_rival_rebate
  refine ⟨fun k => 3*e k,by simpa using he.const_mul (3:ℝ),?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  refine ⟨mul_nonneg (by norm_num) hE'.1,?_⟩
  intro n m q hK hn hd B policy R F i hGrid
  subst k
  dsimp only
  let W (j : Fin 3) := (R j).val.witness
  let x := dateLength (commonDates W)
  let y := dateLength (pairDates W)
  let xs := normalizedPrefix (commonDates W) i
  let ys := normalizedPrefix (pairDates W) i
  let stage : StageProfile (n*m) := checkedStageProfile B policy
  let plan := planOfRectangle B policy W F
  let a := stageBaseMass i
  let b := stageB i
  let V := stageFactor i
  let ρ := stageSurvival i
  let v := reducedStageDerivative B i
  let q₀ := checkedSlope B i
  let cap := (1+v)*x+v*y
  let c := conditions B (makeGrid n)
  intro hBox hI
  change B.has x y at hBox
  have hi := clean_of_not_mem_overlapDates W hI
  have hTri : 0≤x ∧ 0≤y ∧ x+y≤1 :=
    SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hk
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [r])
  have ha : 0≤a := mul_nonneg hr0 (Real.exp_pos _).le
  have hb := stage_breakpoint_bounds i
  have hRates := checked_stage_rates_real B policy hn hd i hGrid hBox hTri.1 hTri.2.1 hTri.2.2
  change 0≤v ∧ v≤scaled c.v ∧ 0≤q₀ ∧ q₀≤ρ*b*a ∧
    q₀*cap≤ρ*b^2*(3-2*b)-stageNominal i ∧
    stage.commonRate i=3*(1+v)*q₀ ∧ stage.pairRate i=2*v*q₀ at hRates
  have hDerivative := conditions_room_sound B (makeGrid n) hBox hTri.1 hTri.2.1 hTri.2.2
  have hV : v ≤ 1-r*Real.exp (x+y) := by
    refine hRates.2.1.trans ?_
    have hh := hDerivative.2.1
    rw [show x+y-1 = -1+(x+y) by ring,Real.exp_add] at hh
    exact hh
  have hv' : v ≤ 1-r := hV.trans (sub_le_sub_left (le_mul_of_one_le_right hr0
    (Real.one_le_exp_iff.mpr (add_nonneg hTri.1 hTri.2.1))) 1)
  have hYS := sum_record_pair_prefix W i
  change (∑ j, recordPairPrefix W j i)=ys at hYS
  have hNom := stageNominal_eq_rebate hn hd hGrid i hb.1 hb.2
  have hRebate (j : Fin 3) :
      stageNominal i-stage.miss i*(Real.exp (x+recordPairLength W j)-1)+
        q₀*((1+v)*xs+v*(ys-recordPairPrefix W j i))+
        r^3*b*(((selectorSection plan.triples j (rivals j).1 (rivals j).2 i).card:ℝ)/((n*m:ℕ):ℝ)^2)-e (n*m) ≤
      (effectiveRebate i (W j i) ((plan.selected R j).piece i):ℝ) := by
    let r₁ := W (rivals j).1
    let r₂ := W (rivals j).2
    let Q := selectorSection plan.triples j (rivals j).1 (rivals j).2 i
    let d := stage.miss i
    let X := ((Q.card:ℝ)/((n*m:ℕ):ℝ)^2)
    have hr₁ : r₁ i ≠ W j i := fun h => ((by decide : ∀ j : Fin 3, (rivals j).1≠j) j) (hi h)
    have hr₂ : r₂ i ≠ W j i := fun h => ((by decide : ∀ j : Fin 3, (rivals j).2≠j) j) (hi h)
    have hPiece := selectedPiece_eq_offeredPiece (plan.selected R j) (clean_offer B policy R F i j hI)
    change (plan.selected R j).piece i=offeredPiece (R j).val i (.twoDates r₁ r₂ Q) at hPiece
    have hClean (p : Fin (n*m) × Fin (n*m)) (hp : p∈Q) :
        (Function.Injective fun l : Fin 3 => (![W j,r₁,r₂] l) p.1) ∧
        (Function.Injective fun l : Fin 3 => (![W j,r₁,r₂] l) p.2) := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
      have ht' := (mem_filter.mp ht).1
      rw [planOfRectangle_triples] at ht'
      by_cases hNear : c.near
      · have hF : t ∈ ThreeDateCertificate.chosenDates (overlapDates W) := by
          simpa only [c,hNear,ite_true] using ht'
        let rot : Fin 3 → Fin 3 := ![j,(rivals j).1,(rivals j).2]
        have hRot : Function.Injective rot := (by decide : ∀ j : Fin 3,
          Function.Injective (![j,(rivals j).1,(rivals j).2] : Fin 3 → Fin 3)) j
        have hVec : (![W j,r₁,r₂] : Fin 3 → Construction.Path (n*m) q) = W ∘ rot := by
          funext l; fin_cases l <;> rfl
        rw [hVec]
        exact ⟨(chosenDates_clean_paths W hF _).comp hRot,(chosenDates_clean_paths W hF _).comp hRot⟩
      · have hNo : ¬(conditions B (makeGrid n)).near := hNear
        rw [if_neg hNo] at ht'
        exact (notMem_empty t ht').elim
    have hProfile := actual_two_rival_profile W j i
    let σ := overlapLength r₁ r₂ univ
    let l₁ := overlapLength (W j) r₁ (Iio i)
    let l₂ := overlapLength (W j) r₂ (Iio i)
    let ell := (1+v)*xs+v*(l₁+l₂-2*xs)
    change 0≤xs ∧ xs≤x ∧ x≤σ ∧ σ≤x+y ∧ σ+l₂-xs≤x+y ∧
      l₁+l₂-2*xs=ys-recordPairPrefix W j i ∧ ys-recordPairPrefix W j i≤y at hProfile
    obtain ⟨hx₀,hx',hσ,hσ',hBound,hPast,hPast'⟩ := hProfile
    have hCap : ell≤cap := by
      unfold ell cap
      nlinarith only [mul_le_mul_of_nonneg_left hx' (show 0≤1+v by linarith only [hRates.1]),
        mul_le_mul_of_nonneg_left (hPast.trans_le hPast') hRates.1]
    have hStart := checked_stage_miss_sound B policy hn hd i hGrid hBox hTri.1 hTri.2.1 hTri.2.2
      ⟨hTri.1.trans hσ,hσ'⟩
    rw [hNom] at hStart
    have hSection : Q=∅ ∨ a*(2-r*Real.exp σ)+a*ell+X*(r^2*Real.exp (-((i.val:ℝ)/((n*m:ℕ):ℝ))))≤b*(2-b) := by
      by_cases hNear : c.near
      · right
        have hh := near_rectangle B (makeGrid n) hBox hNear
        have hQ : Q = selectorSection (ThreeDateCertificate.chosenDates (overlapDates W))
            j (rivals j).1 (rivals j).2 i := by
          unfold Q
          rw [planOfRectangle_triples,if_pos (show (conditions B (makeGrid n)).near=true from hNear)]
        have hArea := ThreeDateCertificate.selected_section_density_le hk (overlapDates W)
          j (rivals j).1 (rivals j).2 i
        rw [← hQ] at hArea
        have hBranch : if Schedule.early i then a≤r else a≤r*Real.exp (-(5/16)) := by
          unfold a stageBaseMass
          split_ifs with he
          · exact mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
          · have hI := (physical_time_in_bin i).1
            have hn' : 0<n := Nat.pos_of_mul_pos_right hk
            have hnR : (0:ℝ)<n := by exact_mod_cast hn'
            have hx0 : 5*n≤16*(dateBin i).val := le_of_not_gt (fun h => he ((aligned_early_iff hn i).2 h))
            have hx1 : (5/16:ℝ) ≤ ((dateBin i).val:ℝ)/n := by
              apply (le_div_iff₀ hnR).2
              have hu : (5:ℝ)*n ≤ 16*((dateBin i).val:ℝ) := by exact_mod_cast hx0
              linarith only [hu]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hx1.trans hI))) hr0
        have hRoom := near_selector_stage_room (decide (Schedule.early i)) ha
          (by simpa using hBranch) hTri.1 hTri.2.1 hh.1 hσ hx' hPast' ⟨hRates.1,hv'⟩
          (by simpa [X] using hArea)
        have hArea₀ : 0≤X := by unfold X; positivity
        have hExp := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ)≤1/10)
        have hStretch := mul_le_mul_of_nonneg_left hExp (mul_nonneg (mul_nonneg ha hr0) hArea₀)
        dsimp only at hRoom
        have hpBound : a*(2-r*Real.exp σ)+a*ell+X*(r^2*Real.exp (-((i.val:ℝ)/((n*m:ℕ):ℝ)))) ≤
            a*(2-r*Real.exp σ+(1+v)*xs+v*(ys-recordPairPrefix W j i)+r*Real.exp (1/10)*X) := by
          unfold ell
          rw [hPast]
          have he : r^2*Real.exp (-((i.val:ℝ)/((n*m:ℕ):ℝ)))=a*r := by unfold a stageBaseMass; ring
          rw [he]
          nlinarith only [hStretch]
        refine hpBound.trans ?_
        change a*(2-r*Real.exp σ+(1+v)*xs+v*(ys-recordPairPrefix W j i)+r*Real.exp (1/10)*X) ≤
          (V*a)*(2-(V*a))
        simpa only [V,stageFactor,decide_eq_true_eq,Nat.cast_mul,X] using hRoom
      · left
        unfold Q
        rw [planOfRectangle_triples,if_neg (show ¬(conditions B (makeGrid n)).near from hNear)]
        rfl
    rw [hPiece]
    have hLocal := hE'.2 q (R j).val r₁ r₂ i Q hr₁ hr₂ hClean v (x+y) q₀ cap d
    have hXS' : commonLength (R j).val.witness r₁ r₂ (Iio i)=xs := common_length_eq_prefix W j i
    dsimp only at hLocal
    rw [hXS',stageFactor_eq_checker i] at hLocal
    have hR := hLocal hBound hRates.1 hV hCap ⟨hRates.2.2.1,hRates.2.2.2.1⟩
      (by
        change q₀*cap≤ρ*(b^2*(3-2*b))-ρ*cappedRebate b (a*(2-r))
        rw [← hNom]
        nlinarith only [hRates.2.2.2.2.1]) hStart hSection
    change ρ*cappedRebate b (a*(2-r))-d*(Real.exp σ-1)+q₀*ell+
      ρ*b*(X*(r^2*Real.exp (-((i.val:ℝ)/((n*m:ℕ):ℝ)))))-e (n*m) ≤ _ at hR
    have hSigma : σ=x+recordPairLength W j := pair_length_eq_partition W j
    rw [← hNom,hSigma] at hR
    have hExtra : ρ*b*(X*(r^2*Real.exp (-((i.val:ℝ)/((n*m:ℕ):ℝ))))) = r^3*b*X := by
      have hA := stageSurvival_mul_base i
      unfold stageBaseMass at hA
      change ρ*(r*Real.exp (-((i.val:ℝ)/((n*m:ℕ):ℝ))))=r^2 at hA
      nlinarith only [congrArg (fun w : ℝ => w*b*X*r) hA]
    rw [hExtra] at hR
    unfold ell at hR
    rw [hPast] at hR
    exact hR
  have hSum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => hRebate j)
  have hOverlapSum : (∑ j, ((1+v)*xs+v*(ys-recordPairPrefix W j i))) =
      3*(1+v)*xs+2*v*ys := by
    simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,hYS]
    ring
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,hOverlapSum] at hSum
  change 3*stageNominal i-stage.miss i*(∑ j : Fin 3,(Real.exp (x+recordPairLength W j)-1))+
    stage.commonRate i*xs+stage.pairRate i*ys+cleanStageBonus plan i-3*e (n*m) ≤ _
  rw [hRates.2.2.2.2.2.1,hRates.2.2.2.2.2.2]
  unfold cleanStageBonus CoverPlan.stageRebate
  rw [Rat.cast_sum]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,←mul_sum]
  dsimp only [b] at hSum
  nlinarith only [hSum]

end SubadditiveProphet.Refined.ThreeRecords
