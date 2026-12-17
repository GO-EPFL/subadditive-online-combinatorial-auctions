import SubadditiveProphet.Refined.ThreeActualOverlap
import SubadditiveProphet.Refined.ThreeStageRebate

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (rivals commonDates pairDates)
open scoped BigOperators

variable {k q : ℕ}

private theorem unanimous_shape (W : Fin 3 → Construction.Path k q) (i : Fin k)
    (h : ∀ j l, W j i=W l i) : dateShape W i = .unanimous h := by
  cases he : dateShape W i with
  | clean hc =>
    exact ((by decide : (0:Fin 3)≠1) (hc (h 0 1))).elim
  | paired s hp =>
    exact (hp.distinct (h s _)).elim
  | unanimous hs =>
    exact congrArg (fun hf : ∀ j l, W j i=W l i => DateShape.unanimous hf)
      (Subsingleton.elim hs h)

/-- The all-three unanimous policy earns its affine stage rebate on the
actual chosen menu pieces, with one uniform error. -/
theorem uniform_unanimous_all_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q) (plan : CoverPlan k) (i : Fin k),
        (let W (j : Fin 3) := (R j).val.witness; ∀ j l, W j i=W l i) →
        plan.common i = .all →
        let W (j : Fin 3) := (R j).val.witness
        let s : ℝ := i.val/(k:ℝ)
        let b := fourDateFactor (decide (Schedule.early i))*(r*Real.exp (-s))
        let ρ := r*Real.exp s
        let x := dateLength (commonDates W)
        let y := dateLength (pairDates W)
        let xs := normalizedPrefix (commonDates W) i
        let f := r^3*Real.exp (2*x+y)
        3*(b*(2-b))*min f (ρ*b)*Real.exp (-x-2*y/3)*(1+xs)-e k ≤
          (plan.stageRebate R i:ℝ) := by
  obtain ⟨em,hem,hMass⟩ := uniform_offered_shared_mass
  obtain ⟨er,her,hRebate⟩ := uniform_offer_rebate_comparison
  let e (k : ℕ) := 3*(em k+er k)
  refine ⟨e,by simpa [e] using (hem.add her).const_mul (3:ℝ),?_⟩
  filter_upwards [hMass,hRebate,eventually_ge_atTop 1] with k hMass' hRebate' hk
  refine ⟨by unfold e; positivity [hMass'.1,hRebate'.1],?_⟩
  intro q R plan i hShared hAction
  let W (j : Fin 3) := (R j).val.witness
  let s : ℝ := i.val/(k:ℝ)
  let V := fourDateFactor (decide (Schedule.early i))
  let b := V*(r*Real.exp (-s))
  let ρ := r*Real.exp s
  let x := dateLength (commonDates W)
  let y := dateLength (pairDates W)
  let xs := normalizedPrefix (commonDates W) i
  let ys := normalizedPrefix (pairDates W) i
  let f := r^3*Real.exp (2*x+y)
  let L := futureSharedLength W i
  let H := b*(2-b)
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hs : 0 ≤ s := by unfold s; positivity
  have hρ : 0 ≤ ρ := by unfold ρ r; positivity
  have hV : 0 ≤ V ∧ V ≤ 21/16 := by
    unfold V fourDateFactor
    split_ifs <;> norm_num [earlyFactor,window]
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 3/8 := by linarith only [r_coarse.2]
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    have ha := mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    have h := mul_le_mul hV.2 (ha.trans hr1) (mul_nonneg hr0 (Real.exp_pos _).le)
      (by norm_num : (0:ℝ) ≤ 21/16)
    exact ⟨mul_nonneg hV.1 (mul_nonneg hr0 (Real.exp_pos _).le),by unfold b; linarith only [h]⟩
  have hH : 0 ≤ H := mul_nonneg hb.1 (by linarith only [hb.2])
  have hShape := unanimous_shape W i hShared
  have hOne (j : Fin 3) :
      H*min (f*Real.exp (-L j)) (ρ*b)-(em k+er k) ≤
        (effectiveRebate i (W j i) ((plan.selected R j).piece i):ℝ) := by
    let p := Refined.RivalPiece.sameColumn (W (rivals j).1) (W (rivals j).2)
    let N := nominalSharedMass (W j) (W (rivals j).1) (W (rivals j).2) i
    have hp : (plan.selected R j).rival i = some p := by
      change plan.offer W i j (dateShape W i) = some p
      rw [hShape]
      simp only [CoverPlan.offer,hAction,p]
    have hP := selectedPiece_eq_offeredPiece (plan.selected R j) hp
    have hM := (abs_le.mp (hMass'.2 q (R j).val (W (rivals j).1) (W (rivals j).2) i
      (hShared _ _))).1
    have hm : N-em k ≤ (sliceMass i (W j i) (offeredPiece (R j).val i p):ℝ) := by
      change -em k ≤ (sliceMass i (W j i) (offeredPiece (R j).val i p):ℝ)-N at hM
      linarith only [hM]
    have hR := hRebate'.2 q (R j).val i p N (em k) hMass'.1 hm
    change ρ*cappedRebate b N-er k-em k ≤
      (effectiveRebate i (W j i) (offeredPiece (R j).val i p):ℝ) at hR
    have hClip := mul_le_mul_of_nonneg_left (clipped_rebate_lower (m := N) hb.1 hb.2) hρ
    have hClip' : H*min (ρ*N) (ρ*b) ≤ ρ*cappedRebate b N := by
      rw [← mul_min_of_nonneg _ _ hρ]
      unfold H
      linarith only [hClip,show b*(2-b)*(ρ*min N b)=ρ*(b*(2-b)*min N b) by ring]
    have hNom : ρ*N=f*Real.exp (-L j) := shared_nominal_mass_eq W i j
    rw [hNom] at hClip'
    rw [hP]
    linarith only [hR,hClip']
  have hSum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => hOne j)
  simp only [Fin.sum_univ_three] at hSum
  have hL := shared_future_profile W i
  change (∀ j, 0 ≤ L j) ∧ (∑ j, L j)=3*(x-xs)+2*(y-ys) at hL
  have hFuture := hL.2
  simp only [Fin.sum_univ_three] at hFuture
  have hYS : 0 ≤ ys := by unfold ys normalizedPrefix; positivity
  have hAffine := unanimous_affine_rebate hH
    (show 0 ≤ f by unfold f r; positivity) (mul_nonneg hρ hb.1)
    (hL.1 0) (hL.1 1) (hL.1 2) hYS hFuture
  change 3*H*min f (ρ*b)*Real.exp (-x-2*y/3)*(1+xs)-e k ≤ (plan.stageRebate R i:ℝ)
  rw [CoverPlan.stageRebate,Rat.cast_sum,Fin.sum_univ_three]
  unfold e
  linarith only [hSum,hAffine]


/-- The pair action earns its two member rebates and its clipped third
rebate on the actual menu. Its common fee is that of the selected pair. -/
theorem uniform_unanimous_pair_rebate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q) (plan : CoverPlan k) (i : Fin k)
        (j : Fin 3) (q₀ qE cap : ℝ),
        (let W (l : Fin 3) := (R l).val.witness; ∀ l m, W l i=W m i) →
        plan.common i = .pair j →
        let W (l : Fin 3) := (R l).val.witness
        let s : ℝ := i.val/(k:ℝ)
        let a := r*Real.exp (-s)
        let b := fourDateFactor (decide (Schedule.early i))*a
        let ρ := r*Real.exp s
        let x := dateLength (commonDates W)
        let y := dateLength (pairDates W)
        let xs := normalizedPrefix (commonDates W) i
        let yj := recordPairLength W j
        let X₀ := ρ*b*(2-b)*a
        yj ≤ y/3 → x≤cap → b≤a*(2-r) →
        0 ≤ q₀ ∧ q₀ ≤ ρ*b*a →
        q₀*cap ≤ ρ*(b^2*(3-2*b)-cappedRebate b (a*(2-r))) →
        (if Schedule.early i then qE ≤ X₀*((5/16)/max (5/16) x) else qE ≤ q₀) →
        2*X₀+2*qE*xs+
          b*(2-b)*min (r^3*Real.exp (x+y/3)) (ρ*b*Real.exp (-x))*(1+xs)-
          r^2*Real.exp (x+y/3)-e k ≤ (plan.stageRebate R i:ℝ)-r^2*Real.exp (x+yj) := by
  obtain ⟨em,hem,hMass⟩ := uniform_offered_shared_mass
  obtain ⟨er,her,hRebate⟩ := uniform_offer_rebate_comparison
  let e (k : ℕ) := 3*(em k+er k)
  refine ⟨e,by simpa [e] using (hem.add her).const_mul (3:ℝ),?_⟩
  filter_upwards [hMass,hRebate,eventually_ge_atTop 1] with k hMass' hRebate' hk
  refine ⟨by unfold e; positivity [hMass'.1,hRebate'.1],?_⟩
  intro q R plan i j q₀ qE cap hShared hAction
  dsimp only
  let W (l : Fin 3) := (R l).val.witness
  let s : ℝ := i.val/(k:ℝ)
  let a := r*Real.exp (-s)
  let V := fourDateFactor (decide (Schedule.early i))
  let b := V*a
  let ρ := r*Real.exp s
  let x := dateLength (commonDates W)
  let y := dateLength (pairDates W)
  let xs := normalizedPrefix (commonDates W) i
  let ys := normalizedPrefix (pairDates W) i
  let yj := recordPairLength W j
  let X₀ := ρ*b*(2-b)*a
  let H := b*(2-b)
  let f := r^3*Real.exp (2*x+y)
  intro hyj hCap hA hq hRoom hE
  change b≤a*(2-r) at hA
  change 0≤q₀ ∧ q₀≤ρ*b*a at hq
  change q₀*cap≤ρ*(b^2*(3-2*b)-cappedRebate b (a*(2-r))) at hRoom
  change (if Schedule.early i then qE ≤ X₀*((5/16)/max (5/16) x) else qE ≤ q₀) at hE
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hs : 0 ≤ s := by unfold s; positivity
  have hρ : 0 ≤ ρ := by unfold ρ r; positivity
  have hV : 0 ≤ V ∧ V ≤ 21/16 := by
    unfold V fourDateFactor
    split_ifs <;> norm_num [earlyFactor,window]
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 3/8 := by linarith only [r_coarse.2]
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    exact ⟨mul_nonneg hr0 (Real.exp_pos _).le,(mul_le_of_le_one_right hr0
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans (hr1.trans (by norm_num))⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    have hA' := mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    have h := mul_le_mul hV.2 (hA'.trans hr1) ha.1 (by norm_num : (0:ℝ) ≤ 21/16)
    exact ⟨mul_nonneg hV.1 ha.1,by unfold b; linarith only [h]⟩
  have hH : 0 ≤ H := mul_nonneg hb.1 (by linarith only [hb.2])
  have hShape := unanimous_shape W i hShared
  have hxs : 0 ≤ xs ∧ xs ≤ x := by
    refine ⟨by unfold xs normalizedPrefix; positivity,?_⟩
    change normalizedPrefix (commonDates W) i ≤ x
    rw [prefix_as_length]
    unfold x dateLength
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (inter_subset_right :
      Iio i ∩ commonDates W ⊆ commonDates W)) hkR.le
  have hx : x ≤ 1 := by
    unfold x dateLength
    exact (div_le_one hkR).mpr (by exact_mod_cast (card_le_univ (commonDates W)).trans_eq (by simp))
  have hMemberCredit : X₀+qE*xs ≤ ρ*cappedRebate b (a*Real.exp xs) := by
    by_cases hEarly : Schedule.early i
    · have hbEq : b=(21/16:ℝ)*a := by norm_num [b,V,fourDateFactor,hEarly,earlyFactor,window]
      have h := early_unanimous_member_rebate hρ ha.1 hxs.1 hxs.2 (by rw [←hbEq]; exact hb.2)
      rw [if_pos hEarly] at hE
      have hqE := mul_le_mul_of_nonneg_right hE hxs.1
      change X₀+qE*xs ≤ _
      unfold X₀ at hqE ⊢
      rw [hbEq] at hqE ⊢
      nlinarith only [h,hqE]
    · have hbEq : b=a := by simp [b,V,fourDateFactor,hEarly]
      rw [if_neg hEarly] at hE
      have hqE := mul_le_mul_of_nonneg_right hE hxs.1
      have h := late_unanimous_member_rebate hρ ha.1 ha.2 hxs hCap (by simpa only [hbEq] using hq)
        (by simpa only [hbEq] using hA) (by simpa only [hbEq] using hRoom)
      rw [hbEq]
      unfold X₀
      rw [hbEq]
      linarith only [h,hqE]
  have hOne (l : Fin 3) (hl : l ≠ j) :
      X₀+qE*xs-(em k+er k) ≤ (effectiveRebate i (W l i) ((plan.selected R l).piece i):ℝ) := by
    let other := W (mate j l)
    let planPiece := Refined.RivalPiece.sameColumn other other
    have hp : (plan.selected R l).rival i = some planPiece := by
      change plan.offer W i l (dateShape W i) = some planPiece
      rw [hShape]
      simp only [CoverPlan.offer,hAction,if_neg hl,planPiece,other]
    have hPiece := selectedPiece_eq_offeredPiece (plan.selected R l) hp
    have hMassFinite := (abs_le.mp (hMass'.2 q (R l).val other other i rfl)).1
    rw [nominalSharedMass_duplicate hk] at hMassFinite
    have hOverlap : overlapLength (W l) other (Iio i) = xs+recordPairPrefix W j i := by
      rcases mate_pair j l hl with ⟨hL,hM⟩ | ⟨hL,hM⟩
      · unfold other
        rw [hM,hL]
        exact pair_prefix_eq_partition W j i
      · unfold other
        rw [hM,hL]
        unfold overlapLength
        have hC : pairCoincidenceCount (W (rivals j).2) (W (rivals j).1) (Iio i) =
            pairCoincidenceCount (W (rivals j).1) (W (rivals j).2) (Iio i) := by
          unfold pairCoincidenceCount
          congr 1
          ext t
          simp [eq_comm]
        rw [hC]
        exact pair_prefix_eq_partition W j i
    change -em k ≤ (sliceMass i (W l i) (offeredPiece (R l).val i planPiece):ℝ)-
      a*Real.exp (overlapLength (W l) other (Iio i)) at hMassFinite
    rw [hOverlap] at hMassFinite
    have haM := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show xs≤xs+recordPairPrefix W j i from le_add_of_nonneg_right (by unfold recordPairPrefix normalizedPrefix; positivity))) ha.1
    have hM : a*Real.exp xs-em k ≤ (sliceMass i (W l i) (offeredPiece (R l).val i planPiece):ℝ) := by
      linarith only [hMassFinite,haM]
    have hR := hRebate'.2 q (R l).val i planPiece _ _ hMass'.1 hM
    change ρ*cappedRebate b (a*Real.exp xs)-er k-em k ≤
      (effectiveRebate i (W l i) (offeredPiece (R l).val i planPiece):ℝ) at hR
    rw [hPiece]
    linarith only [hR,hMemberCredit]
  have hThird :
      H*min (r^3*Real.exp (x+yj)*Real.exp xs) (ρ*b)-(em k+er k) ≤
        (effectiveRebate i (W j i) ((plan.selected R j).piece i):ℝ) := by
    let p := Refined.RivalPiece.sameColumn (W (rivals j).1) (W (rivals j).2)
    let N := nominalSharedMass (W j) (W (rivals j).1) (W (rivals j).2) i
    have hp : (plan.selected R j).rival i = some p := by
      change plan.offer W i j (dateShape W i) = some p
      rw [hShape]
      simp [CoverPlan.offer,hAction,p]
    have hPiece := selectedPiece_eq_offeredPiece (plan.selected R j) hp
    have hMassFinite := (abs_le.mp (hMass'.2 q (R j).val (W (rivals j).1) (W (rivals j).2) i
      (hShared _ _))).1
    have hm : N-em k ≤ (sliceMass i (W j i) (offeredPiece (R j).val i p):ℝ) := by
      change -em k ≤ (sliceMass i (W j i) (offeredPiece (R j).val i p):ℝ)-N at hMassFinite
      linarith only [hMassFinite]
    have hR := hRebate'.2 q (R j).val i p N (em k) hMass'.1 hm
    change ρ*cappedRebate b N-er k-em k ≤ (effectiveRebate i (W j i) (offeredPiece (R j).val i p):ℝ) at hR
    have hClip := mul_le_mul_of_nonneg_left (clipped_rebate_lower (m := N) hb.1 hb.2) hρ
    have hClip' : H*min (ρ*N) (ρ*b) ≤ ρ*cappedRebate b N := by
      rw [← mul_min_of_nonneg _ _ hρ]
      unfold H
      nlinarith only [hClip]
    have hPrefix : recordPairPrefix W j i ≤ ys := by
      unfold ys recordPairPrefix
      rw [prefix_as_length,prefix_as_length,dateLength,dateLength]
      have hSub : singletonDates W j ⊆ pairDates W := by
        intro d h
        rw [pairDates_eq_singletonDates]
        exact mem_biUnion.mpr ⟨j,mem_univ _,h⟩
      have hInt : Iio i ∩ singletonDates W j ⊆ Iio i ∩ pairDates W := fun d hd =>
        mem_inter.mpr ⟨(mem_inter.mp hd).1,hSub (mem_inter.mp hd).2⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hInt) hkR.le
    have hNom : r^3*Real.exp (x+yj)*Real.exp xs ≤ ρ*N := by
      have h := shared_nominal_mass_eq W i j
      change ρ*N=f*Real.exp (-futureSharedLength W i j) at h
      rw [h]
      unfold f
      calc
        _ = r^3*Real.exp (x+yj+xs) := by rw [mul_assoc,←Real.exp_add]
        _ ≤ r^3*Real.exp (2*x+y-futureSharedLength W i j) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0 _)
          apply Real.exp_le_exp.mpr
          unfold futureSharedLength
          change x+yj+xs ≤ 2*x+y-(x-xs+(y-yj)-(ys-recordPairPrefix W j i))
          linarith only [hPrefix]
        _ = _ := by rw [sub_eq_add_neg,Real.exp_add,mul_assoc]
    have hClipMin := mul_le_mul_of_nonneg_left (min_le_min hNom (le_refl (ρ*b))) hH
    rw [hPiece]
    linarith only [hR,hClip',hClipMin]
  have hRate : H*r*Real.exp xs ≤ 1 := by
    have hH' : H ≤ 1 := by unfold H; nlinarith only [sq_nonneg (1-b)]
    have hExp : r*Real.exp xs ≤ 1 := by unfold r; rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith only [hxs.2,hx])
    have h := mul_le_of_le_one_right hH hExp
    linarith only [h,hH']
  have hFee := pair_unanimous_singleton (y := x) (B := ρ*b) hH hr0 hyj hRate
  have hPrefix := mul_le_mul_of_nonneg_left
    (clipped_shared_prefix (show 0 ≤ r^3*Real.exp (x+y/3) by positivity [hr0])
      (mul_nonneg hρ hb.1) hxs.2) hH
  have hSplit : ∑ l, (effectiveRebate i (W l i) ((plan.selected R l).piece i):ℝ) =
      (effectiveRebate i (W j i) ((plan.selected R j).piece i):ℝ) +
      (effectiveRebate i (W (rivals j).1 i) ((plan.selected R (rivals j).1).piece i):ℝ) +
      (effectiveRebate i (W (rivals j).2 i) ((plan.selected R (rivals j).2).piece i):ℝ) := by
    simp only [Fin.sum_univ_three]
    let fee (j : Fin 3) : ℝ := effectiveRebate i (W j i) ((plan.selected R j).piece i)
    change fee 0+fee 1+fee 2=fee j+fee (rivals j).1+fee (rivals j).2
    fin_cases j
    · change _=fee 0+fee 1+fee 2; rfl
    · change _=fee 1+fee 0+fee 2; ring
    · change _=fee 2+fee 0+fee 1; ring
  have hLeft := hOne (rivals j).1 ((by decide : ∀ j : Fin 3, (rivals j).1≠j) j)
  have hRight := hOne (rivals j).2 ((by decide : ∀ j : Fin 3, (rivals j).2≠j) j)
  change 2*X₀+2*qE*xs+H*min (r^3*Real.exp (x+y/3)) (ρ*b*Real.exp (-x))*(1+xs)-
    r^2*Real.exp (x+y/3)-e k ≤ (plan.stageRebate R i:ℝ)-r^2*Real.exp (x+yj)
  unfold e CoverPlan.stageRebate
  rw [Rat.cast_sum,hSplit]
  nlinarith only [hLeft,hRight,hThird,hFee,hPrefix]

end SubadditiveProphet.Refined.ThreeRecords
