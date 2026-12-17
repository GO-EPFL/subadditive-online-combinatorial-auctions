import SubadditiveProphet.Refined.ThreeReturnRates
import SubadditiveProphet.Refined.ThreeFiniteLossLedger
import SubadditiveProphet.Refined.ThreeOverlapProfile

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction
open scoped BigOperators

variable {k q : ℕ}

namespace CoverPlan

noncomputable def smoothGroupPrice (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (g : SharedKind) : ℝ :=
  dateLength (plan.datesFor W g)*plan.smoothGroupFee W g

private theorem smoothFeeAt_decomposition (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (i : Fin k) :
    plan.smoothFeeAt W i =
      (if i∈plan.datesFor W .all then plan.smoothGroupFee W .all else 0) +
      (∑ s : Fin 3, (if i∈plan.datesFor W (.unanimousPair s) then plan.smoothGroupFee W (.unanimousPair s) else 0)) +
      (∑ s : Fin 3, (if i∈plan.datesFor W (.mixedPair s) then plan.smoothGroupFee W (.mixedPair s) else 0)) := by
  classical
  cases hK : plan.sharedKind (dateShape W i) with
  | none => simp [smoothFeeAt,datesFor,hK]
  | some g =>
    cases g with
    | all => simp [smoothFeeAt,datesFor,hK]
    | unanimousPair j => simp [smoothFeeAt,datesFor,hK,sum_ite_eq]
    | mixedPair j => simp [smoothFeeAt,datesFor,hK,sum_ite_eq]

theorem normalized_smoothFees (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) :
    normalizedDateSum univ (plan.smoothFeeAt W) =
      plan.smoothGroupPrice W .all + (∑ s : Fin 3, plan.smoothGroupPrice W (.unanimousPair s)) +
        (∑ s : Fin 3, plan.smoothGroupPrice W (.mixedPair s)) := by
  classical
  rw [funext (plan.smoothFeeAt_decomposition W)]
  simp_rw [normalizedDateSum_add,normalizedDateSum_exchange]
  have h (g : SharedKind) :
      normalizedDateSum univ (fun i => if i∈plan.datesFor W g then plan.smoothGroupFee W g else 0) =
        plan.smoothGroupPrice W g := by
    unfold normalizedDateSum smoothGroupPrice dateLength
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    ring
  simp_rw [h]

private theorem finite_group_price_compare (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (hk : 0<k) {e : ℝ} (he : 0≤e)
    (hFee : ∀ g, |(plan.groupFee W g:ℝ)-plan.smoothGroupFee W g|≤e) :
    (plan.groupPrice W .all:ℝ)+(∑ s : Fin 3, (plan.groupPrice W (.unanimousPair s):ℝ))+
      (∑ s : Fin 3, (plan.groupPrice W (.mixedPair s):ℝ)) ≤
      normalizedDateSum univ (plan.smoothFeeAt W)+7*e := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hOne (g : SharedKind) : (plan.groupPrice W g:ℝ) ≤ plan.smoothGroupPrice W g+e := by
    let a := dateLength (plan.datesFor W g)
    have ha : 0≤a ∧ a≤1 := by
      unfold a dateLength
      have hc : (plan.datesFor W g).card ≤ k := by
        simpa using card_le_univ (plan.datesFor W g)
      exact ⟨by positivity,(div_le_one hkR).mpr (by exact_mod_cast hc)⟩
    have hDiff := (abs_le.mp (hFee g)).2
    have hScaled := mul_le_mul_of_nonneg_left hDiff ha.1
    have hPaid := mul_le_of_le_one_left he ha.2
    unfold groupPrice smoothGroupPrice
    push_cast
    rw [mul_one_div]
    change a*(plan.groupFee W g:ℝ) ≤ a*plan.smoothGroupFee W g+e
    nlinarith only [hScaled,hPaid]
  have hA := hOne .all
  have hU := sum_le_sum (s := (univ : Finset (Fin 3))) (fun s _ => hOne (.unanimousPair s))
  have hM := sum_le_sum (s := (univ : Finset (Fin 3))) (fun s _ => hOne (.mixedPair s))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hU hM
  rw [normalized_smoothFees]
  linarith only [hA,hU,hM]

/-- The absolute finite cover estimate after substituting any pointwise
real stage ledger. The remaining error is uniform in dates and paths. -/
theorem uniform_price_of_stage_ledger :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q) (plan : CoverPlan k)
        (stage : StageProfile k) (bonus : Fin k → ℝ) (slotError : ℝ),
        SubadditiveProphet.Schedule.r k ≤ 3/8 →
        (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover) →
        let W (j : Fin 3) := (R j).val.witness
        (∀ s i, i∈plan.eligible → Function.Injective (fun l => rotatedPaths W s l i)) →
        (∀ i, 3*stage.nominal i-stageDeficit (SubadditiveProphet.Budgets.ThreeInventory.commonDates W)
            (singletonDates W) stage i+bonus i-slotError ≤
          (plan.stageRebate R i:ℝ)-plan.smoothFeeAt W i) →
        3*((Schedule.openingOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ))+
          exponentialJointHit univ W+
          3*normalizedDateSum univ stage.nominal-
          normalizedDateSum univ (stageDeficit (SubadditiveProphet.Budgets.ThreeInventory.commonDates W)
            (singletonDates W) stage)+normalizedDateSum univ bonus-
          (inventoryMass (soleTripleGoods W plan.triples):ℝ)-slotError-e k ≤
          ((∑ j : Fin 3, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q):ℚ):ℝ) := by
  classical
  obtain ⟨ef,hef,hFee⟩ := uniform_group_fees
  obtain ⟨ej,hej,hJoint⟩ := uniform_jointHit_and_near_limit (ι := Fin 3) 3
  let δ (k : ℕ) := 1/(k:ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  let e (k : ℕ) := 7*ef k+|ej k|+144/(k:ℝ)+6/(k:ℝ)^2
  refine ⟨e,?_,?_⟩
  · have hh := (((hef.const_mul (7:ℝ)).add hej.abs).add (hδ.const_mul (144:ℝ))).add
      ((hδ.pow 2).const_mul (6:ℝ))
    simpa [e,δ,div_eq_mul_inv,mul_pow] using hh
  filter_upwards [hFee,hJoint,eventually_ge_atTop 2] with k hFee' hJoint' hk
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  refine ⟨by unfold e; positivity [hFee'.1],?_⟩
  intro q R plan stage bonus slotError hr hCover
  dsimp only
  intro hClean hSlots
  let W (j : Fin 3) := (R j).val.witness
  let Def := stageDeficit (SubadditiveProphet.Budgets.ThreeInventory.commonDates W)
    (singletonDates W) stage
  have hPrice := (Rat.cast_le (K:=ℝ)).mpr (plan.finite_cover_of_group_fees R hk hr hCover hClean)
  push_cast at hPrice
  have hF := plan.finite_group_price_compare W (show 0<k by omega) hFee'.1 (hFee'.2 q plan W)
  have hj := (abs_le.mp ((hJoint' q (univ : Finset (Fin 3)) W (by simp) (by simp)).1)).1
  rw [jointHitGoods_eq_allHitGoods] at hj
  have hSum := div_le_div_of_nonneg_right (sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hSlots i)) hkR.le
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sub_div,add_div,mul_div_assoc,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  rw [show (k:ℝ)*(slotError/(k:ℝ))=slotError by
    rw [mul_comm (k:ℝ),div_mul_cancel₀ _ hkR.ne']] at hSum
  have hS : 3*normalizedDateSum univ stage.nominal-normalizedDateSum univ Def+
      normalizedDateSum univ bonus-slotError ≤
      (∑ i, (plan.stageRebate R i:ℝ)/(k:ℝ))-normalizedDateSum univ (plan.smoothFeeAt W) := by
    rw [← sum_div]
    exact hSum
  change _+exponentialJointHit univ W+3*normalizedDateSum univ stage.nominal-
    normalizedDateSum univ Def+normalizedDateSum univ bonus-
      (inventoryMass (soleTripleGoods W plan.triples):ℝ)-slotError-e k ≤ _
  unfold e
  push_cast
  dsimp only [W] at hF hj hS ⊢
  linarith only [hPrice,hF,hj,hS,le_abs_self (ej k)]

end CoverPlan
end SubadditiveProphet.Refined.ThreeRecords
