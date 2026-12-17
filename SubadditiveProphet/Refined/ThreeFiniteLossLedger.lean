import SubadditiveProphet.Refined.ThreeScalarAccounting
import SubadditiveProphet.Refined.ThreeGlobalVariance
import SubadditiveProphet.Refined.ThreeScalarBound
import SubadditiveProphet.Constants

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset
open scoped BigOperators

variable {k : ℕ}

noncomputable def normalizedDateSum (D : Finset (Fin k)) (f : Fin k → ℝ) : ℝ :=
  (∑ i ∈ D, f i)/k

noncomputable def normalizedPrefix (D : Finset (Fin k)) (i : Fin k) : ℝ :=
  (earlierCount D i:ℝ)/k

noncomputable def normalizedSuffix (f : Fin k → ℝ) (i : Fin k) : ℝ :=
  (∑ j ∈ (univ : Finset (Fin k)).filter (i < ·), f j)/k

noncomputable def dateLength (D : Finset (Fin k)) : ℝ := (D.card:ℝ)/k

theorem normalizedDateSum_prefix (D : Finset (Fin k)) (f : Fin k → ℝ) :
    normalizedDateSum univ (fun i => normalizedPrefix D i*f i) =
      normalizedDateSum D (normalizedSuffix f) := by
  unfold normalizedDateSum normalizedPrefix normalizedSuffix
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [sum_earlier_mul_eq_sum_later]

theorem normalizedDateSum_add (D : Finset (Fin k)) (f g : Fin k → ℝ) :
    normalizedDateSum D (fun i => f i+g i) = normalizedDateSum D f+normalizedDateSum D g := by
  simp [normalizedDateSum,sum_add_distrib,add_div]

theorem normalizedDateSum_mul (D : Finset (Fin k)) (a : ℝ) (f : Fin k → ℝ) :
    normalizedDateSum D (fun i => a*f i) = a*normalizedDateSum D f := by
  rw [normalizedDateSum,←mul_sum,mul_div_assoc,normalizedDateSum]

theorem normalizedDateSum_pair_union (P : Fin 3 → Finset (Fin k))
    (hP : ∀ a b, a ≠ b → Disjoint (P a) (P b)) (f : Fin k → ℝ) :
    normalizedDateSum ((univ : Finset (Fin 3)).biUnion P) f =
      ∑ s, normalizedDateSum (P s) f := by
  unfold normalizedDateSum
  rw [sum_biUnion (fun a _ b _ hab => hP a b hab),sum_div]

/-- Fubini moves all available prefix credits to their own coincidence
dates. The omitted credits cost a signed unanimous term, a cross term, and
the three within-pair second moments. -/
theorem finite_prefix_omission_bound (hk : 0 < k)
    (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k))
    (hDisjoint : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hEP : Disjoint E ((univ : Finset (Fin 3)).biUnion P))
    (w p commonSlope : Fin k → ℝ) (wmax pmax : ℝ)
    (hw : ∀ i ∈ E, w i-commonSlope i ≤ wmax) (hp : ∀ i : Fin k, p i ≤ pmax) (hpMax : 0 ≤ pmax) :
    let A := (univ : Finset (Fin 3)).biUnion P
    let x := dateLength E
    let y := dateLength A
    normalizedDateSum E (fun i =>
        (w i-commonSlope i)*normalizedPrefix E i+p i*normalizedPrefix A i) +
      (∑ s, normalizedDateSum (P s) (fun i => p i*(normalizedPrefix E i+normalizedPrefix (P s) i))) ≤
      wmax*x^2/2 + |wmax| *x/(2*(k:ℝ)) + pmax*x*y +
        pmax*(∑ s, (dateLength (P s))^2)/2 := by
  let A := (univ : Finset (Fin 3)).biUnion P
  let x := dateLength E
  let y := dateLength A
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hNorm (D T : Finset (Fin k)) (f : Fin k → ℝ) :
      normalizedDateSum D (fun i => f i*normalizedPrefix T i) =
        (∑ i ∈ D, (earlierCount T i:ℝ)*f i)/(k:ℝ)^2 := by
    unfold normalizedDateSum normalizedPrefix
    simp_rw [mul_comm (f _),div_mul_eq_mul_div]
    rw [← sum_div,div_div,pow_two]
  have hCommon : normalizedDateSum E (fun i => (w i-commonSlope i)*normalizedPrefix E i) ≤
      wmax*x^2/2+|wmax| *x/(2*(k:ℝ)) := by
    rw [hNorm]
    exact normalized_self_earlier_bound E (fun i => w i-commonSlope i) wmax k hkR hw
  have hCross : normalizedDateSum E (fun i => p i*normalizedPrefix A i) +
      normalizedDateSum A (fun i => p i*normalizedPrefix E i) ≤ pmax*x*y := by
    rw [hNorm,hNorm,← add_div]
    exact normalized_cross_earlier_bound E A p pmax k hEP hkR (fun i _ => hp i) (fun i _ => hp i)
  have hPair (s : Fin 3) :
      normalizedDateSum (P s) (fun i => p i*normalizedPrefix (P s) i) ≤
        pmax*(dateLength (P s))^2/2 := by
    rw [hNorm]
    exact normalized_pair_earlier_bound (P s) p pmax k hpMax hkR (fun i _ => hp i)
  have hPairSum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun s _ => hPair s)
  rw [← sum_div,← mul_sum] at hPairSum
  have hOther := normalizedDateSum_pair_union P hDisjoint (fun i => p i*normalizedPrefix E i)
  dsimp only
  simp_rw [mul_add,normalizedDateSum_add,sum_add_distrib]
  rw [← hOther]
  linarith only [hCommon,hCross,hPairSum]


private theorem pair_recovery_linear (x : ℝ) (y : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i, (Real.exp (x+y i)-1))-(Real.exp (x+y j)-1) ≥
      2*(Real.exp x-1)+Real.exp x*((∑ i, y i)-y j) := by
  let f (i : Fin 3) := Real.exp x*Real.exp (y i)-1
  have h (i : Fin 3) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y i)) (Real.exp_pos x).le
  simp only [Fin.sum_univ_three,Real.exp_add]
  change f 0+f 1+f 2-f j ≥ _
  fin_cases j
  · change f 0+f 1+f 2-f 0 ≥ 2*(Real.exp x-1)+Real.exp x*(y 0+y 1+y 2-y 0)
    unfold f
    nlinarith only [h 1,h 2]
  · change f 0+f 1+f 2-f 1 ≥ 2*(Real.exp x-1)+Real.exp x*(y 0+y 1+y 2-y 1)
    unfold f
    nlinarith only [h 0,h 2]
  · change f 0+f 1+f 2-f 2 ≥ 2*(Real.exp x-1)+Real.exp x*(y 0+y 1+y 2-y 2)
    unfold f
    nlinarith only [h 0,h 1]

/-- Combine the finite prefix omissions and pair-only recovery into the
two date-integral loss used by the scalar rectangles. The input rebate
ledger uses the exact three per-rival overlap deficits before Jensen. -/
theorem finite_stage_loss_algebra (hk : 0 < k) (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k))
    (hDisjoint : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hEP : Disjoint E ((univ : Finset (Fin 3)).biUnion P))
    (w p commonSlope d nominal delta commonCredit pairCredit : Fin k → ℝ)
    (wmax pmax dmax joint : ℝ)
    (hw : ∀ i ∈ E, w i-commonSlope i ≤ wmax) (hp : ∀ i : Fin k, p i ≤ pmax)
    (hpMax : 0 ≤ pmax) (hD : ∀ i, 0 ≤ d i ∧ d i ≤ dmax)
    (hRes : 0 < r^2-normalizedDateSum univ d-pmax) :
    let A := (univ : Finset (Fin 3)).biUnion P
    let x := dateLength E
    let y := dateLength A
    let dStar := r^2-normalizedDateSum univ d
    let expLoss := ∑ s : Fin 3, (Real.exp (x+dateLength (P s))-1)
    let S := 3*(Real.exp (x+y/3)-1)
    let ζ := max 0 ((2-dmax/(dStar-pmax))/3)
    let L_E (i : Fin k) := 3*nominal i-S*d i-normalizedSuffix w i-commonCredit i
    let L_P (i : Fin k) := 2*delta i-normalizedSuffix p i-2*d i*(Real.exp x-1)-
      ζ*Real.exp x*y*d i-pairCredit i
    let mixedRecovery := ∑ s : Fin 3,
      (expLoss-(Real.exp (x+dateLength (P s))-1))*normalizedDateSum (P s) d
    let prefixOmission := normalizedDateSum E (fun i =>
        (w i-commonSlope i)*normalizedPrefix E i+p i*normalizedPrefix A i) +
      (∑ s, normalizedDateSum (P s) (fun i => p i*(normalizedPrefix E i+normalizedPrefix (P s) i)))
    (-(dStar+normalizedDateSum E d)*expLoss+
      normalizedDateSum E (fun i => 3*nominal i-normalizedSuffix w i-commonCredit i)+
      normalizedDateSum A (fun i => 2*delta i-normalizedSuffix p i-pairCredit i)-
      mixedRecovery+prefixOmission+joint) ≤
      -dStar*S+normalizedDateSum E L_E+normalizedDateSum A L_P+
        wmax*x^2/2+pmax*(x*y+y^2/6)+joint+|wmax| *x/(2*(k:ℝ)) := by
  let A := (univ : Finset (Fin 3)).biUnion P
  let x := dateLength E
  let y := dateLength A
  let yₛ (s : Fin 3) := dateLength (P s)
  let D (s : Fin 3) := normalizedDateSum (P s) d
  let dStar := r^2-normalizedDateSum univ d
  let E₀ := normalizedDateSum E d
  let Φ := ∑ s : Fin 3, (Real.exp (x+yₛ s)-1)
  let S := 3*(Real.exp (x+y/3)-1)
  let ζ := max 0 ((2-dmax/(dStar-pmax))/3)
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hx : 0 ≤ x := by unfold x dateLength; positivity
  have hyₛ (j : Fin 3) : 0 ≤ yₛ j := by unfold yₛ dateLength; positivity
  have hyEq : ∑ s, yₛ s=y := by
    unfold yₛ y dateLength A
    rw [← sum_div,← Nat.cast_sum,card_biUnion (fun a _ b _ hab => hDisjoint a b hab)]
  have hDEq : ∑ s, D s=normalizedDateSum A d := (normalizedDateSum_pair_union P hDisjoint d).symm
  have hD₀ (s : Fin 3) : 0 ≤ D s :=
    div_nonneg (sum_nonneg (fun i _ => (hD i).1)) hkR.le
  have hE₀ : 0 ≤ E₀ := div_nonneg (sum_nonneg (fun i _ => (hD i).1)) hkR.le
  have hDcap (s : Fin 3) : D s ≤ dmax*yₛ s := by
    unfold D normalizedDateSum yₛ dateLength
    rw [← mul_div_assoc,mul_comm dmax]
    refine div_le_div_of_nonneg_right ?_ hkR.le
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun i _ => (hD i).2)
  have hDcapSum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun s _ => hDcap s)
  rw [← mul_sum,hyEq] at hDcapSum
  have hRec := sum_le_sum (s := (univ : Finset (Fin 3))) (fun s _ =>
    mul_le_mul_of_nonneg_right (pair_recovery_linear x yₛ s) (hD₀ s))
  simp_rw [hyEq,add_mul] at hRec
  rw [sum_add_distrib,← mul_sum,hDEq] at hRec
  simp only [Fin.sum_univ_three] at hyEq hDEq hDcapSum
  have hVariance := exponential_and_pair_saving hx (hyₛ 0) (hyₛ 1) (hyₛ 2)
    (hD₀ 0) (hD₀ 1) (hD₀ 2) hE₀ hpMax (show 0 < dStar-pmax from hRes)
    (show D 0+D 1+D 2 ≤ dmax*(yₛ 0+yₛ 1+yₛ 2) by rwa [hyEq])
  dsimp only at hVariance
  rw [hyEq,hDEq] at hVariance
  have hSquare := pair_second_moment (yₛ 0) (yₛ 1) (yₛ 2)
  rw [hyEq] at hSquare
  have hOmit := finite_prefix_omission_bound hk E P hDisjoint hEP w p commonSlope wmax pmax hw hp hpMax
  change _ ≤ wmax*x^2/2+|wmax| *x/(2*(k:ℝ))+pmax*x*y+pmax*(∑ s, (yₛ s)^2)/2 at hOmit
  simp only [Fin.sum_univ_three] at hOmit
  have hY : normalizedDateSum A (fun i => 2*delta i-normalizedSuffix p i-2*d i*(Real.exp x-1)-
      ζ*Real.exp x*y*d i-pairCredit i) =
      normalizedDateSum A (fun i => 2*delta i-normalizedSuffix p i-pairCredit i) -
        2*(Real.exp x-1)*normalizedDateSum A d-ζ*Real.exp x*y*normalizedDateSum A d := by
    unfold normalizedDateSum
    simp only [sum_sub_distrib,sub_div,← mul_sum,mul_div_assoc]
    have hEq : (∑ i ∈ A, 2*d i*(Real.exp x-1)) =
        2*(Real.exp x-1)*(∑ i ∈ A, d i) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [hEq,mul_div_assoc]
    ring
  have hE : normalizedDateSum E (fun i => 3*nominal i-S*d i-normalizedSuffix w i-commonCredit i) =
      normalizedDateSum E (fun i => 3*nominal i-normalizedSuffix w i-commonCredit i)-S*E₀ := by
    unfold E₀ normalizedDateSum
    simp only [sum_sub_distrib,sub_div,← mul_sum,mul_div_assoc]
    ring
  have hΦ : Φ = (Real.exp (x+yₛ 0)-1)+(Real.exp (x+yₛ 1)-1)+(Real.exp (x+yₛ 2)-1) := by
    simp only [Φ,Fin.sum_univ_three]
  change -(dStar+E₀)*Φ+_+_-(∑ s : Fin 3, (Φ-(Real.exp (x+yₛ s)-1))*D s)+_+joint ≤
    -dStar*S+_+_+wmax*x^2/2+pmax*(x*y+y^2/6)+joint+|wmax| *x/(2*(k:ℝ))
  rw [hE,hY,hΦ]
  simp only [Fin.sum_univ_three] at hRec ⊢
  dsimp only [A,S,ζ] at hVariance hOmit hRec ⊢
  have hSquare' := congrArg (fun z : ℝ => pmax*z/2) hSquare
  nlinarith only [hVariance,hOmit,hRec,hSquare']


structure StageProfile (k : ℕ) where
  nominal : Fin k → ℝ
  delta : Fin k → ℝ
  miss : Fin k → ℝ
  commonRate : Fin k → ℝ
  pairRate : Fin k → ℝ
  commonSlope : Fin k → ℝ
  commonCredit : Fin k → ℝ
  pairCredit : Fin k → ℝ

/-- The lost rebate on one actual date, with the full two-rival miss
charge first entered and unnecessary terms then removed. -/
noncomputable def stageDeficit (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k))
    (stage : StageProfile k) (i : Fin k) : ℝ := by
  classical
  let A := (univ : Finset (Fin 3)).biUnion P
  let x := dateLength E
  let Φ := ∑ s : Fin 3, (Real.exp (x+dateLength (P s))-1)
  let xp := normalizedPrefix E i
  let yp := normalizedPrefix A i
  exact Φ*stage.miss i-stage.commonRate i*xp-stage.pairRate i*yp+
    (if i∈E then 3*stage.nominal i-Φ*stage.miss i-stage.commonCredit i+
      (stage.commonRate i-stage.commonSlope i)*xp+stage.pairRate i*yp else 0)+
    ∑ s : Fin 3, if i∈P s then 2*stage.delta i-stage.pairCredit i-
      (Φ-(Real.exp (x+dateLength (P s))-1))*stage.miss i+
      stage.pairRate i*(xp+normalizedPrefix (P s) i) else 0

private theorem normalizedDateSum_sub (D : Finset (Fin k)) (f g : Fin k → ℝ) :
    normalizedDateSum D (fun i => f i-g i) = normalizedDateSum D f-normalizedDateSum D g := by
  simp [normalizedDateSum,sum_sub_distrib,sub_div]

private theorem normalizedDateSum_indicator (D : Finset (Fin k)) (f : Fin k → ℝ) [DecidablePred (· ∈ D)] :
    normalizedDateSum univ (fun i => if i∈D then f i else 0) = normalizedDateSum D f := by
  rw [normalizedDateSum,←sum_filter,filter_mem_eq_of_subset (subset_univ D),normalizedDateSum]

theorem normalizedDateSum_exchange (D : Finset (Fin k)) (t : Fin k → Fin 3 → ℝ) :
    normalizedDateSum D (fun i => ∑ s, t i s) = ∑ s, normalizedDateSum D (fun i => t i s) := by
  unfold normalizedDateSum
  rw [sum_comm,sum_div]

private theorem normalizedDateSum_prefix_commuted (D : Finset (Fin k)) (f : Fin k → ℝ) :
    normalizedDateSum univ (fun i => f i*normalizedPrefix D i) =
      normalizedDateSum D (normalizedSuffix f) := by
  simpa only [mul_comm (f _)] using normalizedDateSum_prefix D f

/-- The per-date loss ledger agrees with the aggregate input to the
variance and prefix-accounting lemma. -/
theorem normalized_stageDeficit (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k))
    (hDisjoint : ∀ a b, a ≠ b → Disjoint (P a) (P b)) (stage : StageProfile k) :
    let A := (univ : Finset (Fin 3)).biUnion P
    let Φ := ∑ s : Fin 3, (Real.exp (dateLength E+dateLength (P s))-1)
    let mixedRecovery := ∑ s : Fin 3, (Φ-(Real.exp (dateLength E+dateLength (P s))-1))*
      normalizedDateSum (P s) stage.miss
    let prefixOmission := normalizedDateSum E (fun i =>
        (stage.commonRate i-stage.commonSlope i)*normalizedPrefix E i+
          stage.pairRate i*normalizedPrefix A i) +
      (∑ s, normalizedDateSum (P s) (fun i => stage.pairRate i*(normalizedPrefix E i+normalizedPrefix (P s) i)))
    normalizedDateSum univ (stageDeficit E P stage) =
      (normalizedDateSum univ stage.miss-normalizedDateSum E stage.miss)*Φ+
        normalizedDateSum E (fun i => 3*stage.nominal i-normalizedSuffix stage.commonRate i-stage.commonCredit i)+
        normalizedDateSum A (fun i => 2*stage.delta i-normalizedSuffix stage.pairRate i-stage.pairCredit i)-
        mixedRecovery+prefixOmission := by
  classical
  unfold stageDeficit
  dsimp only
  have h₁ := normalizedDateSum_pair_union P hDisjoint (fun i => stage.delta i)
  have h₂ := normalizedDateSum_pair_union P hDisjoint (fun i => stage.pairCredit i)
  simp only [normalizedDateSum_add,normalizedDateSum_sub,normalizedDateSum_mul,
    normalizedDateSum_indicator,normalizedDateSum_prefix_commuted,normalizedDateSum_exchange,
    sum_add_distrib,sum_sub_distrib,← mul_sum,← h₁,← h₂]
  ring


theorem stageDeficit_distinct (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k)) (stage : StageProfile k)
    {i : Fin k} (hi : i ∉ E) (hPair : ∀ s, i ∉ P s) :
    let A := (univ : Finset (Fin 3)).biUnion P
    let Φ := ∑ s : Fin 3, (Real.exp (dateLength E+dateLength (P s))-1)
    stageDeficit E P stage i = Φ*stage.miss i-stage.commonRate i*normalizedPrefix E i-
      stage.pairRate i*normalizedPrefix A i := by
  unfold stageDeficit
  simp only [if_neg hi,if_neg (hPair _),sum_const_zero,add_zero]

theorem stageDeficit_common (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k)) (stage : StageProfile k)
    {i : Fin k} (hi : i ∈ E) (hPair : ∀ s, i ∉ P s) :
    stageDeficit E P stage i =
      3*stage.nominal i-stage.commonCredit i-stage.commonSlope i*normalizedPrefix E i := by
  unfold stageDeficit
  simp only [if_pos hi,if_neg (hPair _),sum_const_zero,add_zero]
  ring

theorem stageDeficit_pair (E : Finset (Fin k)) (P : Fin 3 → Finset (Fin k)) (stage : StageProfile k)
    {i : Fin k} {s : Fin 3} (hi : i ∉ E) (hs : i ∈ P s) (hPair : ∀ j, j ≠ s → i ∉ P j) :
    let A := (univ : Finset (Fin 3)).biUnion P
    let yₛ := dateLength (P s)
    stageDeficit E P stage i = 2*stage.delta i+
      (Real.exp (dateLength E+yₛ)-1)*stage.miss i-stage.pairCredit i-
      (stage.commonRate i-stage.pairRate i)*normalizedPrefix E i-
      stage.pairRate i*(normalizedPrefix A i-normalizedPrefix (P s) i) := by
  classical
  unfold stageDeficit
  simp only [if_neg hi,add_zero]
  rw [sum_eq_single s (fun j _ hj => if_neg (hPair j hj)) (fun hs => (hs (mem_univ s)).elim)]
  rw [if_pos hs]
  ring

end SubadditiveProphet.Refined.ThreeRecords
