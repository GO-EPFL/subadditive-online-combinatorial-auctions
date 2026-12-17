import SubadditiveProphet.Refined.TwoSmallRates
import SubadditiveProphet.Refined.PairDeficitSum

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition IndependentTests
open Construction (sliceMass)
open SubadditiveProphet.Schedule (w)
noncomputable section
variable {k q : ℕ}

def complementaryStageMean (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i t : Fin k)
    (B : BulkHitTest i (twoPaths R j i)) (P : Finset (Construction.Path k q))
    (hP : ∀ j, twoPaths R j ∈ P) : ℚ :=
  let p : ℚ := 1/k
  let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
  let hW := model_label_mem R P hP
  forcedMean (by positivity : 0 ≤ p) hp' (StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i)
    {pathTest (twoPaths R j.rev) (hW j.rev) t} (fun bits => testIndicator B.accepts (modelOracle R j i P bits))

theorem complementaryStageMean_nonneg (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i t : Fin k)
    (B : BulkHitTest i (twoPaths R j i)) (P : Finset (Construction.Path k q))
    (hP : ∀ j, twoPaths R j ∈ P) : 0 ≤ complementaryStageMean R j i t B P hP :=
  (forcedMean_bounds _ _ _ _ _ (fun _ => testIndicator_bounds _ _)).1

def stageCovariance (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (j : Fin 2) (i : Fin k) (B : Finset (Good k q)) : ℚ :=
  let col := twoPaths R j i
  let E := (baselinePieces R S j).piece i
  sliceMass i col (B ∩ E)-sliceMass i col E*sliceMass i col B

def stageFundingError (k n : ℕ) : ℚ := (n:ℚ)^2/k+(n:ℚ)/k

theorem shortfall_means_eq (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i : Fin k)
    (d : BulkHitTest i (twoPaths R j i)) (P : Finset (Construction.Path k q))
    (hP : ∀ j, twoPaths R j ∈ P) (Q₀ : ℚ) :
    let hW := model_label_mem R P hP
    let I := StageMasks.deficit hW j i
    let M := StageMasks.prefixTests hW j i
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
    (∑ v : ↥I, (Q₀-forcedMean (by positivity : 0 ≤ p) hp' (M ∪ I) {v.val}
      (fun z => testIndicator d.accepts (modelOracle R j i P z)))) =
      ∑ t ∈ deficitRivalDates (twoPaths R) j i, (Q₀-complementaryStageMean R j i t d P hP) := by
  dsimp only
  let hW := model_label_mem R P hP
  let I := StageMasks.deficit hW j i
  let M := StageMasks.prefixTests hW j i ∪ I
  let p : ℚ := 1/k
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
  let F (v : Σ c, activeFiberLabels ∅ P c) :=
    Q₀-forcedMean hp hp' M {v} (fun z => testIndicator d.accepts (modelOracle R j i P z))
  change (∑ v : ↥I, F v.val) = _
  rw [Finset.univ_eq_attach I,Finset.sum_attach I F]
  unfold I StageMasks.deficit
  rw [sum_map]
  rfl

theorem row_loss_le_covariance (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i : Fin k)
    (S : Finset (Fin k)) (hS : i ∉ synchronousDates (twoPaths R)) (hk : 1 < k)
    (B : Finset (Good k q)) (d : BulkHitTest i (twoPaths R j i))
    (hB : ∀ x, x ∈ B ↔ x (twoPaths R j i) = i ∧ d.accepts (fun c a => x c = a))
    (P : Finset (Construction.Path k q)) (hd : d.paths ⊆ P) (hP : ∀ j, twoPaths R j ∈ P)
    (hI : (deficitRivalDates (twoPaths R) j i).Nonempty) :
    let W := twoPaths R
    let E := (baselinePieces R S j).piece i
    let col := W j i
    let D := deficitRivalDates W j i
    let hW := model_label_mem R P hP
    let M := StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
    let q0 := forcedMean (by positivity : 0 ≤ p) hp' M ∅
      (fun z => testIndicator d.accepts (modelOracle R j i P z))
    let loss := fun t => q0-complementaryStageMean R j i t d P hP
    (∀ t, 0 ≤ loss t) ∧
      sliceMass i col E*(∑ t ∈ D, loss t/(k:ℚ)) ≤ 2*(stageCovariance R S j i B+3*stageFundingError k P.card) := by
  classical
  dsimp only
  let W := twoPaths R
  let E := (baselinePieces R S j).piece i
  let col := W j i
  let D := deficitRivalDates W j i
  let hW := model_label_mem R P hP
  let I := StageMasks.deficit hW j i
  let M := StageMasks.prefixTests hW j i ∪ I
  let p : ℚ := 1/k
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
  let f := fun z => testIndicator d.accepts (modelOracle R j i P z)
  let q0 := forcedMean hp hp' M ∅ f
  let loss := fun t => q0-complementaryStageMean R j i t d P hP
  have hLoss (t : Fin k) : 0 ≤ loss t := by
    apply sub_nonneg.mpr
    unfold complementaryStageMean q0 forcedMean
    apply Law.expect_mono
    intro z
    exact modelBulk_antitone R j i P d (union_subset_union Subset.rfl (empty_subset _))
  refine ⟨hLoss,?_⟩
  have h := stage_deficit_paid R j i S hS B d hB P hd hP hI
  dsimp only at h
  rw [shortfall_means_eq R j i d P hP] at h
  change sliceMass i col E*((1-(1-p)^I.card)*((∑ t ∈ D, loss t)/(I.card:ℚ))) ≤
    stageCovariance R S j i B+3*stageFundingError k P.card at h
  have hCard : I.card = D.card := card_map _
  have hN : (I.card:ℚ)*p ≤ 1 := by
    have hD : D.card ≤ k := by simpa only [card_univ,Fintype.card_fin] using card_le_univ D
    rw [hCard]
    unfold p
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hD)
  have hp'' : p < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hk)
  have hI' : 0 < I.card := by rw [hCard]; exact card_pos.mpr hI
  have hSum : 0 ≤ ∑ t ∈ D, loss t := sum_nonneg (fun t _ => hLoss t)
  have he : 0 ≤ sliceMass i col E := by unfold sliceMass; positivity
  have hFinal := normalized_mean_loss_le hp hp'' I.card hI' hN he hSum h
  change sliceMass i col E*(∑ t ∈ D, loss t/(k:ℚ)) ≤ _
  rw [← sum_div,div_eq_mul_one_div, mul_comm (∑ t ∈ D, loss t)]
  exact hFinal

def stageShortfall (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i t : Fin k)
    (B : BulkHitTest i (twoPaths R j i)) (P : Finset (Construction.Path k q))
    (hP : ∀ j, twoPaths R j ∈ P) : ℚ :=
  max 0 (Schedule.breakpoint i-complementaryStageMean R j i t B P hP)

def stageGap (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (j : Fin 2) (i : Fin k) : ℚ :=
  let b := Schedule.breakpoint i
  b*(2-b)-sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i)

def stageAllowance (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (B : Finset (Good k q)) (n : ℕ) : ℚ :=
  stageCovariance R S j i B+3*stageFundingError k n+
    stageGap R S j i * max 0 (Schedule.breakpoint i-sliceMass i (twoPaths R j i) B)

theorem stage_gap_range (C : ComplementaryRegime k) (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (hS : i ∉ synchronousDates (twoPaths R)) :
    stageGap R S j i ∈ Set.Icc (6/100) 1 := by
  let b := Schedule.breakpoint i
  let e := sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i)
  have h₀ := small_stage_mass_upper C R S i j hX hS
  have hb := C.breakpoint i
  have hB : 0 ≤ b := by linarith only [hb.1]
  have hE : 0 ≤ e := by unfold e sliceMass; positivity
  have h := mul_nonneg hB (show 0 ≤ 483/1000-b by linarith only [hb.2])
  exact ⟨by change (6/100:ℚ) ≤ b*(2-b)-e; nlinarith only [h,h₀,hb.1],
    by change b*(2-b)-e ≤ 1; nlinarith only [sq_nonneg (1-b),hE]⟩

theorem small_overlap_deficit_nonempty (hk : 0 < k) (W : Fin 2 → Construction.Path k q)
    (i : Fin k) (j : Fin 2) (hX : 16*(synchronousDates W).card ≤ k) :
    (deficitRivalDates W j i).Nonempty := by
  have h := deficitDates_card_lower W j i
  apply card_pos.mp
  unfold Schedule.earlyCount at h
  omega

private theorem actual_shortfall_le {b w q0 qt η : ℚ} (hQ : w-η ≤ q0)
    (hη : 0 ≤ η) (hLoss : 0 ≤ q0-qt) : max 0 (b-qt) ≤ max 0 (b-w)+η+(q0-qt) := by
  have hShort : 0 ≤ max 0 (b-w) := le_max_left ..
  have h := (le_max_right 0 (b-w) : b-w ≤ max 0 (b-w))
  exact max_le (by linarith only [hη,hLoss,hShort]) (by linarith only [hQ,h])

private theorem rational_row_payment {α : Type} (D : Finset α) (weight loss d : α → ℚ)
    {k a cap H short η budget : ℚ} (hk : 0 < k) (ha : 0 ≤ a) (hs : 0 ≤ short+η)
    (hw : ∀ t ∈ D, weight t ∈ Set.Icc 0 cap) (hl : ∀ t ∈ D, 0 ≤ loss t)
    (hd : ∀ t ∈ D, d t ≤ short+η+loss t)
    (hSum : a*(∑ t ∈ D, weight t/k) ≤ H) (hErr : a*cap*(∑ t ∈ D, loss t/k) ≤ budget) :
    a*(∑ t ∈ D, weight t*d t/k) ≤ H*(short+η)+budget := by
  have hRow : (∑ t ∈ D, weight t*d t/k) ≤
      (∑ t ∈ D, weight t/k)*(short+η)+cap*(∑ t ∈ D, loss t/k) := by
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have h := mul_le_mul_of_nonneg_right (hw t ht).2 (div_nonneg (hl t ht) hk.le)
    calc
      _ ≤ weight t*(short+η+loss t)/k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hd t ht) (hw t ht).1) hk.le
      _ = weight t/k*(short+η)+weight t*(loss t/k) := by ring
      _ ≤ _ := add_le_add_right h _
  have hS := mul_le_mul_of_nonneg_right hSum hs
  nlinarith only [mul_le_mul_of_nonneg_left hRow ha,hS,hErr]

private theorem row_numeric_factors (C : ComplementaryRegime k)
    (hAvg : averageEarlyBreakpoint k+averageLateBreakpoint k ≤ 2/5)
    (D : Finset (Fin k)) {e gap : ℚ} (he : 135/1000 ≤ e) (hg : 6/100 ≤ gap) :
    let r := SubadditiveProphet.Schedule.r k
    r^2*(∑ t ∈ D, Schedule.breakpoint t/(k:ℚ)) ≤ gap ∧ r^2*(483/1000) ≤ e/2 := by
  let r := SubadditiveProphet.Schedule.r k
  have hAvg' : (∑ t : Fin k, Schedule.breakpoint t/(k:ℚ)) ≤ 2/5 := by
    unfold averageEarlyBreakpoint averageLateBreakpoint at hAvg
    rw [add_comm,Finset.sum_sdiff (subset_univ _)] at hAvg
    exact hAvg
  have hD := (sum_le_sum_of_subset_of_nonneg (s := D) (t := univ)
    (f := fun t : Fin k => Schedule.breakpoint t/(k:ℚ)) (subset_univ D)
    (fun t _ _ => div_nonneg ((show (0:ℚ) ≤ 135/1000 by norm_num).trans (C.breakpoint t).1) (by positivity))).trans hAvg'
  have hr : 0 ≤ r := by have h := C.r_lower; change _ ≤ r at h; linarith only [h]
  have hSquare := pow_le_pow_left₀ hr C.r_upper 2
  change r^2 ≤ _ at hSquare
  refine ⟨?_, by change r^2*(483/1000) ≤ e/2; linarith only [hSquare,he]⟩
  have h := mul_le_mul hSquare hD (sum_nonneg (fun t _ =>
    div_nonneg ((show (0:ℚ) ≤ 135/1000 by norm_num).trans (C.breakpoint t).1) (by positivity))) (by positivity)
  change r^2*(∑ t ∈ D, Schedule.breakpoint t/(k:ℚ)) ≤ gap
  linarith only [h,hg]

theorem stage_weighted_deficits (C : ComplementaryRegime k) (hAlign : 16 ∣ k)
    (hAvg : averageEarlyBreakpoint k+averageLateBreakpoint k ≤ 2/5)
    (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i : Fin k) (S : Finset (Fin k))
    (hX : 16*(synchronousDates (twoPaths R)).card ≤ k) (hS : i ∉ synchronousDates (twoPaths R))
    (B : Finset (Good k q)) (d : BulkHitTest i (twoPaths R j i))
    (hB : ∀ x, x ∈ B ↔ x (twoPaths R j i) = i ∧ d.accepts (fun c a => x c = a))
    (P : Finset (Construction.Path k q)) (hd : d.paths ⊆ P) (hP : ∀ j, twoPaths R j ∈ P) :
    0 ≤ stageAllowance R S j i B P.card ∧
      (SubadditiveProphet.Schedule.r k)^2 *
        (∑ t ∈ deficitRivalDates (twoPaths R) j i, Schedule.breakpoint t*stageShortfall R j i t d P hP/(k:ℚ)) ≤
        stageAllowance R S j i B P.card + stageFundingError k P.card := by
  classical
  let W := twoPaths R
  let col := W j i
  let e := sliceMass i col ((baselinePieces R S j).piece i)
  let u := sliceMass i col B
  let D := deficitRivalDates W j i
  let r := SubadditiveProphet.Schedule.r k
  let η := stageFundingError k P.card
  let budget := stageCovariance R S j i B+3*η
  let gap := stageGap R S j i
  let short := max 0 (Schedule.breakpoint i-u)
  let hW := model_label_mem R P hP
  let M := StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i
  let p : ℚ := 1/k
  have hk : 0 < k := by have := C.hk; omega
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
  let μ := independentHits (α := (Σ c, activeFiberLabels ∅ P c)) p hp hp'
  let f := fun z => testIndicator d.accepts (modelOracle R j i P z)
  let q0 := forcedMean hp hp' M ∅ f
  let loss (t : Fin k) := q0-complementaryStageMean R j i t d P hP
  have hdefs := row_loss_le_covariance R j i S hS C.hk B d hB P hd hP (small_overlap_deficit_nonempty hk W i j hX)
  change (∀ t, 0 ≤ loss t) ∧ e*(∑ t ∈ D, loss t/(k:ℚ)) ≤ 2*budget at hdefs
  obtain ⟨hLoss,hBudget⟩ := hdefs
  have hE : (135/1000:ℚ) ≤ e := (small_stage_mass_lower C hAlign R S i j hX hS).1
  have he : 0 ≤ e := by linarith only [hE]
  have hTotalLoss := sum_nonneg (s := D) (fun t _ => div_nonneg (hLoss t) (show (0:ℚ) ≤ k by positivity))
  have hBudget₀ : 0 ≤ budget := by linarith only [hBudget,mul_nonneg he hTotalLoss]
  have hGap : gap ∈ Set.Icc (6/100) 1 := stage_gap_range C R S j i hX hS
  have hGap₀ : 0 ≤ gap := by linarith only [hGap.1]
  have hShort : 0 ≤ short := le_max_left ..
  have hEta : 0 ≤ η := by unfold η stageFundingError; positivity
  have hExpect : u-η ≤ μ.expect f := by
    have h := (abs_le.mp (stage_marginal_errors R j i S hS B d hB P hd hP).1).2
    change u-μ.expect f ≤ η at h
    linarith only [h]
  have hQ0 : u-η ≤ q0 := hExpect.trans (expectation_le_forcedMean_empty hp hp' M f (modelBulk_antitone R j i P d))
  have hD (t : Fin k) : stageShortfall R j i t d P hP ≤ short+η+loss t := actual_shortfall_le hQ0 hEta (hLoss t)
  have hWeight (t : Fin k) : Schedule.breakpoint t ∈ Set.Icc 0 (483/1000:ℚ) :=
    ⟨(show (0:ℚ) ≤ 135/1000 by norm_num).trans (C.breakpoint t).1,(C.breakpoint t).2⟩
  obtain ⟨hFactor,hFactor'⟩ := row_numeric_factors C hAvg D hE hGap.1
  have hCovPay : r^2*(483/1000:ℚ)*(∑ t ∈ D, loss t/(k:ℚ)) ≤ budget := by
    have h := mul_le_mul_of_nonneg_right hFactor' hTotalLoss
    linarith only [h,hBudget]
  have hRow := rational_row_payment D Schedule.breakpoint loss (stageShortfall R j i · d P hP)
    (show (0:ℚ) < k by positivity) (sq_nonneg r) (add_nonneg hShort hEta)
    (fun t _ => hWeight t) (fun t _ => hLoss t) (fun t _ => hD t) hFactor hCovPay
  have hEtaCap := mul_le_of_le_one_left hEta hGap.2
  change 0 ≤ budget+gap*short ∧ _ ≤ budget+gap*short+η
  exact ⟨add_nonneg hBudget₀ (mul_nonneg hGap₀ hShort),by linarith only [hRow,hEtaCap]⟩

end
end SubadditiveProphet.Refined.TwoBaseline
