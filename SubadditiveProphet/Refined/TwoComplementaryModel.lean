import SubadditiveProphet.Refined.TwoComplementaryTests
import SubadditiveProphet.Refined.BulkHitTest
import SubadditiveProphet.Refined.ConditionalStage
import SubadditiveProphet.Refined.ComplementaryRates

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition Construction IndependentTests
noncomputable section
variable {k q : ℕ}

def StagePiece (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k)
    (X : Construction.TestOracle k q) : Prop :=
  (∀ d < i, ¬X (W j d) d) ∧ (Construction.missesIn (W j.rev) X ∨
    ∃ d ∈ allowedRivalDates W j i, Construction.soleIn (W j.rev) d X)

theorem stagePiece_congr {W : Fin 2 → Construction.Path k q} {j : Fin 2} {i : Fin k}
    {X Y : Construction.TestOracle k q} (hO : ∀ d, X (W j d) d ↔ Y (W j d) d)
    (hR : ∀ d, X (W j.rev d) d ↔ Y (W j.rev d) d) : StagePiece W j i X ↔ StagePiece W j i Y := by
  simp only [StagePiece,Construction.missesIn,Construction.soleIn,hO,hR]

theorem stagePiece_antitone {W : Fin 2 → Construction.Path k q} {j : Fin 2} {i : Fin k}
    {X Y : Construction.TestOracle k q} (h : ∀ c d, X c d → Y c d) : StagePiece W j i Y → StagePiece W j i X := by
  intro hY
  refine ⟨fun d hd hx => hY.1 d hd (h _ _ hx),?_⟩
  exact RivalPiece.acceptsIn_antitone (.oneDate (W j.rev) (allowedRivalDates W j i)) i h hY.2

theorem stagePiece_realizes (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k))
    (j : Fin 2) (i : Fin k) (hD : i ∉ synchronousDates (twoPaths R)) (x : Good k q) :
    x ∈ (baselinePieces R S j).piece i ↔ x (twoPaths R j i) = i ∧ StagePiece (twoPaths R) j i (fun c d => x c = d) := by
  have hDiff : twoPaths R j.rev i ≠ twoPaths R j i := fun h => hD ((reverse_eq_iff j i).mp h)
  by_cases he : Schedule.early i
  · have hp : (baselinePieces R S j).rival i = some (.oneDate (twoPaths R j.rev)
        (legalEarlyDates (twoPaths R) j i)) := by simp [baselinePieces,baselineRival,hDiff,he]
    rw [(baselinePieces R S j).realizes hp x]
    simp [StagePiece,allowedRivalDates,he,Construction.predecessors,twoPaths,
      RivalPiece.accepts,Construction.missesIn,Construction.soleIn,Construction.misses,Construction.sole]
  · have hp : (baselinePieces R S j).rival i = some (.one (twoPaths R j.rev)) := by
      simp [baselinePieces,baselineRival,hDiff,he]
    rw [(baselinePieces R S j).realizes hp x]
    simp [StagePiece,allowedRivalDates,he,Construction.predecessors,twoPaths,
      RivalPiece.accepts,Construction.missesIn,Construction.misses]

theorem stagePiece_inserted_masks (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k)
    (hD : i ∉ synchronousDates W) (A : Column k q → Finset (Fin k))
    (hW : ∀ j d, d ∈ A (W j d)) (bits : Finset (Σ c, A c)) :
    StagePiece W j i (insertedTestOracle {W j i} (fun _ => i) A bits) ↔
      Disjoint bits (StageMasks.prefixTests hW j i ∪ StageMasks.deficit hW j i) ∧
        (bits ∩ StageMasks.allowed hW j i).card ≤ 1 := by
  classical
  apply baseline_pattern_masks hW j i bits
  · intro d hd
    simp only [insertedTestOracle,mem_singleton,Ne.symm hd.ne,and_false,false_or]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hW j d,h⟩⟩
  · intro d
    have hh : ¬(W j.rev d = W j i ∧ i = d) := by
      rintro ⟨h,rfl⟩
      exact hD ((reverse_eq_iff j i).mp h)
    simp only [insertedTestOracle,mem_singleton,hh,false_or]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hW j.rev d,h⟩⟩

def testIndicator (P : Construction.TestOracle k q → Prop) (X : Construction.TestOracle k q) : ℚ := by
  classical
  exact if P X then 1 else 0

theorem testIndicator_bounds (P : Construction.TestOracle k q → Prop) (X : Construction.TestOracle k q) :
    testIndicator P X ∈ Set.Icc 0 1 := by unfold testIndicator; split_ifs <;> norm_num

theorem testIndicator_congr {P : Construction.TestOracle k q → Prop} {X Y : Construction.TestOracle k q}
    (h : P X ↔ P Y) : testIndicator P X = testIndicator P Y := by
  classical
  unfold testIndicator
  exact if_congr h rfl rfl

theorem testIndicator_product (P Q : Construction.TestOracle k q → Prop) (X : Construction.TestOracle k q) :
    testIndicator (fun Y => P Y ∧ Q Y) X = testIndicator P X * testIndicator Q X := by
  classical
  by_cases hp : P X <;> by_cases hq : Q X <;> simp [testIndicator,hp,hq]

variable (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i : Fin k)

def modelOracle (P : Finset (Construction.Path k q)) :=
  insertedTestOracle {twoPaths R j i} (fun _ => i) (activeFiberLabels ∅ P)

/-- The three marginals that form the complementary covariance use one
label space, with a uniform replacement error independent of the grant. -/
theorem stage_marginal_errors (S : Finset (Fin k)) (hD : i ∉ synchronousDates (twoPaths R))
    (B : Finset (Good k q)) (d : BulkHitTest i (twoPaths R j i))
    (hB : ∀ x, x ∈ B ↔ x (twoPaths R j i) = i ∧ d.accepts (fun c a => x c = a))
    (P : Finset (Construction.Path k q)) (hd : d.paths ⊆ P) (hP : ∀ t, twoPaths R t ∈ P) :
    let col := twoPaths R j i
    let E := (baselinePieces R S j).piece i
    let p : ℚ := 1/k
    let η : ℚ := (P.card:ℚ)^2/k+(P.card:ℚ)/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
    let D := independentHits p (by positivity) hp'
    let f := fun z => testIndicator d.accepts (modelOracle R j i P z)
    let g := fun z => testIndicator (StagePiece (twoPaths R) j i) (modelOracle R j i P z)
    |sliceMass i col B-D.expect f| ≤ η ∧
      |sliceMass i col E-D.expect g| ≤ η ∧
      |sliceMass i col (B ∩ E)-D.expect (fun z => f z*g z)| ≤ η := by
  classical
  dsimp only
  let col := twoPaths R j i
  let E := (baselinePieces R S j).piece i
  let Q := StagePiece (twoPaths R) j i
  have hES := stagePiece_realizes R S j i hD
  have hSub : B ⊆ slice col i := fun x hx => mem_slice.mpr ((hB x).mp hx).1
  have hSubE : E ⊆ slice col i := fun x hx => mem_slice.mpr ((hES x).mp hx).1
  have hObsB (x : Good k q) (hx : x ∈ slice col i) : d.accepts (fun c a => x c = a) ↔ x ∈ B := by
    rw [hB]
    exact (and_iff_right (mem_slice.mp hx)).symm
  have hObsE (x : Good k q) (hx : x ∈ slice col i) : Q (fun c a => x c = a) ↔ x ∈ E := by
    rw [hES]
    exact (and_iff_right (mem_slice.mp hx)).symm
  have hCongB {X Y} (h : ∀ r ∈ P, ∀ a, X (r a) a ↔ Y (r a) a) : d.accepts X ↔ d.accepts Y :=
    d.accepts_congr (fun r hr => h r (hd hr))
  have hCongE {X Y} (h : ∀ r ∈ P, ∀ a, X (r a) a ↔ Y (r a) a) : Q X ↔ Q Y :=
    stagePiece_congr (h _ (hP j)) (h _ (hP j.rev))
  refine ⟨slice_event_mass_error i col P (testIndicator d.accepts) (testIndicator_bounds _)
    (fun h => testIndicator_congr (hCongB h)) B hSub
    (fun x hx => if_congr (hObsB x hx) rfl rfl),
    slice_event_mass_error i col P (testIndicator Q) (testIndicator_bounds _)
    (fun h => testIndicator_congr (hCongE h)) E hSubE
    (fun x hx => if_congr (hObsE x hx) rfl rfl),?_⟩
  have h := slice_event_mass_error i col P (testIndicator (fun X => d.accepts X ∧ Q X)) (testIndicator_bounds _)
    (fun h => testIndicator_congr (and_congr (hCongB h) (hCongE h))) (B ∩ E)
    (inter_subset_left.trans hSub) (by
      intro x hx
      by_cases h₀ : x ∈ B <;> by_cases h₁ : x ∈ E <;>
        simp [testIndicator,saleIndicator,mem_inter,hObsB x hx,hObsE x hx,h₀,h₁])
  simpa only [testIndicator_product,modelOracle] using h

theorem modelBulk_antitone (P : Finset (Construction.Path k q)) (d : BulkHitTest i (twoPaths R j i)) :
    Antitone (fun bits => testIndicator d.accepts (modelOracle R j i P bits)) := by
  classical
  intro a b h
  unfold testIndicator
  by_cases hb : d.accepts (modelOracle R j i P b)
  · have ha := d.accepts_antitone (X := modelOracle R j i P a) (Y := modelOracle R j i P b)
      (fun _ _ => Or.imp_right (fun ⟨hed,ht⟩ => ⟨hed,h ht⟩)) hb
    simp only [if_pos ha,if_pos hb,le_rfl]
  · simpa [testIndicator,hb] using (testIndicator_bounds d.accepts (modelOracle R j i P a)).1

theorem model_label_mem (P : Finset (Construction.Path k q))
    (hP : ∀ t, twoPaths R t ∈ P) (t : Fin 2) (d : Fin k) :
    d ∈ activeFiberLabels ∅ P (twoPaths R t d) := mem_activeFiberLabels (hP t) (notMem_empty _)

def idealStageMass (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) : ℚ :=
  let a := (synchronousDates W ∩ Iio i).card
  (SubadditiveProphet.Schedule.w k)^(k+i.val-a) *
    (1+((allowedRivalDates W j i).card:ℚ)/((k:ℚ)-1))

private theorem normalize_stage_polynomial {p w z : ℚ} (n m : ℕ) (hn : 0 < n) (hw : w ≠ 0)
    (hOdds : p/w = z) : w^n+(m:ℚ)*p*w^(n-1) = w^n*(1+(m:ℚ)*z) := by
  have heq : w^(n-1)*w = w^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [← hOdds,← heq]
  field_simp [hw]

set_option maxHeartbeats 1000000 in
theorem ideal_stageMass_eq_model (P : Finset (Construction.Path k q)) (hP : ∀ t, twoPaths R t ∈ P)
    (hk : 1 < k) (hD : i ∉ synchronousDates (twoPaths R)) :
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
    (independentHits p (by positivity) hp').expect
      (fun z => testIndicator (StagePiece (twoPaths R) j i) (modelOracle R j i P z)) =
    idealStageMass (twoPaths R) j i := by
  classical
  let W := twoPaths R
  let A := activeFiberLabels ∅ P
  let hW := model_label_mem R P hP
  let M := StageMasks.prefixTests hW j i
  let I := StageMasks.deficit hW j i
  let J := StageMasks.allowed hW j i
  let p : ℚ := 1/k
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
  have hJ : Disjoint (M ∪ I) J := disjoint_union_left.mpr ⟨StageMasks.prefix_allowed_disjoint hW j i,
    StageMasks.deficit_allowed_disjoint hW j i⟩
  have hFn (z : Finset (Σ c, A c)) : testIndicator (StagePiece W j i) (modelOracle R j i P z) =
      if Disjoint z (M ∪ I) ∧ (z ∩ J).card ≤ 1 then 1 else 0 := by
    unfold testIndicator
    exact if_congr (stagePiece_inserted_masks W j i hD A hW z) rfl rfl
  dsimp only
  change (independentHits (α := (Σ c, A c)) p hp hp').expect
    (fun z => testIndicator (StagePiece W j i) (modelOracle R j i P z)) = idealStageMass W j i
  have hVal := congrArg (independentHits p hp hp').expect (funext hFn)
  have hExp := independentHits_atMostOne_after_misses hp hp' (M ∪ I) J hJ
  rw [hVal,hExp]
  have hTotal : (M ∪ I ∪ J).card = k+i.val-(synchronousDates W ∩ Iio i).card := StageMasks.union_card hW j i
  have hAllowed : J.card = (allowedRivalDates W j i).card := card_map _
  let w := SubadditiveProphet.Schedule.w k
  let n := k+i.val-(synchronousDates W ∩ Iio i).card
  have hPos : 0 < n := by
    have h : (synchronousDates W ∩ Iio i).card ≤ i.val :=
      (card_le_card inter_subset_right).trans_eq (by simp)
    dsimp [n]
    omega
  have hw : 0 < w := SubadditiveProphet.Schedule.w_pos hk
  have hkQ : (1:ℚ) < k := by exact_mod_cast hk
  have hOdds : p/w = 1/((k:ℚ)-1) := by
    unfold p w SubadditiveProphet.Schedule.w
    field_simp [show (k:ℚ) ≠ 0 by positivity,ne_of_gt (sub_pos.mpr hkQ)]
  change w^(M ∪ I ∪ J).card+(J.card:ℚ)*p*w^((M ∪ I ∪ J).card-1) = idealStageMass W j i
  rw [hTotal,hAllowed]
  change w^n+((allowedRivalDates W j i).card:ℚ)*p*w^(n-1) =
    w^n*(1+((allowedRivalDates W j i).card:ℚ)/((k:ℚ)-1))
  rw [div_eq_mul_one_div ((allowedRivalDates W j i).card:ℚ)]
  exact normalize_stage_polynomial n (allowedRivalDates W j i).card hPos hw.ne' hOdds

theorem actual_stageMass_near_ideal (S : Finset (Fin k)) (hk : 1 < k)
    (hD : i ∉ synchronousDates (twoPaths R)) :
    |sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i)-idealStageMass (twoPaths R) j i| ≤ 6/(k:ℚ) := by
  classical
  let W := twoPaths R
  let E := (baselinePieces R S j).piece i
  let P : Finset (Construction.Path k q) := {W 0,W 1}
  have hP (t : Fin 2) : W t ∈ P := by fin_cases t <;> simp [P]
  have hWidth : P.card ≤ 2 := by by_cases hh : W 0 = W 1 <;> simp [P,hh]
  let Q := StagePiece W j i
  have hE := stagePiece_realizes R S j i hD
  have h := slice_event_mass_error i (W j i) P (testIndicator Q) (testIndicator_bounds _)
    (fun H => testIndicator_congr (stagePiece_congr (H _ (hP j)) (H _ (hP j.rev)))) E
    (fun x hx => mem_slice.mpr ((hE x).mp hx).1)
    (fun x hx => if_congr (by rw [hE]; exact (and_iff_right (mem_slice.mp hx)).symm) rfl rfl)
  dsimp only at h
  have hEq := ideal_stageMass_eq_model R j i P hP hk hD
  dsimp only at hEq
  rw [show (fun z => testIndicator Q (insertedTestOracle {W j i} (fun _ => i) (activeFiberLabels ∅ P) z)) =
    (fun z => testIndicator (StagePiece (twoPaths R) j i) (modelOracle R j i P z)) from rfl,hEq] at h
  have hW : (P.card:ℚ) ≤ 2 := by exact_mod_cast hWidth
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg P.card : (0:ℚ) ≤ P.card) hW 2
  have h' := add_le_add (div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg k))
    (div_le_div_of_nonneg_right hW (Nat.cast_nonneg k))
  exact h.trans (h'.trans_eq (by ring))

/-- A stage's mean deficit from inserting one rival hit is paid by the
actual complementary covariance, with an explicit finite replacement error. -/
theorem stage_deficit_paid (S : Finset (Fin k)) (hD : i ∉ synchronousDates (twoPaths R))
    (B : Finset (Good k q)) (d : BulkHitTest i (twoPaths R j i))
    (hB : ∀ x, x ∈ B ↔ x (twoPaths R j i) = i ∧ d.accepts (fun c a => x c = a))
    (P : Finset (Construction.Path k q)) (hd : d.paths ⊆ P) (hP : ∀ t, twoPaths R t ∈ P)
    (hI : (deficitRivalDates (twoPaths R) j i).Nonempty) :
    let col := twoPaths R j i
    let E := (baselinePieces R S j).piece i
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
    let M := StageMasks.prefixTests (model_label_mem R P hP) j i
    let I := StageMasks.deficit (model_label_mem R P hP) j i
    let f := fun z => testIndicator d.accepts (modelOracle R j i P z)
    let q0 := forcedMean (by positivity : 0 ≤ p) hp' (M ∪ I) ∅ f
    let e := sliceMass i col E
    let η := (P.card:ℚ)^2/k+(P.card:ℚ)/k
    e*((1-(1-p)^I.card)*((∑ t : ↥I, (q0-forcedMean (by positivity : 0 ≤ p) hp' (M ∪ I) {t.val} f))/(I.card:ℚ))) ≤
      sliceMass i col (B ∩ E)-e*sliceMass i col B+3*η := by
  classical
  dsimp only
  let col := twoPaths R j i
  let E := (baselinePieces R S j).piece i
  let p : ℚ := 1/k
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
  let μ := independentHits (α := (Σ c, activeFiberLabels ∅ P c)) p hp hp'
  let hW := model_label_mem R P hP
  let M := StageMasks.prefixTests hW j i
  let I := StageMasks.deficit hW j i
  let J := StageMasks.allowed hW j i
  let f := fun z => testIndicator d.accepts (modelOracle R j i P z)
  let g := fun z => testIndicator (StagePiece (twoPaths R) j i) (modelOracle R j i P z)
  let q0 := forcedMean hp hp' (M ∪ I) ∅ f
  let e := sliceMass i col E
  let η := (P.card:ℚ)^2/k+(P.card:ℚ)/k
  have hE : E ⊆ slice col i := fun x hx => mem_slice.mpr ((stagePiece_realizes R S j i hD x).mp hx).1
  have he : 0 ≤ e := by unfold e sliceMass; positivity
  have he' : e ≤ 1 := by
    unfold e sliceMass
    exact (div_le_one (Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩))).mpr (by exact_mod_cast card_le_card hE)
  have hη : 0 ≤ η := by unfold η; positivity
  have hf := modelBulk_antitone R j i P d
  have hq : q0 ∈ Set.Icc 0 1 := forcedMean_bounds hp hp' (M ∪ I) ∅ f (fun z => testIndicator_bounds _ _)
  have hFor := forcedMean_covariance hp hp' M I J f hf
  have hg (z) : g z = if Disjoint z (M ∪ I) ∧ (z ∩ J).card ≤ 1 then 1 else 0 := by
    unfold g testIndicator
    exact if_congr (stagePiece_inserted_masks (twoPaths R) j i hD (activeFiberLabels ∅ P) hW z) rfl rfl
  have hProd (z) : (if Disjoint z (M ∪ I) ∧ (z ∩ J).card ≤ 1 then f z else 0) = f z*g z := by
    rw [hg]
    split_ifs <;> simp
  dsimp only at hFor
  simp_rw [hProd,← hg] at hFor
  change q0*μ.expect g ≤ μ.expect (fun z => f z*g z) at hFor
  obtain ⟨hB',hE',hJoint⟩ := stage_marginal_errors R j i S hD B d hB P hd hP
  have hCov : e*(q0-μ.expect f) ≤ sliceMass i col (B ∩ E)-e*sliceMass i col B+3*η := by
    have he₁ : (e:ℝ) ≤ 1 := by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr he'
    have hq₁ : (q0:ℝ) ≤ 1 := by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hq.2
    have h := conditional_covariance_error (e := (e:ℝ)) (e' := (μ.expect g:ℝ))
      (w := (sliceMass i col B:ℝ)) (w' := (μ.expect f:ℝ)) (joint := (sliceMass i col (B ∩ E):ℝ))
      (joint' := (μ.expect (fun z => f z*g z):ℝ)) (q := (q0:ℝ)) (err := (η:ℝ))
      (Rat.cast_nonneg.mpr he) he₁ ⟨Rat.cast_nonneg.mpr hq.1,hq₁⟩ (Rat.cast_nonneg.mpr hη)
      (by exact_mod_cast hE') (by exact_mod_cast hB') (by exact_mod_cast hJoint)
      (show (μ.expect g:ℝ)*(q0:ℝ) ≤ (μ.expect (fun z => f z*g z):ℝ) by
        rw [mul_comm]
        exact_mod_cast hFor)
    exact_mod_cast h
  have hIn : I.Nonempty := hI.map
  have hDef := forcedMean_single_deficit hp hp' M I (StageMasks.prefix_deficit_disjoint hW j i)
    hIn f hf (le_rfl : μ.expect f ≤ μ.expect f)
  exact (mul_le_mul_of_nonneg_left hDef he).trans hCov

end
end SubadditiveProphet.Refined.TwoBaseline
