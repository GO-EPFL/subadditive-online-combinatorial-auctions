import SubadditiveProphet.Refined.ThreeCoverPlan
import SubadditiveProphet.Refined.ThreeScalarArithmetic
import SubadditiveProphet.Refined.ThreeScalarBins
import SubadditiveProphet.Refined.ThreeDateAlignedBins

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (commonFraction pairOnlyFraction commonDates pairDates common_pair_disjoint)
open ThreeScalarReplay

variable {n m q : ℕ}

/-- All actual dates in a mesh bin have the same breakpoint branch. -/
theorem aligned_early_iff (hn : 16 ∣ n) (i : Fin (n*m)) :
    Schedule.early i ↔ 16*(dateBin i).val<5*n := by
  obtain ⟨l,rfl⟩ := hn
  let j := (dateBin i).val
  have hIndex : (dateOffset i).val+m*j=i.val := dateBin_index i
  have hOffset : (dateOffset i).val+1 ≤ m := (dateOffset i).isLt
  have hM : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  change 16*(i.val+1) ≤ 5*((16*l)*m) ↔ 16*j<5*(16*l)
  rw [show 5*((16*l)*m) = 16*(m*(5*l)) by ring]
  constructor
  · intro h
    by_contra hn
    have hj : 5*l ≤ j := by omega
    have hh := Nat.mul_le_mul_left m hj
    omega
  · intro h
    have hj : j+1 ≤ 5*l := by omega
    have hh := Nat.mul_le_mul_left m hj
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega

private def commonActionAt (B : Bounds) (g : Grid) (policy : ThreeScalarReplay.Policy) (i : Fin (n*m)) : CommonAction :=
  let j := (dateBin i).val
  let b := makeBin n j
  let c := conditions B g
  let q := capped b.slope b.room c.roomLength
  match (unanimousTerms B c policy b (decide (16*j < 5*n)) q).decision with
  | .omitAll => .omitAll
  | .all => .all
  | .pair => .pair 0

private def mixedActionAt (B : Bounds) (g : Grid) (i : Fin (n*m)) : Bool :=
  decide (0 < mixedMerit (conditions B g) (makeBin n (dateBin i).val))

/-- The concrete cover plan associated with the checked grid policy. The
chosen singleton and the date selector depend on the actual records. -/
noncomputable def planOfRectangle (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) : CoverPlan (n*m) :=
  let g := makeGrid n
  makeCoverPlan W (commonActionAt B g policy) (mixedActionAt B g) F (conditions B g).near

theorem planOfRectangle_eligible (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) :
    (planOfRectangle B policy W F).eligible = F := rfl

theorem planOfRectangle_triples (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) :
    (planOfRectangle B policy W F).triples =
      if (conditions B (makeGrid n)).near then ThreeDateCertificate.chosenDates (overlapDates W) else ∅ := rfl

set_option maxRecDepth 6000 in
/-- Each actual rectangle chooses a clean singleton date set at the
certified length, with a one-stage rounding error. -/
theorem rectangle_has_cover_plan (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (hK : 0 < n*m)
    (hX1 : B.x1 ≤ ThreeDyadic.unit)
    (h : B.has (commonFraction W) (pairOnlyFraction W)) :
    let c := conditions B (makeGrid n)
    let L : ℝ := (ThreeDyadic.value c.eligible:ℚ)
    ∃ (F : Finset (Fin (n*m))), F ⊆ univ \ overlapDates W ∧
      (F.card:ℝ)/(n*m:ℕ) ≤ L ∧ L-1/((n*m:ℕ):ℝ) < (F.card:ℝ)/(n*m:ℕ) ∧
      (∀ t ∈ (planOfRectangle B policy W F).triples, ∀ j, Function.Injective fun l => W l (t j)) := by
  classical
  let c := conditions B (makeGrid n)
  let L : ℝ := (ThreeDyadic.value c.eligible:ℚ)
  have hTri := SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hK
  have hL := conditions_eligible_sound B (makeGrid n) h hTri.1 hTri.2.2 hX1
  change 0 ≤ L ∧ L ≤ 1-commonFraction W-pairOnlyFraction W ∧ _ at hL
  have hF : L ≤ 1-((overlapDates W).card:ℝ)/(n*m:ℕ) := by
    unfold overlapDates
    rw [card_union_of_disjoint (common_pair_disjoint W),Nat.cast_add,add_div]
    unfold commonFraction pairOnlyFraction at hL
    linarith only [hL.2.1]
  obtain ⟨F,hF,hLow,hUp⟩ := exists_eligibleDates W L hK hL.1 hF
  refine ⟨F,hF,hLow,hUp,?_⟩
  intro t ht
  rw [planOfRectangle_triples] at ht
  split_ifs at ht
  · exact chosenDates_clean_paths W (t := t) ht
  · exact (notMem_empty t ht).elim


theorem planOfRectangle_common_action (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) (i : Fin (n*m)) :
    let b := makeBin n (dateBin i).val
    let c := conditions B (makeGrid n)
    let q := capped b.slope b.room c.roomLength
    (planOfRectangle B policy W F).common i =
      match (unanimousTerms B c policy b (decide (16*(dateBin i).val<5*n)) q).decision with
      | .omitAll => .omitAll
      | .all => .all
      | .pair => .pair (leastSingleton W) := by
  unfold planOfRectangle makeCoverPlan commonActionAt
  dsimp only
  generalize (unanimousTerms B (conditions B (makeGrid n)) policy (makeBin n (dateBin i).val)
    (decide (16*(dateBin i).val<5*n))
    (capped (makeBin n (dateBin i).val).slope (makeBin n (dateBin i).val).room
      (conditions B (makeGrid n)).roomLength)).decision = d
  cases d <;> rfl

theorem planOfRectangle_mixed_action (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (W : Fin 3 → Construction.Path (n*m) q) (F : Finset (Fin (n*m))) (i : Fin (n*m)) :
    (planOfRectangle B policy W F).paired i =
      decide (0<mixedMerit (conditions B (makeGrid n)) (makeBin n (dateBin i).val)) := by
  unfold planOfRectangle makeCoverPlan mixedActionAt
  rfl

end SubadditiveProphet.Refined.ThreeRecords
