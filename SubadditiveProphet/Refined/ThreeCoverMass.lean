import SubadditiveProphet.Refined.CoverCharges
import SubadditiveProphet.Refined.ThreeSharedPairMass
import SubadditiveProphet.Construction.RivalMass
import SubadditiveProphet.Refined.TwoRebate

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Schedule (w)

variable {k q : ℕ}

/-- The bundle offered by a specific refined rival piece on a realised
record's current slice. -/
noncomputable def offeredPiece (R : SalesRecord k q) (i : Fin k)
    (p : Refined.RivalPiece k q) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x

theorem mem_offeredPiece (R : SalesRecord k q) (i : Fin k) (p : Refined.RivalPiece k q) (x : Good k q) :
    x ∈ offeredPiece R i p ↔
      x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x := by
  classical
  simp [offeredPiece]

theorem selectedPiece_eq_offeredPiece {R : SalesRecord k q} (B : SelectedPieces R)
    {i : Fin k} {p : Refined.RivalPiece k q} (h : B.rival i = some p) :
    B.piece i = offeredPiece R i p := by
  ext x
  exact (B.realizes h x).trans (mem_offeredPiece _ _ _ _).symm

private theorem mass_union_of_disjoint (col : Column k q) (i : Fin k)
    {A B : Finset (Good k q)} (h : Disjoint A B) :
    sliceMass i col (A ∪ B) = sliceMass i col A + sliceMass i col B := by
  unfold sliceMass
  rw [card_union_of_disjoint h, Nat.cast_add,add_div]

theorem offered_one_mass_approx (R : SalesRecord k q) (r : Construction.Path k q) (i : Fin k)
    (hr : r i ≠ R.witness i) :
    |sliceMass i (R.witness i) (offeredPiece R i (.one r))-
      (w k)^(prefixOneRivalCount R.witness r i)| ≤ 12/(k:ℚ) := by
  rw [prefixOneRivalCount_eq]
  exact oneRival_mass_approx R r i hr _ (mem_offeredPiece R i (.one r))

theorem offered_two_mass_approx (R : SalesRecord k q) (r s : Construction.Path k q) (i : Fin k)
    (hr : r i ≠ R.witness i) (hs : s i ≠ R.witness i) :
    |sliceMass i (R.witness i) (offeredPiece R i (.two r s))-
      ((w k)^(prefixOneRivalCount R.witness r i)+(w k)^(prefixOneRivalCount R.witness s i)-
        (w k)^(prefixTwoRivalCount R.witness r s i))| ≤ 36/(k:ℚ) :=
  twoRival_mass_approx R r s i hr hs _ (mem_offeredPiece R i (.two r s))

theorem offered_shared_mass_approx (R : SalesRecord k q) (r s : Construction.Path k q) (i : Fin k) :
    |sliceMass i (R.witness i) (offeredPiece R i (.sameColumn r s))-
      (w k)^(synchronousRivalsCount R.witness r s i)| ≤ 12/(k:ℚ) :=
  synchronous_mass_approx R r s i _ (mem_offeredPiece R i (.sameColumn r s))

/-- The two-date offer adds a disjoint positive-hit event to the two basic
miss events, so its full mass includes both terms. -/
theorem offered_twoDates_mass_approx (R : SalesRecord k q) (r s : Construction.Path k q)
    (i : Fin k) (F : Finset (Fin k × Fin k))
    (hr : r i ≠ R.witness i) (hs : s i ≠ R.witness i)
    (hc : ∀ p ∈ F, (Function.Injective fun j : Fin 3 => (![R.witness,r,s] j) p.1) ∧
      (Function.Injective fun j : Fin 3 => (![R.witness,r,s] j) p.2)) :
    |sliceMass i (R.witness i) (offeredPiece R i (.twoDates r s F))-
      ((w k)^(prefixOneRivalCount R.witness r i)+(w k)^(prefixOneRivalCount R.witness s i)-
       (w k)^(prefixTwoRivalCount R.witness r s i) +
       (F.card:ℚ)*(1/(k:ℚ))^2*(w k)^(prefixTwoRivalCount R.witness r s i-2))| ≤ 48/(k:ℚ) := by
  classical
  let A := offeredPiece R i (.two r s)
  let B := threeDatesAdded R.witness r s i F
  have hMem (x : Good k q) : x ∈ B ↔ x (R.witness i) = i ∧ predecessors R.witness i x ∧
      ∃ p ∈ F, sole r p.1 x ∧ sole s p.2 x := by
    simp only [B,threeDatesAdded,mem_filter,mem_slice]
  have he : offeredPiece R i (.twoDates r s F) = A ∪ B := by
    ext x
    simp only [mem_offeredPiece,mem_union,A,hMem,Refined.RivalPiece.accepts]
    tauto
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,p,_,hp,hq⟩ := (hMem x).mp hy
    rcases ((mem_offeredPiece R i (.two r s) x).mp hx).2.2 with hm | hm
    · exact hm _ ((hp _).mpr rfl)
    · exact hm _ ((hq _).mpr rfl)
  rw [he,mass_union_of_disjoint _ _ hd]
  have hA := offered_two_mass_approx R r s i hr hs
  have hB := threeDates_added_mass_approx R.witness r s i F hr hs hc
  dsimp only [A,B]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by rw [←add_div]; norm_num))

/-- The pair-extension offer adds the singleton-sole hit event to the
ordinary singleton miss, with the current shared column counted once. -/
theorem offered_sharedAndOne_mass_approx (R : SalesRecord k q)
    (shared other : Construction.Path k q) (i : Fin k) (F : Finset (Fin k))
    (ho : other i ≠ R.witness i)
    (hc : ∀ d ∈ F, Function.Injective (fun j : Fin 3 => (![R.witness,shared,other] j) d)) :
    |sliceMass i (R.witness i) (offeredPiece R i (.sharedAndOneDate shared other F))-
      ((w k)^(prefixOneRivalCount R.witness other i) +
       (F.card:ℚ)*(1/(k:ℚ))*(w k)^
        (maskedTestCount univ ![R.witness,shared,other] (sharedPairDates i)-1))| ≤ 24/(k:ℚ) := by
  classical
  let A := offeredPiece R i (.one other)
  let B := sharedPairAdded R.witness shared other i F
  have hMem (x : Good k q) : x ∈ B ↔ x (R.witness i) = i ∧ predecessors R.witness i x ∧
      (∀ h, h ≠ i → x (shared h) ≠ h) ∧ ∃ d ∈ F, sole other d x := by
    simp only [B,sharedPairAdded,mem_filter,mem_slice]
  have he : offeredPiece R i (.sharedAndOneDate shared other F) = A ∪ B := by
    ext x
    simp only [mem_offeredPiece,mem_union,A,hMem,Refined.RivalPiece.accepts]
    tauto
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,_,d,_,hs⟩ := (hMem x).mp hy
    exact (((mem_offeredPiece R i (.one other) x).mp hx).2.2) d ((hs d).mpr rfl)
  rw [he,mass_union_of_disjoint _ _ hd]
  have hA := offered_one_mass_approx R other i ho
  have hB := sharedPair_added_mass_approx R.witness shared other i F ho hc
  dsimp only [A,B]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hA hB).trans_eq (by rw [←add_div]; norm_num))


theorem effective_rebate_cast (i : Fin k) (col : Column k q) (B : Finset (Good k q)) :
    (effectiveRebate i col B : ℝ) =
      (SubadditiveProphet.Schedule.lam i : ℝ) *
        cappedRebate (Schedule.breakpoint i : ℝ) (sliceMass i col B : ℝ) := by
  let b := Schedule.breakpoint i
  let v := sliceMass i col B
  have hv : 0 ≤ v := by unfold v sliceMass; positivity
  have h : Schedule.normalizedRebate i v ≤ v := by
    have hh : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
    change min (b*(2-b)*v) _ ≤ v
    exact (min_le_left _ _).trans (mul_le_of_le_one_left hv hh)
  change ((SubadditiveProphet.Schedule.lam i * min (Schedule.normalizedRebate i v) v : ℚ) : ℝ) = _
  rw [min_eq_left h]
  simp only [Schedule.normalizedRebate,Schedule.plateau,cappedRebate]
  push_cast
  exact rfl

/-- A mass estimate for an offered piece transfers to its actual menu rebate
with one uniform additive error at the exact finite schedule. -/
theorem effective_rebate_of_mass_lower (i : Fin k) (col : Column k q) (B : Finset (Good k q))
    (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    {target err : ℝ} (he : 0 ≤ err) (hm : target-err ≤ (sliceMass i col B:ℝ)) :
    (SubadditiveProphet.Schedule.lam i:ℝ)*cappedRebate (Schedule.breakpoint i:ℝ) target-err ≤
      (effectiveRebate i col B:ℝ) := by
  let b : ℝ := Schedule.breakpoint i
  let R : ℝ := SubadditiveProphet.Schedule.lam i
  let m : ℝ := sliceMass i col B
  have hb := Schedule.breakpoint_bounds hk hr i
  have hbr : 0 ≤ b ∧ b ≤ 1 := by
    have h₁ : (0:ℝ) ≤ (Schedule.breakpoint i:ℝ) := by exact_mod_cast hb.1
    have h₂ : (Schedule.breakpoint i:ℝ) ≤ 1 := by exact_mod_cast (hb.2.trans (by norm_num : (1/2:ℚ) ≤ 1))
    exact ⟨h₁,h₂⟩
  have hR : 0 ≤ R ∧ R ≤ 1 := by
    have hq := SubadditiveProphet.Schedule.lam_mem i
    exact ⟨by unfold R; exact_mod_cast hq.1,by unfold R; exact_mod_cast hq.2⟩
  have hMon := TwoBaseline.cappedRebate_mono hbr.1 hbr.2
    (show target ≤ m+err by linarith only [hm])
  have hLip := TwoBaseline.cappedRebate_lipschitz hbr.1 hbr.2
    (show m ≤ m+err by linarith only [he])
  have hSlope : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
  have hSlope' : 0 ≤ b*(2-b) := mul_nonneg hbr.1 (by linarith only [hbr.2])
  have hPay := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hSlope' hR.2).trans hSlope) he
  rw [effective_rebate_cast]
  change R*cappedRebate b target-err ≤ R*cappedRebate b m
  have hFull := mul_le_mul_of_nonneg_left (hMon.trans hLip) hR.1
  nlinarith only [hPay,hFull]

end SubadditiveProphet.Refined.ThreeRecords
