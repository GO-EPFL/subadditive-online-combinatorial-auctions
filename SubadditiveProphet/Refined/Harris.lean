import SubadditiveProphet.Budgets.Rectangles
import SubadditiveProphet.Refined.Constants

namespace SubadditiveProphet.Refined

open Budgets.Interval Box
noncomputable section

def unanimousBase (x : ℝ) : ℝ :=
  largeRecordBase (Real.exp (-x)) + (13/20)*r^3*(Real.exp (-x)-r)*x

def nearHitLower (t : ℕ) (x : ℝ) : ℝ :=
  let u := Real.exp (-x)
  1-u + (u-r)/(u+((t:ℝ)-1)*r)*(baseCover-1+u)

private def survival (x : Box) : Box := x.neg.exp 18
private def denominator (t : ℕ) (u : Box) : Box := u.add ((pt ((t:ℚ)-1)).mul rBox)
private def tailBox (u : Box) (early : Bool) : Box :=
  if early then (basicIntegralBox (pt (21/16)) u eBox).add (basicIntegralBox (pt 1) eBox rBox)
  else basicIntegralBox (pt 1) u rBox

private def budgetBox (t : ℕ) (early : Bool) (x : Box) : Box :=
  let u := survival x
  let base := ((baseOpeningBox.sub cBox).add (tailBox u early)).add
    ((((pt (13/20)).mul (rBox.pow 3)).mul (u.sub rBox)).mul x)
  let hit := ((pt 1).sub u).add (((u.sub rBox).div (denominator t u)).mul ((baseCoverBox.sub (pt 1)).add u))
  (((pt (t:ℚ)).mul base).add hit).sub baseCoverBox

private theorem survival_sound {X : Box} {x : ℝ} (hx : X.Contains x)
    (hl : 0 ≤ X.lo) (hh : X.hi ≤ 1) : (survival X).Contains (Real.exp (-x)) := by
  have hle : X.lo ≤ X.hi := Rat.cast_le.mp (hx.1.trans hx.2)
  have hhi : |X.neg.hi| ≤ 1 := by simp only [Box.neg,abs_neg,abs_of_nonneg hl]; exact hle.trans hh
  have hlo : |X.neg.lo| ≤ 1 := by simp only [Box.neg,abs_neg,abs_of_nonneg (hl.trans hle)]; exact hh
  exact hx.neg.exp (by decide) hlo hhi

private theorem tail_sound {U : Box} {x : ℝ} {early : Bool}
    (hu : U.Contains (Real.exp (-x))) (he : if early then x ≤ window else window ≤ x) :
    (tailBox U early).Contains (largeRecordBase (Real.exp (-x)) - (baseOpening-c)) := by
  have h1 : (pt 1).Contains (1:ℝ) := by simpa only [Rat.cast_one] using contains_pt 1
  have hF : (pt (21/16)).Contains earlyFactor := by
    norm_num [Box.Contains,pt,earlyFactor,window]
  unfold tailBox largeRecordBase
  cases early
  · have hle : Real.exp (-x) ≤ earlySurvival := Real.exp_le_exp.mpr (neg_le_neg he)
    simp only [if_pos hle,add_sub_cancel_left]
    exact basic_integral_enclosed h1 hu r_enclosed
  · have h := (basic_integral_enclosed hF hu early_survival_enclosed).add
      (basic_integral_enclosed h1 early_survival_enclosed r_enclosed)
    have hge : earlySurvival ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg he)
    rcases hge.lt_or_eq with hlt | hEq
    · simp only [if_true,if_neg (not_le.mpr hlt),add_sub_cancel_left]
      exact h
    · rw [← hEq] at h ⊢
      have hzero : basicRebateIntegral earlyFactor earlySurvival earlySurvival = 0 := by
        simp [basicRebateIntegral]
      simpa only [hzero,zero_add,add_sub_cancel_left,if_true,le_refl] using h

private theorem budget_sound (t : ℕ) (early : Bool) {X : Box} {x : ℝ}
    (hx : X.Contains x) (hl : 0 ≤ X.lo) (hh : X.hi ≤ 1)
    (hd : 0 < (denominator t (survival X)).lo) (he : if early then x ≤ window else window ≤ x) :
    (budgetBox t early X).Contains ((t:ℝ)*unanimousBase x+nearHitLower t x-baseCover) := by
  have hu := survival_sound hx hl hh
  have hBase := ((base_opening_enclosed.sub c_enclosed).add (tail_sound hu he)).add
    ((((contains_pt (13/20)).mul (r_enclosed.pow 3)).mul (hu.sub r_enclosed)).mul hx)
  have hD := hu.add ((contains_pt ((t:ℚ)-1)).mul r_enclosed)
  have hH := ((contains_pt 1).sub hu).add
    (((hu.sub r_enclosed).div hD hd).mul ((base_cover_enclosed.sub (contains_pt 1)).add hu))
  have h := (((contains_pt (t:ℚ)).mul hBase).add hH).sub base_cover_enclosed
  convert h using 1
  · rfl
  · unfold nearHitLower unanimousBase
    push_cast
    ring

private def accept (t : ℕ) (early : Bool) (R : Rectangle) : Bool :=
  decide (0 ≤ R.x.lo ∧ R.x.hi ≤ 1 ∧
    (if early then R.x.hi ≤ 5/16 else 5/16 ≤ R.x.lo) ∧
    0 < (denominator t (survival R.x)).lo ∧ 0 < (budgetBox t early R.x).lo)

private def tile (t : ℕ) (early : Bool) : Rectangle :=
  ⟨if early then ⟨if t = 5 then 26/100 else 0, 5/16⟩ else ⟨5/16,1⟩, pt 0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem certificate :
    (([5,6,7] : List ℕ).all fun t =>
      ([false,true] : List Bool).all fun early => Rectangle.check (accept t early) 12 (tile t early)) = true := by
  decide +kernel

/-- Scalar high near-hit bounds for six and seven records and for five
records outside the small unanimous-overlap region. -/
theorem harris_budget {t : ℕ} (ht : 5 ≤ t ∧ t ≤ 7) {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (h5 : t = 5 → 26/100 ≤ x) :
    baseCover < (t:ℝ)*unanimousBase x+nearHitLower t x := by
  let early : Bool := decide (x ≤ window)
  let R := tile t early
  have hMember : t ∈ ([5,6,7] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have hChecked := List.all_eq_true.mp (List.all_eq_true.mp certificate t hMember) early
    (by cases early <;> simp)
  have hX : R.x.Contains x := by
    unfold R tile
    by_cases he : x ≤ window
    · have h' : early = true := decide_eq_true he
      rw [if_pos h']
      refine ⟨?_,by simpa [window] using he⟩
      by_cases hh : t = 5
      · simpa [hh] using h5 hh
      · simpa [hh] using hx.1
    · have h' : early = false := decide_eq_false he
      rw [if_neg (by simp [h'])]
      exact ⟨by simpa [window] using (le_of_not_ge he),by simpa using hx.2⟩
  have hY : R.y.Contains 0 := by simpa [R,tile] using contains_pt 0
  apply sub_pos.mp
  refine Rectangle.of_check (accept t early)
    (fun x _ => 0 < (t:ℝ)*unanimousBase x+nearHitLower t x-baseCover) ?_ 12 R hChecked hX hY
  intro B hB a _ ha _
  obtain ⟨hlo,hhi,hTime,hDen,hPos⟩ := of_decide_eq_true hB
  have hTime' : if early then a ≤ window else window ≤ a := by
    generalize hb : early = b at hTime ⊢
    cases b with
    | false =>
      simp only [Bool.false_eq_true,if_false] at hTime ⊢
      have hq := (Rat.cast_le (K := ℝ)).mpr hTime
      push_cast at hq
      simpa [window] using hq.trans ha.1
    | true =>
      simp only [if_true] at hTime ⊢
      have hq := (Rat.cast_le (K := ℝ)).mpr hTime
      push_cast at hq
      simpa [window] using ha.2.trans hq
  exact (budget_sound t early ha hlo hhi hDen hTime').pos hPos

end
end SubadditiveProphet.Refined
