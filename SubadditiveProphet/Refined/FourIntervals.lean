import SubadditiveProphet.Refined.FourRows
import SubadditiveProphet.Refined.FourThirdInterval
import SubadditiveProphet.Budgets.FourRowIntervals

namespace SubadditiveProphet.Refined
open Finset Construction Budgets.FourRecords Budgets.Interval Box

def refinedSumBox {n : ℕ} (boxes : Fin n → Box) : Box :=
  (List.ofFn boxes).foldr Box.add (pt 0)

theorem refinedSumBox_contains {n : ℕ} {boxes : Fin n → Box} {f : Fin n → ℝ}
    (h : ∀ i, (boxes i).Contains (f i)) : (refinedSumBox boxes).Contains (∑ i, f i) := by
  have h' (xs : List (Fin n)) :
      ((xs.map boxes).foldr Box.add (pt 0)).Contains ((xs.map f).sum) := by
    induction xs with
    | nil => simpa using contains_pt 0
    | cons x xs ih => exact (h x).add ih
  have hs := h' (List.ofFn id)
  simpa [refinedSumBox, List.map_ofFn, List.sum_ofFn] using hs

def earlyPremiumFactorBox : Box :=
  (pt (21/16)).mul ((pt 1).add (((pt (5/16)).mul ((pt 1).sub ((pt (21/16)).mul rBox))).div cBox))

theorem earlyPremiumFactorBox_contains : earlyPremiumFactorBox.Contains earlyPremiumFactor := by
  have hF : (pt (21/16)).Contains earlyFactor := by norm_num [Box.Contains, Box.pt, earlyFactor, window]
  have hT : (pt (5/16)).Contains window := by norm_num [Box.Contains, Box.pt, window]
  have hc : 0 < cBox.lo := by decide +kernel
  have h := hF.mul ((contains_pt 1).add ((hT.mul ((contains_pt 1).sub (hF.mul r_enclosed))).div c_enclosed hc))
  simpa [earlyPremiumFactorBox,earlyPremiumFactor] using h

def premiumIntegralBox : Box := cBox.add
  ((earlyPremiumFactorBox.sub (pt 1)).mul ((pt 1).sub eBox))

theorem premiumIntegralBox_contains : premiumIntegralBox.Contains premiumIntegral := by
  simpa [premiumIntegralBox,premiumIntegral] using c_enclosed.add
    ((earlyPremiumFactorBox_contains.sub (contains_pt 1)).mul ((contains_pt 1).sub early_survival_enclosed))

def recordBaseBox (x : ℚ) : Box :=
  let e := dyadicExpPoint (-x)
  let A := if x ≤ 5/16 then
    (basicIntegralBox (pt (21/16)) e eBox).add (basicIntegralBox (pt 1) eBox rBox)
    else basicIntegralBox (pt 1) e rBox
  ((baseOpeningBox.sub cBox).add A).add ((((pt (13/20)).mul (rBox.pow 3)).mul (pt x)).mul (e.sub rBox))

theorem recordBaseBox_contains (x : ℚ) : (recordBaseBox x).Contains (recordBase x) := by
  have hF : (pt (21/16)).Contains earlyFactor := by norm_num [Box.Contains, Box.pt, earlyFactor, window]
  have he : (dyadicExpPoint (-x)).Contains (Real.exp (-(x:ℝ))) := by simpa using dyadicExpPoint_contains (-x)
  have hγ : (pt (13/20)).Contains unanimousSlope := by norm_num [Box.Contains, Box.pt, unanimousSlope]
  have hbonus := (((hγ.mul (r_enclosed.pow 3)).mul (contains_pt x)).mul (he.sub r_enclosed))
  have hA := base_opening_enclosed.sub c_enclosed
  simp only [recordBaseBox, recordBase, largeRecordBase]
  by_cases hx : x ≤ 5/16
  · have hx' : (x:ℝ) ≤ window := by simpa [window] using (Rat.cast_le (K := ℝ)).mpr hx
    by_cases heq : Real.exp (-(x:ℝ)) = earlySurvival
    · rw [if_pos hx, if_pos heq.le, heq]
      have h := (hA.add ((basic_integral_enclosed hF (heq ▸ he) early_survival_enclosed).add
        (basic_integral_enclosed (contains_pt 1) early_survival_enclosed r_enclosed))).add (heq ▸ hbonus)
      simpa [basicRebateIntegral] using h
    · have hle : earlySurvival ≤ Real.exp (-(x:ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hx')
      have h' : ¬ Real.exp (-(x:ℝ)) ≤ earlySurvival := by
        exact not_le.mpr (lt_of_le_of_ne hle (fun h => heq h.symm))
      rw [if_pos hx,if_neg h']
      simpa using (hA.add ((basic_integral_enclosed hF he early_survival_enclosed).add
        (basic_integral_enclosed (contains_pt 1) early_survival_enclosed r_enclosed))).add hbonus
  · have hxQ : (5/16 : ℚ) ≤ x := le_of_not_ge hx
    have hx' : window ≤ (x:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hxQ
      simpa [window] using h
    have h' : Real.exp (-(x:ℝ)) ≤ earlySurvival := Real.exp_le_exp.mpr (neg_le_neg hx')
    rw [if_neg hx,if_pos h']
    simpa using (hA.add (basic_integral_enclosed (contains_pt 1) he r_enclosed)).add hbonus

def recordSlopeBox (x : ℚ) : Box :=
  let a := if x ≤ 5/16 then pt (21/16) else pt 1
  let e := dyadicExpPoint (-x)
  let left := (((a.mul (rBox.pow 3)).mul e).mul ((pt 2).sub ((a.mul rBox).mul e))).neg
  left.add (((pt (13/20)).mul (rBox.pow 3)).mul ((e.sub rBox).sub ((pt x).mul e)))

theorem recordSlopeBox_contains (x : ℚ) : (recordSlopeBox x).Contains (recordSlope x) := by
  have ha : (if x ≤ (5/16 : ℚ) then pt (21/16) else pt 1).Contains
      (if (x : ℝ) ≤ window then earlyFactor else 1) := by
    by_cases hx : x ≤ 5/16
    · have hx' : (x:ℝ) ≤ window := by simpa [window] using (Rat.cast_le (K := ℝ)).mpr hx
      rw [if_pos hx,if_pos hx']
      norm_num [Box.Contains,Box.pt,earlyFactor,window]
    · have hx' : ¬ (x:ℝ) ≤ window := fun h => hx ((Rat.cast_le (K := ℝ)).mp (by simpa [window] using h))
      rw [if_neg hx,if_neg hx']
      norm_num [Box.Contains,Box.pt]
  have he : (dyadicExpPoint (-x)).Contains (Real.exp (-(x:ℝ))) := by simpa using dyadicExpPoint_contains (-x)
  have hγ : (pt (13/20)).Contains unanimousSlope := by norm_num [Box.Contains,Box.pt,unanimousSlope]
  have h := ((((ha.mul (r_enclosed.pow 3)).mul he).mul ((contains_pt 2).sub ((ha.mul r_enclosed).mul he))).neg).add
    ((hγ.mul (r_enclosed.pow 3)).mul ((he.sub r_enclosed).sub ((contains_pt x).mul he)))
  simpa [recordSlopeBox,recordSlope,smoothSlope] using h

def refinedBaseBox (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) : Box :=
  let bb := (pt 4).mul ((recordBaseBox a).add ((recordSlopeBox a).mul ((pt (fourUnanimous z)).sub (pt a))))
  (bb.add (((pt 1).sub ((pt 4).mul rBox)).sub baseCoverBox)).add
    (refinedSumBox (fun j => weightedExpBox B t j z))

theorem refinedBaseBox_contains (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15)
    (hB : ∀ j, (B j).lo ≤ (B j).hi) :
    (refinedBaseBox B t a z).Contains (refinedBaseVertex B (fun j => t j) a z) := by
  have he := (recordBaseBox_contains a).add
    ((recordSlopeBox_contains a).mul ((contains_pt (fourUnanimous z)).sub (contains_pt a)))
  have h := (((contains_pt 4).mul he).add
    (((contains_pt 1).sub ((contains_pt 4).mul r_enclosed)).sub base_cover_enclosed)).add
    (refinedSumBox_contains (fun j => weightedExpBox_contains B t hB j z))
  simpa [refinedBaseBox,refinedBaseVertex] using h

def indicatorRational (S : Finset (Fin 15)) (p : Fin 15) : ℚ :=
  if p ∈ S then 1 else 0

theorem indicatorRational_cast (S : Finset (Fin 15)) (p : Fin 15) :
    (indicatorRational S p : ℝ) = indicator S p := by
  unfold indicatorRational indicator
  split_ifs <;> norm_num

def premiumAffineBox (S : Finset (Fin 15)) (t : ℚ) (p : Fin 15) : Box :=
  let e := (rBox.mul (dyadicExpPoint t)).mul (((pt 1).add (pt (indicatorRational S p))).sub (pt t))
  let main := e.sub (rBox)
  if 1-5/16 < t then
    main.add ((earlyPremiumFactorBox.sub (pt 1)).mul (e.sub eBox))
  else main

theorem premiumAffineBox_contains (S : Finset (Fin 15)) (t : ℚ) (p : Fin 15) :
    (premiumAffineBox S t p).Contains (premiumAffine S t p) := by
  have hE := (r_enclosed.mul (dyadicExpPoint_contains t)).mul
    (((contains_pt 1).add (contains_pt (indicatorRational S p))).sub (contains_pt t))
  have hE' : ((rBox.mul (dyadicExpPoint t)).mul (((pt 1).add (pt (indicatorRational S p))).sub (pt t))).Contains
      (r*Real.exp t*(1+indicator S p-t)) := by
    simpa [indicatorRational_cast] using hE
  have hM := hE'.sub r_enclosed
  simp only [premiumAffineBox,premiumAffine]
  by_cases h : 1-5/16 < t
  · have h' : 1-window < (t:ℝ) := by simpa [window] using (Rat.cast_lt (K := ℝ)).mpr h
    rw [if_pos h,if_pos h']
    simpa using hM.add ((earlyPremiumFactorBox_contains.sub (contains_pt 1)).mul (hE'.sub early_survival_enclosed))
  · have h' : ¬ 1-window < (t:ℝ) := fun hx => h ((Rat.cast_lt (K := ℝ)).mp (by simpa [window] using hx))
    rw [if_neg h,if_neg h',add_zero]
    exact hM

def singletonAffineBox (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) (p : Fin 15) : Box :=
  let f (i : Fin 4) :=
    let q := trials i
    let defic := (∑ j, max 0 (q-rates j))/16
    q*(if i.val+1 ≤ singletonCount p then 1 else 0)-defic
  (rBox.pow 3).mul (pt (∑ j, f j))

theorem singletonAffineBox_contains (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) (p : Fin 15) :
    (singletonAffineBox rates trials p).Contains
      (singletonAffine (fun i => rates i) (fun j => trials j) p) := by
  let f (i : Fin 4) : ℚ :=
    let q := trials i
    let defic := (∑ j, max 0 (q-rates j))/16
    q*(if i.val+1 ≤ singletonCount p then 1 else 0)-defic
  have hf (i : Fin 4) : (f i:ℝ) = (trials i:ℝ)*singletonLevel i p -
      rateDeficit (fun j => rates j) (trials i) := by
    unfold f singletonLevel rateDeficit
    push_cast
    split_ifs <;> norm_num
  have h := (r_enclosed.pow 3).mul (contains_pt (∑ j, f j))
  unfold singletonAffineBox singletonAffine
  change _ ≤ _ ∧ _ ≤ _ at h ⊢
  push_cast at h
  simp only [hf] at h
  exact h

def refinedLayerBox (p : TrialPoint) (L : Layer) (z : Fin 15) : Box :=
  let τ := p.mean (indicatorRational L.types)
  ((rBox.pow 3).mul (pt L.increment)).mul (premiumAffineBox L.types τ z)

theorem refinedLayerBox_contains (p : TrialPoint) (L : Layer) (z : Fin 15) :
    (refinedLayerBox p L z).Contains (refinedLayerVertex p L z) :=
  ((r_enclosed.pow 3).mul (contains_pt L.increment)).mul (premiumAffineBox_contains L.types _ z)

def refinedFixedWeightBox (R : Fin 11 → Box) (j : Fin 6) (z : Fin 15) : Box :=
  let b := R (pairAsAxis j)
  let elo := dyadicExpPoint (b.lo-1)
  if b.lo=b.hi then (pt 1).sub elo
  else
    let ehi := dyadicExpPoint (b.hi-1)
    (pt 1).sub (elo.add (((ehi.sub elo).div (pt (b.hi-b.lo))).mul (pt ((fourFeature (pairAsAxis j) z:ℚ)-b.lo))))

theorem refinedFixedWeightBox_contains (R : Fin 11 → Box) (j : Fin 6) (z : Fin 15)
    (hR : (R (pairAsAxis j)).lo ≤ (R (pairAsAxis j)).hi) :
    (refinedFixedWeightBox R j z).Contains (fixedWeightVertex R j z) := by
  let b := R (pairAsAxis j)
  have hlo := dyadicExpPoint_contains (b.lo-1)
  unfold refinedFixedWeightBox fixedWeightVertex
  by_cases hx : b.lo = b.hi
  · have hx' : (b.lo:ℝ) = b.hi := congrArg (fun q : ℚ => (q:ℝ)) hx
    simp only [b] at hx hx'
    rw [if_pos hx,if_pos hx']
    simpa [b] using (contains_pt 1).sub hlo
  · have hx' : ¬ (b.lo:ℝ) = b.hi := fun h => hx (Rat.cast_injective h)
    have hgap : 0 < b.hi-b.lo := sub_pos.mpr (lt_of_le_of_ne hR hx)
    have hhi := dyadicExpPoint_contains (b.hi-1)
    have hf := (contains_pt 1).sub (hlo.add (((hhi.sub hlo).div
        (contains_pt (b.hi-b.lo)) (by simpa [Box.pt] using hgap)).mul
        (contains_pt ((fourFeature (pairAsAxis j) z:ℚ)-b.lo))))
    simp only [b] at hx hx'
    rw [if_neg hx,if_neg hx']
    simpa [b] using hf

def refinedFixedBox (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15) : Box :=
  let S := eligibleTypes i choice.pair
  let τ := p.mean (indicatorRational S)
  let E := premiumAffineBox S τ z
  let b := R (pairAsAxis choice.pair)
  (rBox.pow 3).mul
    (if choice.chord then
      let w := (pt 1).sub (dyadicExpPoint (b.lo-1))
      (w.mul E).add (premiumIntegralBox.mul ((refinedFixedWeightBox R choice.pair z).sub w))
    else ((pt 1).sub (dyadicExpPoint (b.hi-1))).mul E)

theorem refinedFixedBox_contains (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15)
    (hR : (R (pairAsAxis choice.pair)).lo ≤ (R (pairAsAxis choice.pair)).hi) :
    (refinedFixedBox R p i choice z).Contains (refinedFixedVertex R p i choice z) := by
  let b := R (pairAsAxis choice.pair)
  have hη : indicatorRational (eligibleTypes i choice.pair) =
      (fun u => if u ∈ eligibleTypes i choice.pair then 1 else 0) := rfl
  have h := premiumAffineBox_contains (eligibleTypes i choice.pair) (p.mean (indicatorRational (eligibleTypes i choice.pair))) z
  simp only [refinedFixedBox,refinedFixedVertex]
  by_cases hc : choice.chord = true
  · rw [if_pos hc,if_pos hc]
    have hw := (contains_pt 1).sub (dyadicExpPoint_contains (b.lo-1))
    have h' := (r_enclosed.pow 3).mul ((hw.mul h).add
      (premiumIntegralBox_contains.mul ((refinedFixedWeightBox_contains R choice.pair z hR).sub hw)))
    simpa only [b,Rat.cast_sub,Rat.cast_one,hη] using h'
  · rw [if_neg hc,if_neg hc]
    have hw := (contains_pt 1).sub (dyadicExpPoint_contains (b.hi-1))
    simpa only [b,Rat.cast_sub,Rat.cast_one,hη] using (r_enclosed.pow 3).mul (hw.mul h)

def refinedVertexBox (R : Fin 11 → Box) (z : Fin 15) : RefinedRowSource → Box
  | .pairOrder j k => pt ((fourFeature (pairAsAxis j) z:ℚ)-fourFeature (pairAsAxis k) z)
  | .boxLower j => pt ((R j).lo-fourFeature j z)
  | .boxUpper j => pt ((fourFeature j z:ℚ)-(R j).hi)
  | .budgetLayer p _ ls rates trials =>
    ((refinedBaseBox R (fun j => p.onBox R j) p.unanimous z).add
      ((ls.map fun L => refinedLayerBox p L z).foldr Box.add (pt 0))).add
        (singletonAffineBox rates trials z)
  | .budgetFixed p choices rates trials =>
    ((refinedBaseBox R (fun j => p.onBox R j) p.unanimous z).add
      (refinedSumBox (fun i => refinedFixedBox R p i (choices i) z))).add
        (singletonAffineBox rates trials z)

theorem refinedVertexBox_contains (R : Fin 11 → Box) (z : Fin 15) (s : RefinedRowSource)
    (hR : ∀ j, (R j).lo ≤ (R j).hi) :
    (refinedVertexBox R z s).Contains (s.vertex R z) := by
  cases s with
  | pairOrder j k =>
    simpa [refinedVertexBox,RefinedRowSource.vertex,RowSource.vertex] using
      contains_pt ((fourFeature (pairAsAxis j) z:ℚ)-fourFeature (pairAsAxis k) z)
  | boxLower j =>
    simpa [refinedVertexBox,RefinedRowSource.vertex,RowSource.vertex] using
      contains_pt ((R j).lo-fourFeature j z)
  | boxUpper j =>
    simpa [refinedVertexBox,RefinedRowSource.vertex,RowSource.vertex] using
      contains_pt ((fourFeature j z:ℚ)-(R j).hi)
  | budgetLayer p _ ls rates trials =>
    have h (layers : List Layer) :
        ((layers.map fun L => refinedLayerBox p L z).foldr Box.add (pt 0)).Contains
          ((layers.map fun L => refinedLayerVertex p L z).sum) := by
      induction layers with
      | nil => simpa using contains_pt 0
      | cons a as ih => exact (refinedLayerBox_contains p a z).add ih
    exact (((refinedBaseBox_contains R _ _ z hR).add (h ls))).add (singletonAffineBox_contains rates trials z)
  | budgetFixed p choices rates trials =>
    have h := refinedSumBox_contains (fun i => refinedFixedBox_contains R p i (choices i) z (hR _))
    exact ((refinedBaseBox_contains R _ _ z hR).add h).add (singletonAffineBox_contains rates trials z)

end SubadditiveProphet.Refined
