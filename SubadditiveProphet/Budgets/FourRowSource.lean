import SubadditiveProphet.Budgets.FourBudgetRows

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Interval
noncomputable section

/-- The rational data identifying a supporting line for a certified row. -/
structure TrialPoint where
  massUnits : Fin 15 → ℕ

def TrialPoint.mean (p : TrialPoint) (f : Fin 15 → ℚ) : ℚ :=
  (∑ j, p.massUnits j * f j) / 1024

def TrialPoint.unanimous (p : TrialPoint) : ℚ := p.mean (fun j => fourUnanimous j)

def TrialPoint.onBox (p : TrialPoint) (R : Fin 11 → Box) (j : Fin 11) : ℚ :=
  max (R j).lo (min (R j).hi (p.mean (fun z => fourFeature j z)))

structure Layer where
  types : Finset (Fin 15)
  increment : ℚ

structure FixedPair where
  pair : Fin 6
  chord : Bool

inductive RowSource where
  | pairOrder (smaller larger : Fin 6)
  | boxLower (axis : Fin 11)
  | boxUpper (axis : Fin 11)
  | budgetLayer (p : TrialPoint) (pairLower : Fin 6 → ℚ) (layers : List Layer)
  | budgetFixed (p : TrialPoint) (choices : Fin 4 → FixedPair)
  | nearHit (p : TrialPoint)

def pairAsAxis (j : Fin 6) : Fin 11 := Fin.castLE (by decide) j

def layerVertex (p : TrialPoint) (a : Layer) (z : Fin 15) : ℝ :=
  let τ : ℝ := p.mean (fun i => if i ∈ a.types then 1 else 0)
  r^4 * a.increment * (Real.exp τ*(1+indicator a.types z-τ)-1)

def fixedWeightVertex (R : Fin 11 → Box) (j : Fin 6) (z : Fin 15) : ℝ :=
  let b := R (pairAsAxis j)
  let lo : ℝ := b.lo
  let hi : ℝ := b.hi
  if lo=hi then 1-Real.exp (lo-1) else
    1-(Real.exp (lo-1)+(Real.exp (hi-1)-Real.exp (lo-1))/(hi-lo)*(fourFeature (pairAsAxis j) z-lo))

def fixedVertex (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15) : ℝ :=
  let S := eligibleTypes i choice.pair
  let τ : ℝ := p.mean (fun u => if u ∈ S then 1 else 0)
  let E := r * (Real.exp τ*(1+indicator S z-τ)-1)
  let b := R (pairAsAxis choice.pair)
  if choice.chord then
    let w := 1-Real.exp ((b.lo:ℝ)-1)
    r^3 * (w*E+c*(fixedWeightVertex R choice.pair z-w))
  else
    r^3 * ((1-Real.exp ((b.hi:ℝ)-1))*E)

def RowSource.vertex (R : Fin 11 → Box) (z : Fin 15) : RowSource → ℝ
  | .pairOrder j k => (fourFeature (pairAsAxis j) z:ℝ)-fourFeature (pairAsAxis k) z
  | .boxLower j => ((R j).lo:ℝ)-fourFeature j z
  | .boxUpper j => (fourFeature j z:ℝ)-(R j).hi
  | .budgetLayer p _ ls =>
    baseVertex R (fun j => p.onBox R j) p.unanimous z + (ls.map fun a => layerVertex p a z).sum
  | .budgetFixed p choices =>
    baseVertex R (fun j => p.onBox R j) p.unanimous z + ∑ i, fixedVertex R p i (choices i) z
  | .nearHit p => nearHitVertex R (fun j => p.onBox R j) z

def Ordered (P : Profile) : Prop :=
  (∀ j : Fin 6, P.pairOverlap j ≤ P.pairOverlap 0) ∧
  (∀ j : Fin 6, j = 2 ∨ j = 3 ∨ j = 4 → P.pairOverlap j ≤ P.pairOverlap 1)

theorem pairOrder_valid (P : Profile) (h : Ordered P) (R : Fin 11 → Box)
    {j k : Fin 6} (hjk : k=0 ∨ k=1 ∧ (j=2 ∨ j=3 ∨ j=4)) :
    P.mean (fun z => (RowSource.pairOrder j k).vertex R z) ≤ 0 := by
  unfold RowSource.vertex
  rw [P.mean_sub]
  apply sub_nonpos.mpr
  rcases hjk with rfl | ⟨rfl,hj⟩
  · exact h.1 j
  · exact h.2 j hj

theorem boxLower_valid (P : Profile) (R : Fin 11 → Box) (j : Fin 11)
    (h : (R j).Contains (P.duplicateRate j)) :
    P.mean (fun z => (RowSource.boxLower j).vertex R z) ≤ 0 := by
  unfold RowSource.vertex
  rw [P.mean_sub,P.mean_const]
  exact sub_nonpos.mpr h.1

theorem boxUpper_valid (P : Profile) (R : Fin 11 → Box) (j : Fin 11)
    (h : (R j).Contains (P.duplicateRate j)) :
    P.mean (fun z => (RowSource.boxUpper j).vertex R z) ≤ 0 := by
  unfold RowSource.vertex
  rw [P.mean_sub,P.mean_const]
  exact sub_nonpos.mpr h.2

theorem fixedWeightVertex_valid (P : Profile) (R : Fin 11 → Box) (j : Fin 6)
    (hB : (R (pairAsAxis j)).Contains (P.pairOverlap j)) :
    P.mean (fixedWeightVertex R j) ≤ P.rivalWeight j := by
  let b := R (pairAsAxis j)
  have hlo : (b.lo:ℝ) ≤ P.pairOverlap j := hB.1
  have hhi : P.pairOverlap j ≤ (b.hi:ℝ) := hB.2
  unfold fixedWeightVertex Profile.rivalWeight
  by_cases he : (b.lo:ℝ) = (b.hi:ℝ)
  · have hm : P.pairOverlap j = (b.lo:ℝ) := le_antisymm (hhi.trans_eq he.symm) hlo
    simp [b] at he hm
    simp only [he,hm,if_true,P.mean_const]
    exact le_rfl
  · have hpos := lt_of_le_of_ne (hlo.trans hhi) he
    have h := P.chord_mean (fun z => (fourFeature (pairAsAxis j) z:ℝ)) 1 hlo hhi hpos
    change Real.exp (P.pairOverlap j-1) ≤ _ at h
    simp only [b] at he
    simp only [if_neg he, P.mean_sub, P.mean_const]
    linarith only [h]

theorem fixedVertex_valid (P : Profile) (D : WeightedDates P) (R : Fin 11 → Box)
    (p : TrialPoint) (i : Fin 4) (a : FixedPair)
    (hB : (R (pairAsAxis a.pair)).Contains (P.pairOverlap a.pair))
    (hhi : (R (pairAsAxis a.pair)).hi ≤ 1) :
    P.mean (fixedVertex R p i a) ≤ r^3 * ∑ z, D.weight z * P.bestWeight z i := by
  let b := R (pairAsAxis a.pair)
  let lo := 1-Real.exp ((b.hi:ℝ)-1)
  let hi := 1-Real.exp ((b.lo:ℝ)-1)
  let τ := ((p.mean (fun z => if z ∈ eligibleTypes i a.pair then 1 else 0)):ℝ)
  have h0 : 0 ≤ lo := by
    unfold lo
    apply sub_nonneg.mpr (Real.exp_le_one_iff.mpr _)
    exact sub_nonpos.mpr (by exact_mod_cast hhi)
  have hlow : lo ≤ P.rivalWeight a.pair := by
    unfold lo Profile.rivalWeight
    exact sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right hB.2 1)) _
  have hhigh : P.rivalWeight a.pair ≤ hi := by
    unfold hi Profile.rivalWeight
    exact sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right hB.1 1)) _
  have h := P.fixed_pair_affine_lower D i a.pair τ lo hi (fixedWeightVertex R a.pair)
    h0 hlow hhigh (fixedWeightVertex_valid P R a.pair hB)
  have hr : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  unfold fixedVertex
  by_cases hc : a.chord = true
  · simp only [hc,if_true,P.mean_mul]
    exact mul_le_mul_of_nonneg_left h.2 hr
  · simp only [if_neg hc]
    rw [P.mean_mul]
    exact mul_le_mul_of_nonneg_left h.1 hr

private theorem TrialPoint.unanimous_nonneg (p : TrialPoint) : 0 ≤ (p.unanimous:ℝ) := by
  apply Rat.cast_nonneg.mpr
  unfold TrialPoint.unanimous TrialPoint.mean
  positivity

theorem budgetFixed_valid (P : Profile) (D : WeightedDates P) (R : Fin 11 → Box)
    (p : TrialPoint) (choices : Fin 4 → FixedPair) (hB : ∀ j, (R j).Contains (P.duplicateRate j))
    (hhi : ∀ j : Fin 6, (R (pairAsAxis j)).hi ≤ 1) :
    P.mean (fun z => (RowSource.budgetFixed p choices).vertex R z) ≤ P.baseFour+P.premium D := by
  unfold RowSource.vertex
  rw [P.mean_add,P.mean_sum]
  apply add_le_add (P.baseVertex_lower R _ _ p.unanimous_nonneg hB)
  have h := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ =>
    fixedVertex_valid P D R p i (choices i) (hB _) (hhi _))
  apply h.trans_eq
  unfold Profile.premium
  rw [← mul_sum,sum_comm]
  simp only [mul_sum]

def lowerBestWeight (w : Fin 6 → ℚ) (p : Fin 15) (i : Fin 4) : ℚ :=
  (insert 0 ((fourEligible p i).image w)).max' (insert_nonempty ..)

theorem lowerBest_le (P : Profile) (w : Fin 6 → ℚ) (p : Fin 15) (i : Fin 4)
    (hw : ∀ j, (w j:ℝ) ≤ P.rivalWeight j) :
    (lowerBestWeight w p i:ℝ) ≤ P.bestWeight p i := by
  unfold lowerBestWeight
  have hm := max'_mem (insert (0:ℚ) ((fourEligible p i).image w)) (insert_nonempty ..)
  rcases mem_insert.mp hm with h | h
  · rw [h,Rat.cast_zero]
    exact P.bestWeight_nonneg p i
  · obtain ⟨j,hj,he⟩ := mem_image.mp h
    rw [← he]
    exact (hw j).trans (P.rival_le_best hj)

def LayerDataValid (w : Fin 6 → ℚ) (ls : List Layer) : Prop :=
  (∀ L ∈ ls, 0 ≤ L.increment) ∧
  (∀ p : Fin 15, (ls.map fun L => if p ∈ L.types then L.increment else 0).sum ≤
    ∑ i, lowerBestWeight w p i)

private theorem sum_map_fin {α : Type} (xs : List α) (f : α → ℝ) :
    (xs.map f).sum = ∑ j : Fin xs.length, f xs[j.val] := by
  have h := congrArg (fun ys : List α => (ys.map f).sum) (List.ofFn_getElem (xs := xs))
  rw [List.map_ofFn,List.sum_ofFn] at h
  exact h.symm

theorem budgetLayer_valid (P : Profile) (D : WeightedDates P) (R : Fin 11 → Box)
    (p : TrialPoint) (w : Fin 6 → ℚ) (ls : List Layer)
    (hB : ∀ j, (R j).Contains (P.duplicateRate j))
    (hd : LayerDataValid w ls) (hw : ∀ j, (w j:ℝ) ≤ P.rivalWeight j) :
    P.mean (fun z => (RowSource.budgetLayer p w ls).vertex R z) ≤ P.baseFour+P.premium D := by
  let L (j : Fin ls.length) := ls[j.val]
  let S (j : Fin ls.length) := (L j).types
  let d (j : Fin ls.length) : ℝ := (L j).increment
  let t (j : Fin ls.length) : ℝ := p.mean (fun u => if u ∈ S j then 1 else 0)
  have hd0 (j : Fin ls.length) : 0 ≤ d j := by
    exact Rat.cast_nonneg.mpr (hd.1 (L j) (List.getElem_mem ..))
  have hpoint (u : Fin 15) : ∑ j, d j*indicator (S j) u ≤ ∑ i, P.bestWeight u i := by
    calc
      _ = ((ls.map fun X => if u ∈ X.types then X.increment else 0).sum : ℝ) := by
        rw [sum_map_fin]
        apply sum_congr rfl
        intro j _
        by_cases hj : u ∈ S j <;> simp [S,L,d,indicator,hj]
      _ ≤ (∑ i, ((lowerBestWeight w u i):ℝ)) := by
        have h := (Rat.cast_le (K := ℝ)).mpr (hd.2 u)
        push_cast at h
        simpa [List.map_map,Function.comp_def,apply_ite] using h
      _ ≤ _ := sum_le_sum (fun i _ => lowerBest_le P w u i hw)
  unfold RowSource.vertex
  rw [P.mean_add]
  apply add_le_add (P.baseVertex_lower R _ _ p.unanimous_nonneg hB)
  have h := P.layer_premium_lower D S d t hd0 hpoint
  simp only [sum_map_fin]
  exact h

end
end SubadditiveProphet.Budgets.FourRecords
