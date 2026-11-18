import SubadditiveProphet.Budgets.FourLookup
import SubadditiveProphet.Budgets.DyadicExponential
import SubadditiveProphet.Budgets.AdditionalIntervals

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Interval

private def sumList (xs : List Box) : Box := xs.foldr Box.add (Box.pt 0)

private theorem sumList_contains {α : Type} (xs : List α) (b : α → Box) (f : α → ℝ)
    (h : ∀ a ∈ xs, (b a).Contains (f a)) : (sumList (xs.map b)).Contains (xs.map f).sum := by
  induction xs with
  | nil => simpa only [List.map_nil,List.sum_nil,sumList,List.foldr_nil,Rat.cast_zero] using Box.contains_pt 0
  | cons a xs ih => exact (h a List.mem_cons_self).add (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

private def sumBox (n : ℕ) (b : Fin n → Box) : Box := sumList ((List.finRange n).map b)

private theorem sumBox_contains {n : ℕ} (b : Fin n → Box) (f : Fin n → ℝ)
    (h : ∀ i, (b i).Contains (f i)) : (sumBox n b).Contains (∑ i, f i) := by
  have he := sumList_contains (List.finRange n) b f (fun a _ => h a)
  simpa only [sumBox, ← List.ofFn_eq_map, List.sum_ofFn] using he

private def expPoint (x : ℚ) : Box := Box.dyadicExpPoint x

private theorem expPoint_contains (x : ℚ) : (expPoint x).Contains (Real.exp (x:ℝ)) :=
  Box.dyadicExpPoint_contains x

private def chordBox (lo hi offset value : ℚ) : Box :=
  let l := expPoint (lo-offset)
  let h := expPoint (hi-offset)
  l.add (((h.sub l).div (Box.pt (hi-lo))).mul (Box.pt (value-lo)))

private theorem chordBox_contains {lo hi offset value : ℚ} (h : lo < hi) :
    (chordBox lo hi offset value).Contains
      (Real.exp ((lo:ℝ)-offset)+(Real.exp ((hi:ℝ)-offset)-Real.exp ((lo:ℝ)-offset))/((hi:ℝ)-lo)*((value:ℝ)-lo)) := by
  have hl := expPoint_contains (lo-offset)
  have hh := expPoint_contains (hi-offset)
  have hf := Box.contains_pt (hi-lo)
  have hv := Box.contains_pt (value-lo)
  push_cast at hl hh hf hv
  exact hl.add (((hh.sub hl).div hf (sub_pos.mpr h)).mul hv)

def weightedExpBox (B : Fin 11 → Box) (t : Fin 11 → ℚ) (j : Fin 11) (z : Fin 15) : Box :=
  let n : ℚ := (fourSubsets j).card
  let v : ℚ := fourFeature j z
  let lo := (B j).lo
  let hi := (B j).hi
  if positiveSign j then (expPoint (t j-n)).mul (Box.pt (1+v-t j))
  else if lo=hi then (expPoint (lo-n)).neg
  else (chordBox lo hi n v).neg

theorem weightedExpBox_contains (B : Fin 11 → Box) (t : Fin 11 → ℚ)
    (h : ∀ j, (B j).lo ≤ (B j).hi) (j : Fin 11) (z : Fin 15) :
    (weightedExpBox B t j z).Contains (weightedExpVertex B (fun j => (t j:ℝ)) j z) := by
  unfold weightedExpBox weightedExpVertex
  dsimp only
  by_cases hs : positiveSign j = true
  · have he := (expPoint_contains (t j-(fourSubsets j).card)).mul
      (Box.contains_pt (1+(fourFeature j z:ℚ)-t j))
    push_cast at he
    simpa only [if_pos hs] using he
  simp only [if_neg hs]
  by_cases hz : (B j).lo = (B j).hi
  · have he := (expPoint_contains ((B j).lo-(fourSubsets j).card)).neg
    push_cast at he
    have hZ : ((B j).lo:ℝ) = ((B j).hi:ℝ) := congrArg (fun a : ℚ => (a:ℝ)) hz
    simpa only [if_pos hz,if_pos hZ] using he
  · have hZ : ((B j).lo:ℝ) ≠ ((B j).hi:ℝ) := fun he => hz (Rat.cast_injective he)
    simp only [if_neg hz,if_neg hZ]
    exact (chordBox_contains (offset := (fourSubsets j).card) (value := fourFeature j z)
      (lt_of_le_of_ne (h j) hz)).neg

private def fixedWeightBox (R : Fin 11 → Box) (j : Fin 6) (z : Fin 15) : Box :=
  let b := R (pairAsAxis j)
  (Box.pt 1).sub (if b.lo=b.hi then expPoint (b.lo-1)
    else chordBox b.lo b.hi 1 (fourFeature (pairAsAxis j) z))

private theorem fixedWeightBox_contains {R : Fin 11 → Box} {j : Fin 6} {z : Fin 15}
    (h : (R (pairAsAxis j)).lo ≤ (R (pairAsAxis j)).hi) :
    (fixedWeightBox R j z).Contains (fixedWeightVertex R j z) := by
  let b := R (pairAsAxis j)
  unfold fixedWeightBox fixedWeightVertex
  by_cases he : b.lo=b.hi
  · have hq := (Box.contains_pt 1).sub (expPoint_contains (b.hi-1))
    push_cast at hq
    simpa [he,b] using hq
  · have he' : (b.lo:ℝ) ≠ (b.hi:ℝ) := by exact_mod_cast he
    simp only [if_neg he,if_neg he',b] at *
    have hq := (Box.contains_pt 1).sub (chordBox_contains (offset := 1)
      (value := fourFeature (pairAsAxis j) z) (lt_of_le_of_ne h he))
    simpa using hq

private def prefixBox (a : ℚ) : Box :=
  let e := expPoint (-a)
  (((Box.pt 2).mul (rI.pow 3)).mul ((Box.pt 1).sub e)).sub
    (((rI.pow 4).mul (Box.pt (1/2))).mul ((Box.pt 1).sub (e.mul e)))

private theorem prefixBox_contains (a : ℚ) : (prefixBox a).Contains (rebatePrefix (a:ℝ)) := by
  have he := expPoint_contains (-a)
  push_cast at he
  have h := (((Box.contains_pt 2).mul (r_in.pow 3)).mul ((Box.contains_pt 1).sub he)).sub
    (((r_in.pow 4).mul (Box.contains_pt (1/2))).mul ((Box.contains_pt 1).sub (he.mul he)))
  simpa [prefixBox,rebatePrefix,div_eq_mul_inv] using h

private def densityBox (a : ℚ) : Box :=
  let e := expPoint (-a)
  ((rI.pow 3).mul e).mul ((Box.pt 2).sub (rI.mul e))

private theorem densityBox_contains (a : ℚ) : (densityBox a).Contains (rebateDensity (a:ℝ)) := by
  have he := expPoint_contains (-a)
  push_cast at he
  simpa [densityBox,rebateDensity] using ((r_in.pow 3).mul he).mul ((Box.contains_pt 2).sub (r_in.mul he))

def baseBox (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) : Box :=
  let u : ℚ := fourUnanimous z
  let tangent := (prefixBox a).add ((densityBox a).mul (Box.pt (u-a)))
  let credit := (((uI.sub cI).add zI).add hI).sub (tangent.add (jMaxI.mul (Box.pt u)))
  let constant := ((Box.pt 1).sub ((Box.pt 4).mul rI)).sub gI
  (((Box.pt 4).mul credit).add constant).add (sumBox 11 (fun j => weightedExpBox B t j z))

theorem baseBox_contains (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15)
    (hB : ∀ j, (B j).lo ≤ (B j).hi) :
    (baseBox B t a z).Contains (baseVertex B (fun j => (t j:ℝ)) (a:ℝ) z) := by
  have hu := Box.contains_pt (fourUnanimous z)
  have hra := Box.contains_pt ((fourUnanimous z:ℚ)-a)
  push_cast at hu hra
  have ht := (prefixBox_contains a).add ((densityBox_contains a).mul hra)
  have hcredit := (((u_in.sub c_in).add z_in).add h_in).sub (ht.add (jMax_in.mul hu))
  have hconst := ((Box.contains_pt 1).sub ((Box.contains_pt 4).mul r_in)).sub g_in
  have hsum := sumBox_contains _ _ (fun j => weightedExpBox_contains B t hB j z)
  have he := (((Box.contains_pt 4).mul hcredit).add hconst).add hsum
  convert he using 1
  all_goals try simp [baseBox,baseVertex]
  all_goals ring

def nearBox (B : Fin 11 → Box) (t : Fin 11 → ℚ) (z : Fin 15) : Box :=
  (gI.sub (Box.pt (4*(27/10000+22/10^7)+1))).add
    (sumBox 11 fun j => (Box.pt ((fourSubsets j).card-1 : ℚ)).mul (weightedExpBox B t j z))

theorem nearBox_contains (B : Fin 11 → Box) (t : Fin 11 → ℚ) (z : Fin 15)
    (hB : ∀ j, (B j).lo ≤ (B j).hi) :
    (nearBox B t z).Contains (nearHitVertex B (fun j => (t j:ℝ)) z) := by
  have hsum := sumBox_contains _ _ (fun j =>
    (Box.contains_pt ((fourSubsets j).card-1 : ℚ)).mul (weightedExpBox_contains B t hB j z))
  have he := (g_in.sub (Box.contains_pt (4*(27/10000+22/10^7)+1))).add hsum
  convert he using 1
  all_goals try simp [nearBox,nearHitVertex,beta]
  all_goals ring

private def indicatorQ (S : Finset (Fin 15)) (z : Fin 15) : ℚ := if z ∈ S then 1 else 0

private theorem indicatorQ_real (S : Finset (Fin 15)) (z : Fin 15) :
    (indicatorQ S z : ℝ) = indicator S z := by
  unfold indicatorQ indicator
  split_ifs <;> norm_num

private def tangentBox (p : TrialPoint) (S : Finset (Fin 15)) (z : Fin 15) : Box :=
  let a := p.mean (indicatorQ S)
  ((expPoint a).mul (Box.pt (1+indicatorQ S z-a))).sub (Box.pt 1)

private theorem tangentBox_contains (p : TrialPoint) (S : Finset (Fin 15)) (z : Fin 15) :
    (tangentBox p S z).Contains
      (Real.exp (p.mean (indicatorQ S) : ℝ)*(1+indicator S z-(p.mean (indicatorQ S) : ℝ))-1) := by
  have hq := Box.contains_pt (1+indicatorQ S z-p.mean (indicatorQ S))
  have ho := Box.contains_pt 1
  push_cast [indicatorQ_real] at hq ho
  simpa only [tangentBox,Rat.cast_one] using ((expPoint_contains (p.mean (indicatorQ S))).mul hq).sub ho

def layerBox (p : TrialPoint) (a : Layer) (z : Fin 15) : Box :=
  ((rI.pow 4).mul (Box.pt a.increment)).mul (tangentBox p a.types z)

theorem layerBox_contains (p : TrialPoint) (a : Layer) (z : Fin 15) :
    (layerBox p a z).Contains (layerVertex p a z) :=
  ((r_in.pow 4).mul (Box.contains_pt a.increment)).mul (tangentBox_contains p a.types z)

def fixedBox (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15) : Box :=
  let b := R (pairAsAxis choice.pair)
  let E := rI.mul (tangentBox p (eligibleTypes i choice.pair) z)
  (rI.pow 3).mul (if choice.chord then
    let w := (Box.pt 1).sub (expPoint (b.lo-1))
    (w.mul E).add (cI.mul ((fixedWeightBox R choice.pair z).sub w))
  else ((Box.pt 1).sub (expPoint (b.hi-1))).mul E)

theorem fixedBox_contains (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15)
    (h : (R (pairAsAxis choice.pair)).lo ≤ (R (pairAsAxis choice.pair)).hi) :
    (fixedBox R p i choice z).Contains (fixedVertex R p i choice z) := by
  let b := R (pairAsAxis choice.pair)
  have hE := r_in.mul (tangentBox_contains p (eligibleTypes i choice.pair) z)
  rw [show indicatorQ (eligibleTypes i choice.pair) =
    (fun u => if u ∈ eligibleTypes i choice.pair then 1 else 0) from rfl] at hE
  unfold fixedBox fixedVertex
  split_ifs with hb
  · have he := expPoint_contains (b.lo-1)
    push_cast at he
    have hw := (Box.contains_pt 1).sub he
    have hf := (r_in.pow 3).mul ((hw.mul hE).add (c_in.mul ((fixedWeightBox_contains (z := z) h).sub hw)))
    simpa [b,indicatorQ] using hf
  · have he := expPoint_contains (b.hi-1)
    push_cast at he
    have hf := (r_in.pow 3).mul (((Box.contains_pt 1).sub he).mul hE)
    simpa [b,indicatorQ] using hf

def vertexBox (R : Fin 11 → Box) (z : Fin 15) : RowSource → Box
  | .pairOrder j k => Box.pt ((fourFeature (pairAsAxis j) z:ℚ)-(fourFeature (pairAsAxis k) z:ℚ))
  | .boxLower j => Box.pt ((R j).lo-fourFeature j z)
  | .boxUpper j => Box.pt ((fourFeature j z:ℚ)-(R j).hi)
  | .budgetLayer p _ ls =>
    (baseBox R (p.onBox R) p.unanimous z).add (sumList (ls.map fun a => layerBox p a z))
  | .budgetFixed p choices =>
    (baseBox R (p.onBox R) p.unanimous z).add (sumBox 4 fun i => fixedBox R p i (choices i) z)
  | .nearHit p => nearBox R (p.onBox R) z

theorem vertexBox_contains (R : Fin 11 → Box) (z : Fin 15) (v : RowSource)
    (hR : ∀ j, (R j).lo ≤ (R j).hi) : (vertexBox R z v).Contains (v.vertex R z) := by
  cases v with
  | pairOrder j k =>
    simpa [RowSource.vertex,vertexBox] using Box.contains_pt ((fourFeature (pairAsAxis j) z:ℚ)-fourFeature (pairAsAxis k) z)
  | boxLower j => simpa [RowSource.vertex,vertexBox] using Box.contains_pt ((R j).lo-fourFeature j z)
  | boxUpper j => simpa [RowSource.vertex,vertexBox] using Box.contains_pt ((fourFeature j z:ℚ)-(R j).hi)
  | budgetLayer p w ls =>
    exact (baseBox_contains R _ _ z hR).add (sumList_contains _ _ _ (fun a _ => layerBox_contains p a z))
  | budgetFixed p ch =>
    exact (baseBox_contains R _ _ z hR).add (sumBox_contains _ _ (fun i => fixedBox_contains R p i (ch i) z (hR _)))
  | nearHit p => exact nearBox_contains R _ z hR

private def chordRow (lo hi offset : ℚ) : ℚ → Box :=
  let left := expPoint (lo-offset)
  let right := expPoint (hi-offset)
  let slope := (right.sub left).div (Box.pt (hi-lo))
  fun v => left.add (slope.mul (Box.pt (v-lo)))

private def weightedExpRow (R : Fin 11 → Box) (t : Fin 11 → ℚ) (j : Fin 11) : Fin 15 → Box :=
  let n : ℚ := fourSubsetSize j
  let lo := (R j).lo
  let hi := (R j).hi
  if fourSubsetSize j % 2 = 0 then
    let e := expPoint (t j-n)
    fun z => e.mul (Box.pt (1+(fourFeatureLookup j z:ℚ)-t j))
  else if lo=hi then
    let e := (expPoint (lo-n)).neg
    fun _ => e
  else
    let e := chordRow lo hi n
    fun z => (e (fourFeatureLookup j z)).neg

@[simp] private theorem weightedExpRow_eq (R : Fin 11 → Box) (t : Fin 11 → ℚ) (j : Fin 11) (z : Fin 15) :
    weightedExpRow R t j z = weightedExpBox R t j z := by
  unfold weightedExpRow weightedExpBox
  simp only [fourSubsetSize_eq, fourFeatureLookup_eq, positiveSign, decide_eq_true_eq]
  split_ifs <;> rfl

private def baseRow (R : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) : Fin 15 → Box :=
  let prefixValue := prefixBox a
  let density := densityBox a
  let affine := ((uI.sub cI).add zI).add hI
  let v : Vector (Fin 15 → Box) 11 := Vector.ofFn (weightedExpRow R t)
  let constant := ((Box.pt 1).sub ((Box.pt 4).mul rI)).sub gI
  fun z =>
    let u : ℚ := fourUnanimousLookup z
    let tangent := prefixValue.add (density.mul (Box.pt (u-a)))
    let credit := affine.sub (tangent.add (jMaxI.mul (Box.pt u)))
    (((Box.pt 4).mul credit).add constant).add (sumBox 11 fun j => v.get j z)

@[simp] private theorem baseRow_eq (R : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) :
    baseRow R t a z = baseBox R t a z := by
  simp [baseRow,baseBox,Vector.get]

private def nearRow (R : Fin 11 → Box) (t : Fin 11 → ℚ) : Fin 15 → Box :=
  let v : Vector (Fin 15 → Box) 11 := Vector.ofFn (weightedExpRow R t)
  let constant := gI.sub (Box.pt (4*(27/10000+22/10^7)+1))
  fun z => constant.add
    (sumBox 11 fun j => (Box.pt (fourSubsetSize j-1 : ℚ)).mul (v.get j z))

@[simp] private theorem nearRow_eq (R : Fin 11 → Box) (t : Fin 11 → ℚ) (z : Fin 15) :
    nearRow R t z = nearBox R t z := by
  simp [nearRow,nearBox,Vector.get]

private def tangentRow (p : TrialPoint) (S : Finset (Fin 15)) : Fin 15 → Box :=
  let τ := p.meanNat (fun z => if z ∈ S then 1 else 0)
  let E := expPoint τ
  fun z => (E.mul (Box.pt (1+indicatorQ S z-τ))).sub (Box.pt 1)

@[simp] private theorem tangentRow_eq (p : TrialPoint) (S : Finset (Fin 15)) (z : Fin 15) :
    tangentRow p S z = tangentBox p S z := by
  have h : (fun i => ((if i∈S then 1 else 0 : ℕ):ℚ)) = indicatorQ S := by
    funext i
    unfold indicatorQ
    split_ifs <;> norm_num
  unfold tangentRow tangentBox
  simp only [TrialPoint.meanNat_eq,h]

private def layerRow (p : TrialPoint) (a : Layer) : Fin 15 → Box :=
  let E := tangentRow p a.types
  let w := (rI.pow 4).mul (Box.pt a.increment)
  fun z => w.mul (E z)

@[simp] private theorem layerRow_eq (p : TrialPoint) (a : Layer) (z : Fin 15) :
    layerRow p a z = layerBox p a z := by
  simp [layerRow,layerBox]

private def fixedWeightRow (R : Fin 11 → Box) (j : Fin 6) : Fin 15 → Box :=
  let b := R (pairAsAxis j)
  if b.lo=b.hi then
    let E := (Box.pt 1).sub (expPoint (b.lo-1))
    fun _ => E
  else
    let E := chordRow b.lo b.hi 1
    fun z => (Box.pt 1).sub (E (fourFeatureLookup (pairAsAxis j) z))

@[simp] private theorem fixedWeightRow_eq (R : Fin 11 → Box) (j : Fin 6) (z : Fin 15) :
    fixedWeightRow R j z = fixedWeightBox R j z := by
  unfold fixedWeightRow fixedWeightBox
  simp only [fourFeatureLookup_eq]
  split_ifs <;> rfl

private def fixedRow (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) : Fin 15 → Box :=
  let b := R (pairAsAxis choice.pair)
  let T := tangentRow p (eligibleTypesLookup i choice.pair)
  let R3 := rI.pow 3
  if choice.chord then
    let w := (Box.pt 1).sub (expPoint (b.lo-1))
    let W := fixedWeightRow R choice.pair
    fun z => R3.mul ((w.mul (rI.mul (T z))).add (cI.mul ((W z).sub w)))
  else
    let w := (Box.pt 1).sub (expPoint (b.hi-1))
    fun z => R3.mul (w.mul (rI.mul (T z)))

@[simp] private theorem fixedRow_eq (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (a : FixedPair) (z : Fin 15) :
    fixedRow R p i a z = fixedBox R p i a z := by
  unfold fixedRow fixedBox
  dsimp only
  split_ifs <;> simp

@[simp] private theorem onBox_lookup (p : TrialPoint) (R : Fin 11 → Box) :
    p.onBoxLookup R = p.onBox R := funext (p.onBoxLookup_eq R)

/-- Compute the exponential factors once per row, then evaluate the
fifteen coefficients. -/
def vertexBoxes (R : Fin 11 → Box) : RowSource → Fin 15 → Box
  | .budgetLayer p _ ls =>
    let b := baseRow R (p.onBoxLookup R) p.unanimousLookup
    let fs := ls.map (layerRow p)
    fun z => (b z).add (sumList (fs.map fun f => f z))
  | .budgetFixed p ch =>
    let b := baseRow R (p.onBoxLookup R) p.unanimousLookup
    let fs : Vector (Fin 15 → Box) 4 := Vector.ofFn fun i => fixedRow R p i (ch i)
    fun z => (b z).add (sumBox 4 fun i => fs.get i z)
  | .nearHit p => nearRow R (p.onBoxLookup R)
  | .pairOrder j k => fun z => Box.pt ((fourFeatureLookup (pairAsAxis j) z:ℚ)-(fourFeatureLookup (pairAsAxis k) z:ℚ))
  | .boxLower j => fun z => Box.pt ((R j).lo-fourFeatureLookup j z)
  | .boxUpper j => fun z => Box.pt ((fourFeatureLookup j z:ℚ)-(R j).hi)

theorem vertexBoxes_eq (R : Fin 11 → Box) (s : RowSource) (z : Fin 15) :
    vertexBoxes R s z = vertexBox R z s := by
  cases s <;> simp [vertexBoxes,vertexBox,List.map_map,Function.comp_def,Vector.get]

end SubadditiveProphet.Budgets.FourRecords
