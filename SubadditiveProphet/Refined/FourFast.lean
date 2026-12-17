import SubadditiveProphet.Refined.FourIntervals
import SubadditiveProphet.Refined.FourMemoGrid
import SubadditiveProphet.Budgets.FourLookup

namespace SubadditiveProphet.Refined
open Finset Construction Budgets.FourRecords Budgets.Interval Box

/-! Share interval evaluations that do not depend on the current simplex
vertex. The lookup tables are propositionally linked to the partition model. -/

private def expAffineBoxes (exp : ℚ → Box) (lo hi offset : ℚ) : ℚ → Box :=
  let a := exp (lo-offset)
  let b := exp (hi-offset)
  let slope := (b.sub a).div (pt (hi-lo))
  fun v => a.add (slope.mul (pt (v-lo)))

private def weightedExpValue (exp : ℚ → Box) (R : Fin 11 → Box) (t : Fin 11 → ℚ) (j : Fin 11) : ℕ → Box :=
  let n : ℚ := fourSubsetSize j
  let lo := (R j).lo
  let hi := (R j).hi
  if fourSubsetSize j % 2 = 0 then
    let e := exp (t j-n)
    fun f => e.mul (pt (1+(f:ℚ)-t j))
  else if lo=hi then
    let e := (exp (lo-n)).neg
    fun _ => e
  else
    let e := expAffineBoxes exp lo hi n
    fun f => (e f).neg

private def weightedExpBoxes (exp : ℚ → Box) (R : Fin 11 → Box) (t : Fin 11 → ℚ) (j : Fin 11) : Fin 15 → Box :=
  fun z => weightedExpValue exp R t j (fourFeatureLookup j z)

@[simp] private theorem weightedExpBoxes_eq (R : Fin 11 → Box) (t : Fin 11 → ℚ) (j : Fin 11) (z : Fin 15) :
    weightedExpBoxes Box.dyadicExpPoint R t j z = weightedExpBox R t j z := by
  unfold weightedExpBoxes weightedExpValue weightedExpBox expAffineBoxes
  simp only [fourSubsetSize_eq, fourFeatureLookup_eq, positiveSign, decide_eq_true_eq]
  split_ifs <;> rfl

private def refinedBaseBoxes (exp : ℚ → Box) (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) : Fin 15 → Box :=
  let base := recordBaseBox a
  let slope := recordSlopeBox a
  let v : Vector (Fin 15 → Box) 11 := Vector.ofFn (weightedExpBoxes exp B t)
  let constant := ((pt 1).sub ((pt 4).mul rBox)).sub baseCoverBox
  fun z =>
    let fitted := base.add (slope.mul ((pt (fourUnanimousLookup z)).sub (pt a)))
    (((pt 4).mul fitted).add constant).add (refinedSumBox fun j => v.get j z)

@[simp] private theorem refinedBaseBoxes_eq (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) :
    refinedBaseBoxes Box.dyadicExpPoint B t a z = refinedBaseBox B t a z := by
  simp [refinedBaseBoxes,refinedBaseBox,Vector.get]

private def flag (S : Finset (Fin 15)) (z : Fin 15) : ℕ :=
  if z ∈ S then 1 else 0

private theorem flag_cast (S : Finset (Fin 15)) (z : Fin 15) : (flag S z : ℚ) = indicatorRational S z := by
  unfold flag indicatorRational
  split_ifs <;> norm_num

private def premiumAffineValue (exp : ℚ → Box) (t : ℚ) : ℕ → Box :=
  let w := rBox.mul (exp t)
  let f := earlyPremiumFactorBox.sub (pt 1)
  fun flag =>
    let e := w.mul (((pt 1).add (pt flag)).sub (pt t))
    let main := e.sub rBox
    if 1-5/16 < t then main.add (f.mul (e.sub eBox)) else main

private def premiumAffineBoxes (exp : ℚ → Box) (S : Finset (Fin 15)) (t : ℚ) : Fin 15 → Box :=
  fun z => premiumAffineValue exp t (flag S z)

@[simp] private theorem premiumAffineBoxes_eq (S : Finset (Fin 15)) (t : ℚ) (z : Fin 15) :
    premiumAffineBoxes Box.dyadicExpPoint S t z = premiumAffineBox S t z := by
  simp only [premiumAffineBoxes,premiumAffineValue,premiumAffineBox,flag_cast]

private def refinedFixedValue (exp : ℚ → Box) (R : Fin 11 → Box) (p : TrialPoint)
    (i : Fin 4) (choice : FixedPair) : GridKey → Box :=
  let S := eligibleTypesLookup i choice.pair
  let τ := p.meanNat (flag S)
  let E := premiumAffineValue exp τ
  let b := R (pairAsAxis choice.pair)
  let factor := rBox.pow 3
  if choice.chord then
    let e := exp (b.lo-1)
    let w := (pt 1).sub e
    if b.lo = b.hi then
      fun k => factor.mul ((w.mul (E k.1)).add (premiumIntegralBox.mul (w.sub w)))
    else
      let c := expAffineBoxes exp b.lo b.hi 1
      fun k =>
        let W := (pt 1).sub (c k.2)
        factor.mul ((w.mul (E k.1)).add (premiumIntegralBox.mul (W.sub w)))
  else
    let w := (pt 1).sub (exp (b.hi-1))
    fun k => factor.mul (w.mul (E k.1))

private def refinedFixedKey (i : Fin 4) (choice : FixedPair) (z : Fin 15) : GridKey :=
  (flag (eligibleTypesLookup i choice.pair) z,fourFeatureLookup (pairAsAxis choice.pair) z)

private def refinedFixedBoxes (exp : ℚ → Box) (R : Fin 11 → Box) (p : TrialPoint)
    (i : Fin 4) (choice : FixedPair) : Fin 15 → Box :=
  let S := eligibleTypesLookup i choice.pair
  let τ := p.meanNat (fun z => if z ∈ S then 1 else 0)
  let E := premiumAffineBoxes exp S τ
  let b := R (pairAsAxis choice.pair)
  let factor := rBox.pow 3
  if choice.chord then
    let e := exp (b.lo-1)
    let w := (pt 1).sub e
    if b.lo = b.hi then
      fun z => factor.mul ((w.mul (E z)).add (premiumIntegralBox.mul (w.sub w)))
    else
      let c := expAffineBoxes exp b.lo b.hi 1
      fun z =>
        let W := (pt 1).sub (c (fourFeatureLookup (pairAsAxis choice.pair) z))
        factor.mul ((w.mul (E z)).add (premiumIntegralBox.mul (W.sub w)))
  else
    let w := (pt 1).sub (exp (b.hi-1))
    fun z => factor.mul (w.mul (E z))

private theorem meanNat_indicatorRational (p : TrialPoint) (S : Finset (Fin 15)) :
    p.meanNat (fun z => if z ∈ S then 1 else 0) = p.mean (indicatorRational S) := by
  classical
  rw [TrialPoint.meanNat_eq]
  congr 1
  funext z
  unfold indicatorRational
  split_ifs <;> norm_num

@[simp] private theorem refinedFixedBoxes_eq (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4)
    (choice : FixedPair) (z : Fin 15) :
    refinedFixedBoxes Box.dyadicExpPoint R p i choice z = refinedFixedBox R p i choice z := by
  unfold refinedFixedBoxes refinedFixedBox refinedFixedWeightBox expAffineBoxes
  simp only [eligibleTypesLookup_eq,meanNat_indicatorRational,fourFeatureLookup_eq,premiumAffineBoxes_eq]
  split_ifs <;> rfl

private def refinedLayerBoxes (exp : ℚ → Box) (p : TrialPoint) (a : Layer) : Fin 15 → Box :=
  let τ := p.meanNat (fun z => if z ∈ a.types then 1 else 0)
  let E := premiumAffineBoxes exp a.types τ
  let coeff := (rBox.pow 3).mul (pt a.increment)
  fun z => coeff.mul (E z)

@[simp] private theorem refinedLayerBoxes_eq (p : TrialPoint) (a : Layer) (z : Fin 15) :
    refinedLayerBoxes Box.dyadicExpPoint p a z = refinedLayerBox p a z := by
  simp only [refinedLayerBoxes,refinedLayerBox,meanNat_indicatorRational,premiumAffineBoxes_eq]

-- Use a vector so kernel evaluation of generated data uses a checked index.
private def singletonCountFast (z : Fin 15) : ℕ :=
  (#v[0,1,1,0,2,1,0,2,0,1,2,2,2,2,4] : Vector ℕ 15).get z

@[simp] private theorem singletonCountFast_eq : ∀ z, singletonCountFast z = singletonCount z := by
  decide +kernel

private def singletonAffineValue (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) : ℕ → Box :=
  let deficits : ℚ := ∑ i, (∑ j, max 0 (trials i-rates j))/16
  let scale := rBox.pow 3
  fun n =>
    let total : ℚ := (∑ i : Fin 4, trials i*(if i.val+1 ≤ n then 1 else 0))
    scale.mul (pt (total-deficits))

private def singletonAffineBoxes (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) : Fin 15 → Box :=
  fun z => singletonAffineValue rates trials (singletonCountFast z)

@[simp] private theorem singletonAffineBoxes_eq (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) (z : Fin 15) :
    singletonAffineBoxes rates trials z = singletonAffineBox rates trials z := by
  simp only [singletonAffineBoxes,singletonAffineValue,singletonAffineBox,singletonCountFast_eq,sum_sub_distrib]

/-- Compute all fifteen coefficients from shared interval bounds. -/
private def refinedVertexBoxesUsing (exp : ℚ → Box) (R : Fin 11 → Box) : RefinedRowSource → Fin 15 → Box
  | .pairOrder j k => fun z => pt ((fourFeatureLookup (pairAsAxis j) z:ℚ)-fourFeatureLookup (pairAsAxis k) z)
  | .boxLower j => fun z => pt ((R j).lo-fourFeatureLookup j z)
  | .boxUpper j => fun z => pt ((fourFeatureLookup j z:ℚ)-(R j).hi)
  | .budgetLayer p _ ls rates trials =>
    let base := refinedBaseBoxes exp R (fun j => p.onBoxLookup R j) p.unanimousLookup
    let layer := ls.map fun L => refinedLayerBoxes exp p L
    let single := singletonAffineBoxes rates trials
    fun z => ((base z).add ((layer.map fun L => L z).foldr Box.add (pt 0))).add (single z)
  | .budgetFixed p choices rates trials =>
    let base := refinedBaseBoxes exp R (fun j => p.onBoxLookup R j) p.unanimousLookup
    let fixed : Vector (Fin 15 → Box) 4 := Vector.ofFn fun i => refinedFixedBoxes exp R p i (choices i)
    let single := singletonAffineBoxes rates trials
    fun z => ((base z).add (refinedSumBox (fun i => fixed.get i z))).add (single z)

def refinedVertexBoxes : (Fin 11 → Box) → RefinedRowSource → Fin 15 → Box :=
  refinedVertexBoxesUsing Box.dyadicExpPoint

theorem refinedVertexBoxes_eq (R : Fin 11 → Box) (s : RefinedRowSource) (z : Fin 15) :
    refinedVertexBoxes R s z = refinedVertexBox R z s := by
  unfold refinedVertexBoxes
  cases s <;> simp [refinedVertexBoxesUsing,refinedVertexBox,List.map_map,Function.comp_def,Vector.get]

private def refinedBaseParts (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) : List Box :=
  let base := recordBaseBox a
  let slope := recordSlopeBox a
  let v : Vector (Fin 15 → Box) 11 := Vector.ofFn (weightedExpBoxes Box.dyadicExpPoint B t)
  let constant := ((pt 1).sub ((pt 4).mul rBox)).sub baseCoverBox
  let fitted := base.add (slope.mul ((pt (fourUnanimousLookup z)).sub (pt a)))
  (pt 4).mul fitted :: constant :: List.ofFn (fun j => v.get j z)

private theorem fold_boxes_lo (xs : List Box) :
    (xs.foldr Box.add (pt 0)).lo = (xs.map Box.lo).sum := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change b.lo+(xs.foldr Box.add (pt 0)).lo = b.lo+(xs.map Box.lo).sum
    rw [ih]

private theorem refinedBaseParts_sum_lo (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) :
    ((refinedBaseParts B t a z).map Box.lo).sum = (refinedBaseBoxes Box.dyadicExpPoint B t a z).lo := by
  simp only [refinedBaseParts,refinedBaseBoxes,List.map_cons,List.sum_cons,refinedSumBox]
  rw [Box.add,Box.add]
  exact add_assoc .. |>.symm

private def refinedVertexParts (R : Fin 11 → Box) : RefinedRowSource → Fin 15 → List Box
  | .pairOrder j k => fun z => [pt ((fourFeatureLookup (pairAsAxis j) z:ℚ)-fourFeatureLookup (pairAsAxis k) z)]
  | .boxLower j => fun z => [pt ((R j).lo-fourFeatureLookup j z)]
  | .boxUpper j => fun z => [pt ((fourFeatureLookup j z:ℚ)-(R j).hi)]
  | .budgetLayer p _ ls rates trials =>
    let base := refinedBaseParts R (fun j => p.onBoxLookup R j) p.unanimousLookup
    let layer := ls.map fun L => refinedLayerBoxes Box.dyadicExpPoint p L
    let single := singletonAffineBoxes rates trials
    fun z => base z ++ layer.map (fun L => L z) ++ [single z]
  | .budgetFixed p choices rates trials =>
    let base := refinedBaseParts R (fun j => p.onBoxLookup R j) p.unanimousLookup
    let fixed : Vector (Fin 15 → Box) 4 := Vector.ofFn fun i => refinedFixedBoxes Box.dyadicExpPoint R p i (choices i)
    let single := singletonAffineBoxes rates trials
    fun z => base z ++ List.ofFn (fun i => fixed.get i z) ++ [single z]

private theorem refinedVertexParts_sum_lo (R : Fin 11 → Box) (s : RefinedRowSource) (z : Fin 15) :
    ((refinedVertexParts R s z).map Box.lo).sum = (refinedVertexBoxes R s z).lo := by
  cases s <;> simp only [refinedVertexParts,refinedVertexBoxes,refinedVertexBoxesUsing,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero,List.map_append,List.sum_append,
    refinedBaseParts_sum_lo,refinedSumBox,fold_boxes_lo,Box.add]


private def oneKeyPart (key : Fin 15 → ℕ) (value : ℕ → Box) : GridPart :=
  ⟨fun z => (key z,0),fun k => value k.1⟩

private def basePartsPlan (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) : List GridPart :=
  let base := recordBaseBox a
  let slope := recordSlopeBox a
  let constant := ((pt 1).sub ((pt 4).mul rBox)).sub baseCoverBox
  (oneKeyPart fourUnanimousLookup (fun n => (pt 4).mul (base.add (slope.mul ((pt n).sub (pt a)))))) ::
    (oneKeyPart (fun _ => 0) (fun _ => constant)) ::
    List.ofFn (fun j => oneKeyPart (fourFeatureLookup j) (weightedExpValue Box.dyadicExpPoint B t j))

private theorem basePartsPlan_eval (B : Fin 11 → Box) (t : Fin 11 → ℚ) (a : ℚ) (z : Fin 15) :
    ((basePartsPlan B t a).map (fun u => u.eval z)) = refinedBaseParts B t a z := by
  simp [basePartsPlan,refinedBaseParts,oneKeyPart,GridPart.eval,weightedExpBoxes,Vector.get]

private def layerPart (p : TrialPoint) (a : Layer) : GridPart :=
  let τ := p.meanNat (flag a.types)
  let E := premiumAffineValue Box.dyadicExpPoint τ
  let coeff := (rBox.pow 3).mul (pt a.increment)
  oneKeyPart (flag a.types) (fun n => coeff.mul (E n))

private theorem layerPart_eval (p : TrialPoint) (a : Layer) (z : Fin 15) :
    (layerPart p a).eval z = refinedLayerBoxes Box.dyadicExpPoint p a z := rfl

private def fixedPart (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) : GridPart :=
  ⟨refinedFixedKey i choice,refinedFixedValue Box.dyadicExpPoint R p i choice⟩

private theorem fixedPart_eval (R : Fin 11 → Box) (p : TrialPoint) (i : Fin 4) (choice : FixedPair) (z : Fin 15) :
    (fixedPart R p i choice).eval z = refinedFixedBoxes Box.dyadicExpPoint R p i choice z := by
  show refinedFixedValue Box.dyadicExpPoint R p i choice (refinedFixedKey i choice z) = _
  unfold refinedFixedValue refinedFixedBoxes
  dsimp only
  by_cases hch : choice.chord = true
  · rw [if_pos hch,if_pos hch]
    by_cases hb : (R (pairAsAxis choice.pair)).lo = (R (pairAsAxis choice.pair)).hi
    · rw [if_pos hb,if_pos hb]
      rfl
    · rw [if_neg hb,if_neg hb]
      rfl
  · rw [if_neg hch,if_neg hch]
    rfl

private def singletonPart (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) : GridPart :=
  oneKeyPart singletonCountFast (singletonAffineValue rates trials)

private def refinedVertexPlan (R : Fin 11 → Box) : RefinedRowSource → List GridPart
  | .pairOrder j k => [⟨fun z => (fourFeatureLookup (pairAsAxis j) z,fourFeatureLookup (pairAsAxis k) z),
      fun p => pt ((p.1:ℚ)-p.2)⟩]
  | .boxLower j => [oneKeyPart (fourFeatureLookup j) (fun n => pt ((R j).lo-n))]
  | .boxUpper j => [oneKeyPart (fourFeatureLookup j) (fun n => pt ((n:ℚ)-(R j).hi))]
  | .budgetLayer p _ ls rates trials =>
    basePartsPlan R (fun j => p.onBoxLookup R j) p.unanimousLookup ++
    ls.map (layerPart p) ++ [singletonPart rates trials]
  | .budgetFixed p choices rates trials =>
    basePartsPlan R (fun j => p.onBoxLookup R j) p.unanimousLookup ++
    List.ofFn (fun i => fixedPart R p i (choices i)) ++ [singletonPart rates trials]

private theorem singletonPart_eval (rates : Fin 16 → ℚ) (trials : Fin 4 → ℚ) (z : Fin 15) :
    (singletonPart rates trials).eval z = singletonAffineBoxes rates trials z := rfl

private theorem refinedVertexPlan_eval (R : Fin 11 → Box) (s : RefinedRowSource) (z : Fin 15) :
    ((refinedVertexPlan R s).map (fun u => u.eval z)) = refinedVertexParts R s z := by
  cases s with
  | pairOrder | boxLower | boxUpper => rfl
  | budgetLayer =>
    simp [refinedVertexPlan,refinedVertexParts,Function.comp_def,basePartsPlan_eval,layerPart_eval,singletonPart_eval]
  | budgetFixed =>
    simp [refinedVertexPlan,refinedVertexParts,basePartsPlan_eval,fixedPart_eval,singletonPart_eval,Vector.get]

private theorem floor_parts_sum_le (xs : List Box) :
    (((xs.map floorLowerEndpoint).sum:ℤ):ℚ) ≤ (10^18:ℚ)*(xs.map Box.lo).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (floorLowerEndpoint x:ℚ) ≤ (10^18:ℚ)*x.lo := Int.floor_le _
    simp only [List.map_cons,List.sum_cons,Int.cast_add,mul_add]
    exact add_le_add hx ih

/-- Round each affine contribution outward once per key, then add its
integer value at every vertex using that key. -/
def refinedGridRowPass (R : Fin 11 → Box) (s : RefinedRowSource) (coeff : Fin 15 → ℤ) : Bool :=
  gridRowPass (refinedVertexPlan R s) coeff

theorem refinedGridRowPass_sound {R : Fin 11 → Box} {s : RefinedRowSource} {coeff : Fin 15 → ℤ}
    (h : refinedGridRowPass R s coeff = true) (z : Fin 15) :
    ((coeff z:ℤ):ℚ) ≤ 10^12*(refinedVertexBoxes R s z).lo := by
  have h₁ := gridRowPass_sound h z
  have hEq : ((refinedVertexPlan R s).map (fun p => floorLowerEndpoint (p.eval z))) =
      (refinedVertexParts R s z).map floorLowerEndpoint := by
    rw [← refinedVertexPlan_eval,List.map_map]
    rfl
  rw [hEq] at h₁
  have h₂ := (Int.cast_le (R := ℚ)).mpr h₁
  have h₃ := floor_parts_sum_le (refinedVertexParts R s z)
  rw [refinedVertexParts_sum_lo] at h₃
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h₂
  linarith only [h₂,h₃]

end SubadditiveProphet.Refined
