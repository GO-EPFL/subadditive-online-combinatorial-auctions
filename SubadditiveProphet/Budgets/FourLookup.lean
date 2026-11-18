import SubadditiveProphet.Budgets.FourRowSource

namespace SubadditiveProphet.Budgets.FourRecords
open Construction

/-! Small lookup tables for certificate evaluation, checked against the
definitions of the overlap and eligibility coordinates. -/

private def featureTable : Vector (Vector Nat 15) 11 := #v[
  #v[1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #v[1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  #v[1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  #v[1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0],
  #v[1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0],
  #v[1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
  #v[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0],
  #v[2, 1, 2, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0],
  #v[2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 1, 0, 1, 0],
  #v[2, 1, 1, 1, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0],
  #v[3, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1, 1, 1, 0]]

def fourFeatureLookup (j : Fin 11) (z : Fin 15) : Nat :=
  (featureTable.get j).get z

private def eligibleTable : Vector (Vector (Finset (Fin 15)) 6) 4 := #v[
  #v[{}, {}, {}, {8, 9, 10, 11, 12, 13, 14}, {6, 7, 9, 10, 12, 13, 14}, {3, 4, 9, 10, 12, 13, 14}],
  #v[{}, {5, 6, 7, 11, 12, 13, 14}, {5, 7, 8, 10, 11, 13, 14}, {}, {}, {3, 4, 5, 7, 11, 13, 14}],
  #v[{2, 3, 4, 11, 12, 13, 14}, {}, {2, 4, 8, 10, 11, 12, 14}, {}, {2, 4, 6, 7, 11, 12, 14}, {}],
  #v[{1, 3, 4, 7, 10, 13, 14}, {1, 4, 6, 7, 10, 12, 14}, {}, {1, 4, 7, 8, 10, 11, 14}, {}, {}]]

def eligibleTypesLookup (i : Fin 4) (j : Fin 6) : Finset (Fin 15) :=
  (eligibleTable.get i).get j

set_option maxHeartbeats 0 in
@[simp] theorem fourFeatureLookup_eq (j : Fin 11) (z : Fin 15) :
    fourFeatureLookup j z = fourFeature j z := by
  revert j z
  decide +kernel

@[simp] theorem eligibleTypesLookup_eq (i : Fin 4) (j : Fin 6) :
    eligibleTypesLookup i j = eligibleTypes i j := by
  revert i j
  decide +kernel

def fourUnanimousLookup (z : Fin 15) : Nat := if z = 0 then 1 else 0

@[simp] theorem fourUnanimousLookup_eq (z : Fin 15) :
    fourUnanimousLookup z = fourUnanimous z := by
  revert z
  decide +kernel

def fourSubsetSize (j : Fin 11) : Nat :=
  if j.val < 6 then 2 else if j.val < 10 then 3 else 4

@[simp] theorem fourSubsetSize_eq (j : Fin 11) :
    fourSubsetSize j = (fourSubsets j).card := by
  revert j
  decide +kernel

def TrialPoint.meanNat (p : TrialPoint) (f : Fin 15 → Nat) : ℚ :=
  ((List.ofFn (fun i => p.massUnits i * f i)).sum : ℚ) / 1024

@[simp] theorem TrialPoint.meanNat_eq (p : TrialPoint) (f : Fin 15 → Nat) :
    p.meanNat f = p.mean (fun i => (f i : ℚ)) := by
  unfold TrialPoint.meanNat TrialPoint.mean
  rw [List.sum_ofFn]
  simp only [Nat.cast_sum,Nat.cast_mul]

def TrialPoint.onBoxLookup (p : TrialPoint) (R : Fin 11 → Interval.Box) (j : Fin 11) : ℚ :=
  max (R j).lo (min (R j).hi (p.meanNat (fourFeatureLookup j)))

@[simp] theorem TrialPoint.onBoxLookup_eq (p : TrialPoint) (R : Fin 11 → Interval.Box) (j : Fin 11) :
    p.onBoxLookup R j = p.onBox R j := by
  simp [TrialPoint.onBoxLookup,TrialPoint.onBox]

def TrialPoint.unanimousLookup (p : TrialPoint) : ℚ := p.meanNat fourUnanimousLookup

@[simp] theorem TrialPoint.unanimousLookup_eq (p : TrialPoint) :
    p.unanimousLookup = p.unanimous := by
  simp [TrialPoint.unanimousLookup,TrialPoint.unanimous]

end SubadditiveProphet.Budgets.FourRecords
