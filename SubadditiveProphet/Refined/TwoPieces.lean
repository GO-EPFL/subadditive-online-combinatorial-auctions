import SubadditiveProphet.Refined.CoverCharges
import SubadditiveProphet.Budgets.TwoAsyncEnvelope
import SubadditiveProphet.Budgets.TwoAsyncMassLower
import SubadditiveProphet.Construction.RivalMass

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset CommonPartition
open Construction (sole misses inventoryMass sliceMass allHitGoods)
open SubadditiveProphet.Schedule (w)

variable {k q : ℕ}

noncomputable section

def twoPaths (R : Fin 2 → RegularRecord k q) (j : Fin 2) : Construction.Path k q := (R j).val.witness

/-- Use every noncoincident early date, except a rival date in the currently
fixed column. Injectivity of the rival path excludes at most one such date. -/
def cleanEarlyDates (W : Fin 2 → Construction.Path k q) : Finset (Fin k) :=
  univ.filter fun i => Schedule.early i ∧ W 0 i ≠ W 1 i

def legalEarlyDates (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) : Finset (Fin k) :=
  (cleanEarlyDates W).filter fun h => W j.rev h ≠ W j i

theorem mem_cleanEarlyDates {W : Fin 2 → Construction.Path k q} {i : Fin k} :
    i ∈ cleanEarlyDates W ↔ Schedule.early i ∧ W 0 i ≠ W 1 i := by
  simp [cleanEarlyDates]

private theorem reverse_ne_iff {W : Fin 2 → Construction.Path k q} (j : Fin 2) (i : Fin k) :
    W j.rev i ≠ W j i ↔ W 0 i ≠ W 1 i := by
  fin_cases j <;> simp [Fin.rev,ne_comm]

theorem legalEarlyDates_legal (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k)
    {d : Fin k} (hd : d ∈ legalEarlyDates W j i) :
    W j.rev d ≠ W j i ∧ (d < i → W j.rev d ≠ W j d) := by
  have h := mem_filter.mp hd
  exact ⟨h.2, fun _ => (reverse_ne_iff j d).mpr (mem_cleanEarlyDates.mp h.1).2⟩

theorem cleanEarlyDates_card_le_legal (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    (cleanEarlyDates W).card ≤ (legalEarlyDates W j i).card + 1 := by
  classical
  let omitDates := (cleanEarlyDates W).filter fun h => W j.rev h = W j i
  have hOmit : omitDates.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact (W j.rev).injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have entry : cleanEarlyDates W \ legalEarlyDates W j i = omitDates := by
    ext h
    simp [legalEarlyDates,omitDates]
    tauto
  have hsubset : legalEarlyDates W j i ⊆ cleanEarlyDates W := filter_subset _ _
  have hcard := card_sdiff_add_card_eq_card hsubset
  rw [entry] at hcard
  omega

def synchronousDates (W : Fin 2 → Construction.Path k q) :=
  univ.filter fun i => W 0 i = W 1 i

theorem reverse_eq_iff {W : Fin 2 → Construction.Path k q} (j : Fin 2) (i : Fin k) :
    W j.rev i = W j i ↔ i ∈ synchronousDates W := by
  fin_cases j <;> simp [synchronousDates,Fin.rev,eq_comm]

def baselineRival (W : Fin 2 → Construction.Path k q) (S : Finset (Fin k)) (j : Fin 2) (i : Fin k) :
    Option (RivalPiece k q) :=
  if W j.rev i = W j i then
    if i ∈ S then some (.sameColumn (W j.rev) (W j.rev)) else none
  else if Schedule.early i then some (.oneDate (W j.rev) (legalEarlyDates W j i))
  else some (.one (W j.rev))

def baselinePieces (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) (j : Fin 2) :
    SelectedPieces (R j).val := by
  refine ⟨baselineRival (twoPaths R) S j,?_⟩
  intro i p hp
  let W := twoPaths R
  change baselineRival W S j i = some p at hp
  unfold baselineRival at hp
  split_ifs at hp with he hs hi
  · obtain rfl := Option.some.inj hp
    exact ⟨he,he⟩
  · obtain rfl := Option.some.inj hp
    refine ⟨he,hi,?_⟩
    intro d hd
    exact (mem_cleanEarlyDates.mp (mem_filter.mp hd).1).1
  · obtain rfl := Option.some.inj hp
    exact he

theorem baseline_early_mass (hk : 1 < k) (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i ≠ twoPaths R j i) (hi : Schedule.early i) :
    (w k)^(Construction.prefixOneRivalCount (twoPaths R j) (twoPaths R j.rev) i) *
      (1+((legalEarlyDates (twoPaths R) j i).card:ℚ)/k) - 9/(k:ℚ) ≤
      sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i) := by
  have h := Budgets.TwoRecords.oneDate_mass_lower_nominal hk (R j).val (twoPaths R j.rev) i
    (legalEarlyDates (twoPaths R) j i) hcol (fun d hd => legalEarlyDates_legal (twoPaths R) j i hd)
    ((baselinePieces R S j).piece i)
  apply h
  intro x
  exact (baselinePieces R S j).realizes (i := i) (p := .oneDate (twoPaths R j.rev) (legalEarlyDates (twoPaths R) j i))
    (by simp [baselinePieces, baselineRival, hcol, hi]) x

theorem baseline_late_mass (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i ≠ twoPaths R j i) (hi : ¬Schedule.early i) :
    |sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i) -
      (w k)^(Construction.prefixOneRivalCount (twoPaths R j) (twoPaths R j.rev) i)| ≤ 12/(k:ℚ) := by
  rw [Construction.prefixOneRivalCount_eq]
  apply Construction.oneRival_mass_approx (R j).val _ _ hcol
  intro x
  exact (baselinePieces R S j).realizes (i := i) (p := .one (twoPaths R j.rev))
    (by simp [baselinePieces,baselineRival,hcol,hi]) x

theorem baseline_shared_mass (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i = twoPaths R j i) (hi : i ∈ S) :
    |sliceMass i (twoPaths R j i) ((baselinePieces R S j).piece i) -
      (w k)^(Construction.prefixOneRivalCount (twoPaths R j) (twoPaths R j.rev) i-1)| ≤ 12/(k:ℚ) := by
  let own := twoPaths R j
  let rival := twoPaths R j.rev
  have hp := Construction.prefixTwoRivalCount_eq own rival rival i
  have hs := Construction.synchronousRivalsCount_eq own rival rival i rfl
  have hcount : Construction.synchronousRivalsCount own rival rival i =
      Construction.prefixOneRivalCount own rival i - 1 := by
    rw [Construction.prefixOneRivalCount_eq]
    have hself : Construction.pairCoincidenceCount rival rival univ = k := by
      simp [Construction.pairCoincidenceCount]
    have htriple : Construction.tripleCoincidenceCount own rival rival (Iio i) =
        Construction.pairCoincidenceCount own rival (Iio i) := by
      simp [Construction.tripleCoincidenceCount, Construction.pairCoincidenceCount]
    rw [hself,htriple] at hp
    omega
  rw [← hcount]
  apply Construction.synchronous_mass_approx (R j).val rival rival i
  intro x
  exact (baselinePieces R S j).realizes (i := i) (p := .sameColumn rival rival)
    (by simp [baselinePieces,baselineRival,hcol,hi,rival]) x

def sharedEnvelope (W : Fin 2 → Construction.Path k q) (S : Finset (Fin k)) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∃ i ∈ S, sole (W 0) i x ∧ sole (W 1) i x

theorem returned_subset_envelopes (R : Fin 2 → RegularRecord k q) (S : Finset (Fin k)) :
    (univ.filter fun x => x ∈ allHitGoods univ (fun j => (R j).val) ∧
      ∃ j ∈ (univ : Finset (Fin 2)), x ∈ (baselinePieces R S j).charged) ⊆
    Budgets.TwoRecords.twoAsyncEnvelope (twoPaths R) (cleanEarlyDates (twoPaths R) ×ˢ cleanEarlyDates (twoPaths R)) ∪
      sharedEnvelope (twoPaths R) S := by
  classical
  let W := twoPaths R
  intro x hx
  obtain ⟨hall,j,_,hj⟩ := ((mem_filter.mp hx).2)
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  have hHit := (baselinePieces R S j).unique_hit hi
  have hPiece := (mem_sdiff.mp (mem_inter.mp hi).1).1
  have hMiss : ¬misses (W j.rev) x := by
    intro he
    have hA : ∀ j ∈ (univ : Finset (Fin 2)), x ∈ Construction.opportunities (R j).val := by
      simpa [Construction.allHitGoods] using hall
    have h := hA j.rev (mem_univ _)
    exact (Construction.not_mem_opportunities_iff_misses (R j.rev).val x).mpr he h
  by_cases hcol : W j.rev i = W j i
  · by_cases hS : i ∈ S
    · have hreal := ((baselinePieces R S j).realizes (i := i) (p := .sameColumn (W j.rev) (W j.rev))
        (by simp [baselinePieces, baselineRival, W, hcol, hS]) x).mp hPiece
      have hOther : sole (W j.rev) i x := by
        intro d
        constructor
        · intro hd
          by_contra hdi
          exact (hreal.2.2 d hdi).1 hd
        · rintro rfl
          rw [hcol]
          exact hreal.1
      apply mem_union_right
      unfold sharedEnvelope
      apply mem_filter.mpr
      refine ⟨mem_univ _,i,hS,?_⟩
      fin_cases j <;> exact ⟨by first | exact hHit | exact hOther, by first | exact hHit | exact hOther⟩
    · have hempty : (baselinePieces R S j).piece i = ∅ := by simp [SelectedPieces.piece,baselinePieces,baselineRival,W,hcol,hS]
      rw [hempty] at hPiece
      exact (Finset.notMem_empty _ hPiece).elim
  · by_cases hearly : Schedule.early i
    · have hreal := ((baselinePieces R S j).realizes (i := i) (p := .oneDate (W j.rev) (legalEarlyDates W j i))
        (by simp [baselinePieces, baselineRival, W, hcol, hearly]) x).mp hPiece
      obtain ⟨d,hd,hOther⟩ := hreal.2.2.resolve_left hMiss
      have hdi : d ∈ cleanEarlyDates W := (mem_filter.mp hd).1
      have hii := mem_cleanEarlyDates.mpr ⟨hearly,(reverse_ne_iff j i).mp hcol⟩
      apply mem_union_left
      unfold Budgets.TwoRecords.twoAsyncEnvelope
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      fin_cases j
      · exact ⟨(i,d),mem_product.mpr ⟨hii,hdi⟩,hHit,hOther⟩
      · exact ⟨(d,i),mem_product.mpr ⟨hdi,hii⟩,hOther,hHit⟩
    · have hreal := ((baselinePieces R S j).realizes (i := i) (p := .one (W j.rev))
        (by simp [baselinePieces, baselineRival, W, hcol, hearly]) x).mp hPiece
      exact (hMiss hreal.2.2).elim

end

end SubadditiveProphet.Refined.TwoBaseline
