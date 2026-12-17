import SubadditiveProphet.Refined.ThreeScalarSuffix
import SubadditiveProphet.Refined.ThreeCheckedStageProfile
import Mathlib.Data.List.Intervals

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset ThreeScalarReplay
open scoped BigOperators

private abbrev R (a : ℤ) : ℝ := (ThreeDyadic.value a:ℚ)

theorem makeGrid_indexed_bin (n : ℕ) (j : Fin n) :
    ((makeGrid n).bins.zipIdx)[j.val]'(by simp [makeGrid,j.isLt]) = (makeBin n j.val,j.val) := by
  simp [makeGrid,List.getElem_zipIdx]

private theorem sum_bin_list_drop (n : ℕ) (z : Fin n) (f : Bin → ℝ) :
    (((makeGrid n).bins.zipIdx.drop (z.val+1)).map fun b => f b.1).sum =
      ∑ j ∈ (univ : Finset (Fin n)).filter (z < ·), f (makeBin n j.val) := by
  classical
  have hList : ((makeGrid n).bins.zipIdx.drop (z.val+1)).map (fun b => f b.1) =
      (List.Ico (z.val+1) n).map (fun j => f (makeBin n j)) := by
    rw [List.map_drop]
    change List.drop _ (((makeGrid n).bins.zipIdx).map (f ∘ Prod.fst)) = _
    rw [← List.map_map,List.zipIdx_map_fst]
    unfold makeGrid
    rw [List.map_map,← List.map_drop,List.range_eq_range',List.drop_range']
    simp [List.Ico,Function.comp_def]
  rw [hList,sum_list_map_count]
  have hIdx : (List.Ico (z.val+1) n).toFinset = Ico (z.val+1) n := by
    ext j
    simp [List.Ico,List.mem_range'_1]
  have hSum :
      (∑ j ∈ (List.Ico (z.val+1) n).toFinset,
        (List.Ico (z.val+1) n).count j • f (makeBin n j)) = ∑ j ∈ Ico (z.val+1) n, f (makeBin n j) := by
    rw [← hIdx]
    apply sum_congr rfl
    intro j hj
    rw [List.count_eq_one_of_mem (List.Ico.nodup _ _) (List.mem_toFinset.mp hj),one_nsmul]
  rw [hSum,sum_filter]
  change _ = ∑ j : Fin n, if z.val<j.val then f (makeBin n j.val) else 0
  calc
    _ = ∑ j ∈ range n, if z.val<j then f (makeBin n j) else 0 := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    _ = _ := (Fin.sum_univ_eq_sum_range (fun j : ℕ => if z.val<j then f (makeBin n j) else 0) n).symm

/-- The start-of-bin ledger totals lie below the future physical dates.
All omitted dates lie in the same bin and rates there are nonnegative. -/
theorem aligned_accumulator_suffix {n m : ℕ} (B : Bounds) (policy : ThreeScalarReplay.Policy)
    (hn : 0<n) (hm : 0<m) (i : Fin (n*m))
    (hw : ∀ j : Fin n, 0 ≤ R (commonRate (conditions B (makeGrid n)) (makeBin n j.val)))
    (hp : ∀ j : Fin n, 0 ≤ R (pairRate (conditions B (makeGrid n)) (makeBin n j.val))) :
    let g := makeGrid n
    let c := conditions B g
    let a := foldStages B g c policy (g.bins.zipIdx.drop ((dateBin i).val+1))
    let stage : StageProfile (n*m) := checkedStageProfile B policy
    R a.W≤normalizedSuffix stage.commonRate i ∧ R a.P≤normalizedSuffix stage.pairRate i := by
  let g := makeGrid n
  let c := conditions B g
  let a := foldStages B g c policy (g.bins.zipIdx.drop ((dateBin i).val+1))
  have hh := foldStages_suffix_sound B g c policy (g.bins.zipIdx.drop ((dateBin i).val+1)) hn
  change R a.W ≤ ((((makeGrid n).bins.zipIdx.drop ((dateBin i).val+1)).map
    fun z => R (commonRate c z.1)).sum)/n ∧
    R a.P ≤ ((((makeGrid n).bins.zipIdx.drop ((dateBin i).val+1)).map
      fun z => R (pairRate c z.1)).sum)/n at hh
  rw [sum_bin_list_drop _ _ (fun b => R (commonRate c b)),
    sum_bin_list_drop _ _ (fun b => R (pairRate c b))] at hh
  exact ⟨hh.1.trans (aligned_suffix_rate_lower hn hm i _ hw),
    hh.2.trans (aligned_suffix_rate_lower hn hm i _ hp)⟩

end SubadditiveProphet.Refined.ThreeRecords
