import SubadditiveProphet.Refined.ThreeDateRows
import Mathlib.Algebra.BigOperators.Fin

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Finset
open scoped BigOperators

abbrev selectedBin (i j h : Fin bins) : Prop :=
  scale < units i + units j + units h

def binWeight (i j h : Fin bins) : ℕ := excess (units i) (units j) (units h)

private theorem units_sorted : lowerUnits.Pairwise (· ≥ ·) := by decide +kernel

private theorem pairStats_sound (a b : ℕ) (xs : List ℕ) (hs : xs.Pairwise (· ≥ ·)) :
    pairStats a b xs = ((xs.filter (included a b)).length,(xs.map (excess a b)).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    by_cases hp : included a b x = true
    · rw [pairStats, if_pos hp, ih hxs]
      simp [hp, Nat.add_comm]
    · have hn : a+b+x ≤ scale := by
        simpa [included] using hp
      have hle (y : ℕ) (hy : y ∈ x::xs) : a+b+y ≤ scale := by
        rcases List.mem_cons.mp hy with rfl | htail
        · exact hn
        · exact (Nat.add_le_add_left (hx y htail) _).trans hn
      have hfilter : (List.filter (included a b) (x::xs)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by
          simpa [included] using hle y hy
      have hsum : ((x::xs).map (excess a b)).sum = 0 := by
        rw [List.map_congr_left (f := excess a b) (g := fun _ => 0)
          (fun y hy => Nat.sub_eq_zero_of_le (hle y hy))]
        simp
      rw [pairStats, if_neg hp, hfilter, hsum]
      rfl

private theorem fold_stats (xs : List (ℕ × ℕ)) (acc : ℕ × ℕ) :
    xs.foldl (fun a p => (a.1+p.1,a.2+p.2)) acc =
      (acc.1+(xs.map Prod.fst).sum,acc.2+(xs.map Prod.snd).sum) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [Nat.add_assoc]

private theorem lowerUnits_eq_ofFn : lowerUnits = List.ofFn (fun i : Fin bins => units i) := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    rfl
  · intro n hn hn'
    rw [List.getElem_ofFn]
    simp [units,List.getElem?_eq_getElem hn]

private theorem rowCount_eq_ofFn : rowCount = List.ofFn (fun i : Fin bins => rowCount[i.val]?.getD 0) := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    rfl
  · intro n hn hn'
    rw [List.getElem_ofFn]
    simp [List.getElem?_eq_getElem hn]

private theorem rowWeight_eq_ofFn : rowWeight = List.ofFn (fun i : Fin bins => rowWeight[i.val]?.getD 0) := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    rfl
  · intro n hn hn'
    rw [List.getElem_ofFn]
    simp [List.getElem?_eq_getElem hn]

theorem section_weight_exact (i : Fin bins) :
    (∑ j : Fin bins, ∑ h : Fin bins, binWeight i j h) = rowWeight[i.val]?.getD 0 := by
  have e := congrArg Prod.snd (sectionStats_eq i.val i.isLt)
  simp only at e
  rw [sectionStats, fold_stats] at e
  simp only [zero_add,List.map_map,Function.comp_def,pairStats_sound _ _ lowerUnits units_sorted] at e
  simpa only [binWeight,lowerUnits_eq_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def] using e

private theorem length_filter_eq_sum_map (xs : List ℕ) (p : ℕ → Bool) :
    (xs.filter p).length = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x = true <;> simp [h,ih,Nat.add_comm]

theorem section_area_exact (i : Fin bins) :
    (∑ j : Fin bins, ∑ h : Fin bins, if selectedBin i j h then 1 else 0) = rowCount[i.val]?.getD 0 := by
  have e := congrArg Prod.fst (sectionStats_eq i.val i.isLt)
  simp only at e
  rw [sectionStats, fold_stats] at e
  simp only [zero_add,List.map_map,Function.comp_def,pairStats_sound _ _ lowerUnits units_sorted,
    length_filter_eq_sum_map] at e
  have he : (∑ j : Fin bins, ∑ h : Fin bins, if included (units i) (units j) (units h) then 1 else 0)
      = rowCount[i.val]?.getD 0 := by
    simpa only [lowerUnits_eq_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def] using e
  rw [← he]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro h _
  by_cases hp : selectedBin i j h <;> simp [included, hp]

theorem total_weight_exact :
    (∑ i : Fin bins, ∑ j : Fin bins, ∑ h : Fin bins, binWeight i j h) = totalWeight := by
  simp only [section_weight_exact]
  have h := congrArg List.sum rowWeight_eq_ofFn
  exact (h.trans List.sum_ofFn).symm

theorem total_area_exact :
    (∑ i : Fin bins, ∑ j : Fin bins, ∑ h : Fin bins, if selectedBin i j h then 1 else 0) = totalCount := by
  simp only [section_area_exact]
  have h := congrArg List.sum rowCount_eq_ofFn
  exact (h.trans List.sum_ofFn).symm

private def weightMaxCheck (i : ℕ) : Bool :=
  decide (rowWeight[i]?.getD 0 ≤ rowWeight[0]?.getD 0)

private def areaMaxCheck (i : ℕ) : Bool :=
  decide (rowCount[i]?.getD 0 ≤ rowCount[0]?.getD 0 ∧
    (30 ≤ i → rowCount[i]?.getD 0 ≤ rowCount[30]?.getD 0))

private theorem weight_max_certificate : ((List.range bins).all weightMaxCheck) = true := by decide +kernel
private theorem area_max_certificate : ((List.range bins).all areaMaxCheck) = true := by decide +kernel

theorem section_weight_le (i : Fin bins) :
    (∑ j : Fin bins, ∑ h : Fin bins, binWeight i j h) ≤ rowWeight[0]?.getD 0 := by
  rw [section_weight_exact]
  exact of_decide_eq_true (List.all_eq_true.mp weight_max_certificate i.val (List.mem_range.mpr i.isLt))

theorem section_area_le (i : Fin bins) :
    (∑ j : Fin bins, ∑ h : Fin bins, if selectedBin i j h then 1 else 0) ≤ rowCount[0]?.getD 0 := by
  rw [section_area_exact]
  have h : rowCount[i.val]?.getD 0 ≤ rowCount[0]?.getD 0 ∧
      (30 ≤ i.val → rowCount[i.val]?.getD 0 ≤ rowCount[30]?.getD 0) :=
    of_decide_eq_true (List.all_eq_true.mp area_max_certificate i.val (List.mem_range.mpr i.isLt))
  exact h.1

theorem section_area_le_late (i : Fin bins) (hi : 30 ≤ i.val) :
    (∑ j : Fin bins, ∑ h : Fin bins, if selectedBin i j h then 1 else 0) ≤ rowCount[30]?.getD 0 := by
  rw [section_area_exact]
  have h : rowCount[i.val]?.getD 0 ≤ rowCount[0]?.getD 0 ∧
      (30 ≤ i.val → rowCount[i.val]?.getD 0 ≤ rowCount[30]?.getD 0) :=
    of_decide_eq_true (List.all_eq_true.mp area_max_certificate i.val (List.mem_range.mpr i.isLt))
  exact h.2 hi

end SubadditiveProphet.Refined.ThreeDateCertificate
