import SubadditiveProphet.Refined.ThreeRecordBinBound
import SubadditiveProphet.Refined.ThreeScalarReplay

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open Finset ThreeDyadic
open scoped BigOperators

private abbrev R (x : ℤ) : ℝ := (value x : ℝ)

private theorem R_zero : R 0 = 0 := by simp [value]
private theorem R_add (a b : ℤ) : R (a+b) = R a+R b := by unfold R value; push_cast; ring
private theorem R_sub (a b : ℤ) : R (a-b) = R a-R b := by unfold R value; push_cast; ring
private theorem R_mono : Monotone R := by
  intro x y h
  apply Rat.cast_le.mpr
  unfold value
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit])

private theorem R_max (a b : ℤ) : R (max a b) = max (R a) (R b) := by
  rcases le_total a b with ha | hb
  · rw [max_eq_right ha,max_eq_right (R_mono ha)]
  · rw [max_eq_left hb,max_eq_left (R_mono hb)]

private theorem R_sum (l : List ℤ) : R l.sum = (l.map R).sum := by
  induction l with
  | nil => exact R_zero
  | cons a l ih => simp only [List.sum_cons,List.map_cons,R_add,ih]

private theorem sum_excess (xs : List ℤ) (threshold : ℤ) :
    R ((xs.map fun x => max 0 (x-threshold)).sum) =
      ∑ i : Fin xs.length, max (R xs[i]-R threshold) 0 := by
  rw [R_sum,List.map_map]
  simp only [Function.comp_def,R_max,R_zero,R_sub]
  conv_lhs => rw [← List.ofFn_get xs, List.map_ofFn, List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  exact max_comm ..

/-- A checked threshold bounds the mean on any subcollection with the
prescribed lower length bound. No assertion about which bins were sorted
or which threshold was chosen enters its proof. -/
theorem thresholdAverage_sound {n : ℕ} (hn : 0 < n) (xs : List ℤ) (mass threshold : ℤ)
    (hvalid : thresholdValid n mass threshold xs = true)
    (dateMass : Fin xs.length → ℝ)
    (hm : ∀ j, 0 ≤ dateMass j ∧ dateMass j ≤ 1/(n:ℝ))
    (hsize : R mass ≤ ∑ j, dateMass j) :
    (∑ j, dateMass j * R xs[j]) ≤ R (thresholdAverage n mass threshold xs) * ∑ j, dateMass j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases hSmall : mass*n ≤ unit
  · rw [thresholdAverage,if_pos hSmall]
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have hX := of_decide_eq_true
      (List.all_eq_true.mp (show xs.all (fun x => decide (x≤threshold)) = true from
        by simpa only [thresholdValid,if_pos hSmall] using hvalid) xs[j] (List.getElem_mem _))
    rw [mul_comm (R threshold)]
    exact mul_le_mul_of_nonneg_left (R_mono hX) (hm j).1
  · have hmN : 0 < mass*n := (show 0 < unit from by norm_num [unit]).trans (lt_of_not_ge hSmall)
    have hm' : 0 < R mass := by
      have h' : 0 < mass := Int.pos_of_mul_pos_left hmN (by exact_mod_cast hn)
      exact Rat.cast_pos.mpr (div_pos (by exact_mod_cast h') (by norm_num [unit]))
    have hdiv := (Rat.cast_le (K := ℝ)).mpr (div_le_value_divHi
      ((xs.map fun x => max 0 (x-threshold)).sum) (mass*n) hmN)
    rw [Rat.cast_div] at hdiv
    change R ((xs.map fun x => max 0 (x-threshold)).sum) / R (mass*n) ≤ _ at hdiv
    rw [sum_excess] at hdiv
    have he : R (mass*n) = R mass * n := by unfold R value; push_cast; ring
    rw [he] at hdiv
    have hsum := ThreeRecords.partial_grid_sum_le_length_mul (univ : Finset (Fin xs.length)) (fun j => R xs[j]) dateMass
      (by positivity : 0 ≤ 1/(n:ℝ)) hm' (fun j _ => hm j) hsize (t := R threshold)
    rw [thresholdAverage,if_neg hSmall,R_add,mul_comm (R threshold + _)]
    apply hsum.trans
    apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun j _ => (hm j).1))
    apply add_le_add (le_refl _)
    have hd : (1/(n:ℝ))/R mass*(∑ j : Fin xs.length, max (R xs[j]-R threshold) 0) =
        (∑ j : Fin xs.length, max (R xs[j]-R threshold) 0)/(R mass * n) := by
      field_simp [hm'.ne',hn'.ne']
    exact hd.le.trans hdiv

end SubadditiveProphet.Refined.ThreeScalarReplay
