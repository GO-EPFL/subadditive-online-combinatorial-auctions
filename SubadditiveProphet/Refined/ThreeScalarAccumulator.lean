import SubadditiveProphet.Refined.ThreeScalarReplay
import Mathlib.Data.Real.Basic

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (x : ℤ) : ℝ := (value x:ℚ)

private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring

private theorem R_sum (xs : List ℤ) : R xs.sum = (xs.map R).sum := by
  induction xs with
  | nil => norm_num [R,value]
  | cons x xs ih => simp only [List.sum_cons,List.map_cons,R_add,ih]

private theorem R_ediv_lower (a d : ℤ) (hd : 0 < d) :
    R (a/d) ≤ R a/(d:ℝ) := by
  have hz := Int.ediv_mul_le a hd.ne'
  have h' : ((a/d:ℤ):ℝ)*d ≤ a := by exact_mod_cast hz
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [R,value,Rat.cast_div,Rat.cast_intCast]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hd').2 h') (by norm_num [unit])

private theorem R_ceil_average (xs : List ℤ) (n : ℕ) (hn : 0<n) :
    (xs.map R).sum/n ≤ R ((xs.sum+n-1)/n) := by
  rw [← R_sum]
  have hnZ : 0 < (n:ℤ) := by exact_mod_cast hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hz := Int.lt_ediv_add_one_mul_self (xs.sum+n-1) hnZ
  rw [add_mul,one_mul] at hz
  have hz' : xs.sum ≤ ((xs.sum+n-1)/n)*(n:ℤ) := by omega
  have h' : (xs.sum:ℝ) ≤ (((xs.sum+n-1)/n:ℤ):ℝ)*n := by exact_mod_cast hz'
  simp only [R,value,Rat.cast_div,Rat.cast_intCast]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hnR).2 h') (by norm_num [unit])

/-- The grid's two candidate mean costs are obtained by rounding up, including
the signed case. The actual profile may choose either grid column throughout. -/
theorem grid_mean_sound (n : ℕ) (hn : 0<n) (higher : Bool) :
    (((makeGrid n).bins.map fun b => if higher then R b.sharp else R b.loss).sum)/n ≤
      R (if higher then (makeGrid n).meanSharp else (makeGrid n).meanLoss) := by
  cases higher
  · simpa only [Bool.false_eq_true,ite_false,makeGrid,List.map_map,Function.comp_def] using
      R_ceil_average ((makeGrid n).bins.map Bin.loss) n hn
  · simpa only [ite_true,makeGrid,List.map_map,Function.comp_def] using
      R_ceil_average ((makeGrid n).bins.map Bin.sharp) n hn

/-- Each update of the suffix ledger rounds down the mass of the next bin. -/
theorem suffix_add_sound (acc w : ℤ) (n : ℕ) (hn : 0<n) :
    R (acc+w/n) ≤ R acc+R w/n := by
  rw [R_add]
  simpa only [Int.cast_natCast] using add_le_add (le_refl (R acc)) (R_ediv_lower w (n:ℤ) (by exact_mod_cast hn))

/-- Repeated downward rounding stays below the mean of any suffix, so the
accumulator supplies a valid lower bound on all future whole bins. -/
theorem suffix_fold_sound (n : ℕ) (hn : 0<n) (xs : List ℤ) (acc : ℤ) :
    R (xs.foldl (fun total w => total+w/n) acc) ≤ R acc+(xs.map R).sum/n := by
  induction xs generalizing acc with
  | nil => simp [R]
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,add_div,← add_assoc]
    exact (ih (acc+x/n)).trans (add_le_add (suffix_add_sound acc x n hn) le_rfl)


private def matchingColumns (a : Acc) : Prop :=
  a.common.length = a.pairs.length ∧ a.diff = List.zipWith (·-·) a.common a.pairs

private theorem stage_matching (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (a : Acc) (ib : Bin × ℕ) (h : matchingColumns a) :
    matchingColumns (stage B g c policy a ib) := by
  exact ⟨congrArg Nat.succ h.1,by
    change (_ :: a.diff) = _ :: List.zipWith (·-·) a.common a.pairs
    rw [h.2]⟩

private theorem stage_fold_matching (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (data : List (Bin × ℕ)) (a : Acc) (h : matchingColumns a) :
    let a' := data.foldl (stage B g c policy) a
    matchingColumns a' ∧ a'.common.length = a.common.length+data.length := by
  induction data generalizing a with
  | nil => exact ⟨h,rfl⟩
  | cons ib data ih =>
    obtain ⟨h',hLen⟩ := ih (stage B g c policy a ib) (stage_matching B g c policy a ib h)
    refine ⟨h',?_⟩
    change (data.foldl (stage B g c policy) (stage B g c policy a ib)).common.length =
      a.common.length+(data.length+1)
    rw [hLen]
    change a.common.length+1+data.length = _
    omega

theorem computeAcc_columns (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy) :
    let a := computeAcc B g c policy
    a.common.length = g.bins.length ∧ a.pairs.length = g.bins.length ∧
      a.diff.length = g.bins.length ∧ a.diff = List.zipWith (·-·) a.common a.pairs := by
  let data := g.bins.zipIdx.reverse
  let base : Acc := {}
  let a := computeAcc B g c policy
  have h := stage_fold_matching B g c policy data base ⟨rfl,rfl⟩
  have hLen : a.common.length = g.bins.length := by
    change (data.foldl (stage B g c policy) base).common.length = _
    simpa [base,data] using h.2
  have hMatch : matchingColumns a := h.1
  have hPairs := hMatch.1.symm.trans hLen
  have hDiff : a.diff.length = g.bins.length := by
    rw [hMatch.2,List.length_zipWith,hLen,hPairs,min_self]
  exact ⟨hLen,hPairs,hDiff,hMatch.2⟩

end SubadditiveProphet.Refined.ThreeScalarReplay
