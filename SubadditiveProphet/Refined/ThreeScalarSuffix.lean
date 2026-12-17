import SubadditiveProphet.Refined.ThreeScalarAccumulator

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (a : ℤ) : ℝ := (value a:ℚ)

def foldStages (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy) (xs : List (Bin × ℕ)) :
    Acc :=
  xs.reverse.foldl (stage B g c policy) {}

private theorem foldStages_cons (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (b : Bin × ℕ) (xs : List (Bin × ℕ)) :
    foldStages B g c policy (b::xs) = stage B g c policy (foldStages B g c policy xs) b := by
  simp [foldStages,List.reverse_cons,List.foldl_append]

def commonRate (c : Conditions) (b : Bin) : ℤ :=
  3*mul (unit+c.v) (capped b.slope b.room c.roomLength)

def pairRate (c : Conditions) (b : Bin) : ℤ :=
  2*mul c.v (capped b.slope b.room c.roomLength)

/-- The two recorded loss columns use the suffix strictly after the
current bin. The current bin does not contribute to either suffix. -/
theorem folded_stage_columns (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) (i : ℕ) (h : i<xs.length) :
    let current := xs[i]
    let suffix := foldStages B g c policy (xs.drop (i+1))
    let atCurrent := stage B g c policy suffix current
    (foldStages B g c policy xs).common[i]? = atCurrent.common.head? ∧
    (foldStages B g c policy xs).pairs[i]? = atCurrent.pairs.head? ∧
    (foldStages B g c policy xs).diff[i]? = atCurrent.diff.head? := by
  induction xs generalizing i with
  | nil => simp at h
  | cons b xs ih =>
    cases i with
    | zero =>
      rw [foldStages_cons]
      exact ⟨rfl,rfl,rfl⟩
    | succ i =>
      have hi : i<xs.length := by simpa using h
      rw [foldStages_cons]
      exact ih i hi

private theorem foldStages_W (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) :
    (foldStages B g c policy xs).W =
      ((xs.reverse).map (fun b => commonRate c b.1)).foldl (fun (t w : ℤ) => t+w/g.n) 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [foldStages_cons,List.reverse_cons,List.map_append,List.foldl_append]
    change (foldStages B g c policy xs).W+commonRate c b.1/g.n =
      (xs.reverse.map (fun b => commonRate c b.1)).foldl (fun (t w : ℤ) => t+w/g.n) 0+commonRate c b.1/g.n
    rw [ih]

private theorem foldStages_P (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) :
    (foldStages B g c policy xs).P =
      ((xs.reverse).map (fun b => pairRate c b.1)).foldl (fun (t w : ℤ) => t+w/g.n) 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [foldStages_cons,List.reverse_cons,List.map_append,List.foldl_append]
    change (foldStages B g c policy xs).P+pairRate c b.1/g.n =
      (xs.reverse.map (fun b => pairRate c b.1)).foldl (fun (t w : ℤ) => t+w/g.n) 0+pairRate c b.1/g.n
    rw [ih]

/-- The suffix ledgers used by the checker are real lower bounds on the
sum of the corresponding rates of the retained future bins. -/
theorem foldStages_suffix_sound (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) (hg : 0<g.n) :
    R (foldStages B g c policy xs).W ≤ (xs.map fun b => R (commonRate c b.1)).sum/g.n ∧
    R (foldStages B g c policy xs).P ≤ (xs.map fun b => R (pairRate c b.1)).sum/g.n := by
  constructor
  · rw [foldStages_W]
    let ys := (xs.reverse).map (fun b => commonRate c b.1)
    have hh := suffix_fold_sound g.n hg ys 0
    change R (ys.foldl (fun (t w : ℤ) => t+w/g.n) 0) ≤ R 0+(ys.map R).sum/g.n at hh
    dsimp only [ys] at hh
    simpa only [R,value,Rat.cast_zero,Int.cast_zero,zero_div,zero_add,List.map_map,Function.comp_def,
      List.map_reverse,List.sum_reverse] using hh
  · rw [foldStages_P]
    let ys := (xs.reverse).map (fun b => pairRate c b.1)
    have hh := suffix_fold_sound g.n hg ys 0
    change R (ys.foldl (fun (t w : ℤ) => t+w/g.n) 0) ≤ R 0+(ys.map R).sum/g.n at hh
    dsimp only [ys] at hh
    simpa only [R,value,Rat.cast_zero,Int.cast_zero,zero_div,zero_add,List.map_map,Function.comp_def,
      List.map_reverse,List.sum_reverse] using hh


/-- At every stored bin the maxima dominate the local pair rate and
the signed difference between the common rate and the selected common
rebate slope. -/
theorem foldStages_bin_maxima (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) (b : Bin × ℕ) (hb : b ∈ xs) :
    let q := capped b.1.slope b.1.room c.roomLength
    let u := unanimousTerms B c policy b.1 (decide (16*b.2<5*g.n)) q
    pairRate c b.1 ≤ (foldStages B g c policy xs).pmax ∧
      commonRate c b.1-u.coefficient ≤ (foldStages B g c policy xs).wmax := by
  induction xs with
  | nil => simp at hb
  | cons a xs ih =>
    rw [foldStages_cons]
    rcases List.mem_cons.mp hb with rfl | ht
    · exact ⟨le_max_right _ _,le_max_right _ _⟩
    · obtain ⟨hp,hw⟩ := ih ht
      exact ⟨hp.trans (le_max_left _ _),hw.trans (le_max_left _ _)⟩

/-- Acceptance checks the maximum date-loss column and the pair-rate
upper bound at every bin. -/
theorem foldStages_bin_valid (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) (b : Bin × ℕ) (hb : b ∈ xs)
    (hValid : (foldStages B g c policy xs).valid = true) :
    (if c.higher then b.1.sharp else b.1.loss) ≤ g.maxLoss ∧ pairRate c b.1 ≤ c.pUpper := by
  induction xs with
  | nil => simp at hb
  | cons a xs ih =>
    rw [foldStages_cons] at hValid
    change ((foldStages B g c policy xs).valid &&
      decide ((if c.higher then a.1.sharp else a.1.loss)≤g.maxLoss ∧ pairRate c a.1≤c.pUpper))=true at hValid
    obtain ⟨hTail,hHead⟩ := Bool.and_eq_true_iff.mp hValid
    rcases List.mem_cons.mp hb with rfl | ht
    · exact of_decide_eq_true hHead
    · exact ih ht hTail

theorem foldStages_pair_max_upper (B : Bounds) (g : Grid) (c : Conditions) (policy : Policy)
    (xs : List (Bin × ℕ)) (hP : 0 ≤ c.pUpper)
    (hValid : (foldStages B g c policy xs).valid = true) :
    (foldStages B g c policy xs).pmax ≤ c.pUpper := by
  induction xs with
  | nil => exact hP
  | cons a xs ih =>
    have hHead := (foldStages_bin_valid B g c policy (a::xs) a List.mem_cons_self hValid).2
    rw [foldStages_cons] at hValid ⊢
    have hTail : (foldStages B g c policy xs).valid = true := (Bool.and_eq_true_iff.mp hValid).1
    exact max_le (ih hTail) hHead

end SubadditiveProphet.Refined.ThreeScalarReplay
