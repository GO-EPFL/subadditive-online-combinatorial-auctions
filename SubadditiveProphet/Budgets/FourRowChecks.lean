import SubadditiveProphet.Budgets.FourRowIntervals
import SubadditiveProphet.Budgets.FourCertificate
import SubadditiveProphet.Budgets.VectorBoxTree
import SubadditiveProphet.Verification.FourRecordSources

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Interval Separation Verification

def pairCap (R : Fin 11 → Box) (j : Fin 6) : ℚ :=
  min (R (pairAsAxis j)).hi (min (R 0).hi (if j=2 ∨ j=3 ∨ j=4 then (R 1).hi else 1))

private theorem pairOverlap_le_one (P : Profile) (j : Fin 6) : P.pairOverlap j ≤ 1 := by
  have hb : ∀ j : Fin 6, (fourSubsets (pairAsAxis j)).card = 2 := by decide
  have h := (P.duplicateRate_bounds (pairAsAxis j)).2
  rw [hb j] at h
  norm_num at h
  exact h

private theorem pairCap_bound (P : Profile) (R : Fin 11 → Box) (hP : Ordered P)
    (hR : ∀ j, (R j).Contains (P.duplicateRate j)) (j : Fin 6) :
    P.pairOverlap j ≤ (pairCap R j:ℝ) := by
  unfold pairCap
  rw [Rat.cast_min,Rat.cast_min]
  refine le_min (hR (pairAsAxis j)).2 (le_min (hP.1 j |>.trans (hR 0).2) ?_)
  split_ifs with hj
  · exact (hP.2 j hj).trans (hR 1).2
  · simpa only [Rat.cast_one] using pairOverlap_le_one P j

def LowerWeightCheck (R : Fin 11 → Box) (j : Fin 6) (w : ℚ) : Prop :=
  w = 0 ∨ w ≤ ((Box.pt 1).sub (Box.dyadicExpPoint (pairCap R j-1))).lo

instance (R : Fin 11 → Box) (j : Fin 6) (w : ℚ) : Decidable (LowerWeightCheck R j w) := by
  unfold LowerWeightCheck
  infer_instance

private theorem lower_weight_valid (P : Profile) (R : Fin 11 → Box) (hP : Ordered P)
    (hR : ∀ j, (R j).Contains (P.duplicateRate j)) (j : Fin 6) (w : ℚ)
    (hw : LowerWeightCheck R j w) : (w:ℝ) ≤ P.rivalWeight j := by
  rcases hw with rfl | h
  · rw [Rat.cast_zero]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (pairOverlap_le_one P j)))
  · have hi := (Box.contains_pt 1).sub (Box.dyadicExpPoint_contains (pairCap R j-1))
    push_cast at hi
    exact ((Rat.cast_le (K := ℝ)).mpr h).trans (hi.1.trans
      (sub_le_sub_left (Real.exp_le_exp.mpr (sub_le_sub_right (pairCap_bound P R hP hR j) 1)) 1))

def SourceCheck (R : Fin 11 → Box) : RowSource → Prop
  | .pairOrder j k => k=0 ∨ k=1 ∧ (j=2 ∨ j=3 ∨ j=4)
  | .boxLower _ | .boxUpper _ | .nearHit _ => True
  | .budgetFixed _ _ => ∀ j : Fin 6, (R (pairAsAxis j)).hi ≤ 1
  | .budgetLayer _ w ls => LayerDataValid w ls ∧ ∀ j, LowerWeightCheck R j (w j)

instance (R : Fin 11 → Box) (s : RowSource) : Decidable (SourceCheck R s) := by
  cases s <;> unfold SourceCheck
  case budgetLayer => unfold LayerDataValid; infer_instance
  all_goals infer_instance

def RowCheck (R : Fin 11 → Box) (s : RowSource) (v : Row) : Prop :=
  SourceCheck R s ∧ ∀ j : Fin 15,
    (((relaxedRow v)[j.val]?.getD 0 : ℤ) : ℚ) / 10^12 ≤ (vertexBox R j s).lo

instance (R : Fin 11 → Box) (s : RowSource) (v : Row) : Decidable (RowCheck R s v) := by
  unfold RowCheck
  infer_instance

theorem RowCheck.nonpositive (P : Profile) (D : WeightedDates P) (R : Fin 11 → Box)
    (hP : Ordered P) (hR : ∀ j, (R j).Contains (P.duplicateRate j))
    (hB : P.baseFour + P.premium D ≤ 0) (hN : G-4*(27/10000+beta)-P.nearHit ≤ 0)
    {s : RowSource} {v : Row} (h : RowCheck R s v) : rowValue P.weight (relaxedRow v) ≤ 0 := by
  have hs : P.mean (fun z => s.vertex R z) ≤ 0 := by
    cases s with
    | pairOrder j k => exact pairOrder_valid P hP R h.1
    | boxLower j => exact boxLower_valid P R j (hR j)
    | boxUpper j => exact boxUpper_valid P R j (hR j)
    | budgetLayer p w ls =>
      exact (budgetLayer_valid P D R p w ls hR h.1.1 (fun j => lower_weight_valid P R hP hR j _ (h.1.2 j))).trans hB
    | budgetFixed p ch => exact (budgetFixed_valid P D R p ch hR h.1).trans hB
    | nearHit p => exact (P.nearHitVertex_lower R _ hR).trans hN
  apply (relaxedRowValue_le P v (fun z => s.vertex R z) ?_).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
  intro j
  have hq := (Rat.cast_le (K := ℝ)).mpr (h.2 j)
  push_cast at hq
  have hr := (vertexBox_contains R j s (fun i => Rat.cast_le.mp ((hR i).1.trans (hR i).2))).1
  have he := (div_le_iff₀ (by positivity : (0:ℝ)<10^12)).mp (hq.trans hr)
  simpa only [mul_comm] using he

private theorem zip_exists_left {α β : Type} (xs : List α) (ys : List β) (hl : xs.length = ys.length)
    {a : α} (ha : a ∈ xs) : ∃ b, (a,b) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at ha
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y,List.mem_cons_self⟩
      · obtain ⟨b,hb⟩ := ih ys (by simpa using hl) ha
        exact ⟨b,List.mem_cons_of_mem _ hb⟩

def fourLeavesFast : List ((Fin 11 → Box) × Certificate) :=
  (fourRecordTree.vectorLeaves (Vector.ofFn fourRecordRoot)).map (fun item => (item.1.get,item.2))

theorem fourLeavesFast_eq : fourLeavesFast = fourRecordTree.leaves fourRecordRoot := by
  rw [fourLeavesFast, BoxTree.vectorLeaves_map]
  congr
  funext j
  exact Vector.getElem_ofFn j.isLt

def fourData := fourLeavesFast.zip fourRecordSources

def rowPass (R : Fin 11 → Box) (s : RowSource) (v : Row) : Bool :=
  let bounds := vertexBoxes R s
  decide (SourceCheck R s) && (List.finRange 15).all (fun j =>
    decide ((((relaxedRow v)[j.val]?.getD 0 : ℤ) : ℚ) / 10^12 ≤ (bounds j).lo))

theorem rowPass_sound {R : Fin 11 → Box} {s : RowSource} {v : Row} (h : rowPass R s v = true) :
    RowCheck R s v := by
  unfold rowPass at h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true ha,?_⟩
  intro j
  rw [← vertexBoxes_eq R s j]
  exact of_decide_eq_true (List.all_eq_true.mp hb j (List.mem_finRange j))

def checkLeaf (item : ((Fin 11 → Box) × Certificate) × List RowSource) : Bool :=
  let ((R,C),src) := item
  (C.length == src.length) && ((C.zip src).all fun (row,s) => rowPass R s row.2)

def fourRowsCertificate : Bool :=
  (fourLeavesFast.length == fourRecordSources.length) && fourData.all checkLeaf

private theorem checked_sources_cover
    (leaves : List ((Fin 11 → Box) × Certificate)) (descriptions : List (List RowSource))
    (h : ((leaves.length == descriptions.length) && (leaves.zip descriptions).all checkLeaf) = true)
    {R : Fin 11 → Box} {C : Certificate} (hRC : (R,C) ∈ leaves) {a : ℕ} {row : Row} (hr : (a,row) ∈ C) :
    ∃ s, RowCheck R s row := by
  obtain ⟨hL,hAll⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sources,hs⟩ := zip_exists_left leaves descriptions (by simpa using hL) hRC
  have hpass : checkLeaf ((R,C),sources) = true := List.all_eq_true.mp hAll _ hs
  unfold checkLeaf at hpass
  obtain ⟨hlen,hp⟩ := Bool.and_eq_true_iff.mp hpass
  obtain ⟨src,hsrc⟩ := zip_exists_left C sources (by simpa using hlen) hr
  exact ⟨src,rowPass_sound (List.all_eq_true.mp hp _ hsrc)⟩

set_option maxHeartbeats 2000000 in
theorem four_budget_of_checked_rows (hcert : fourRowsCertificate = true)
    (P : Profile) (D : WeightedDates P) (hP : Ordered P)
    (hN : G-4*(27/10000+beta) ≤ P.nearHit) : 0 < P.baseFour+P.premium D := by
  by_contra! hB
  apply fourRecord_excludes P
  intro R C hRC hR row hrow
  have hHC : (R,C) ∈ fourLeavesFast := by rwa [fourLeavesFast_eq]
  obtain ⟨src,hsrc⟩ := checked_sources_cover fourLeavesFast fourRecordSources hcert hHC hrow
  exact RowCheck.nonpositive P D R hP hR hB (sub_nonpos.mpr hN) hsrc

end SubadditiveProphet.Budgets.FourRecords
