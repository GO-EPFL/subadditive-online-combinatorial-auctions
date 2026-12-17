import SubadditiveProphet.Refined.TwoComplementaryModel
import SubadditiveProphet.Refined.LabelMarginals

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition IndependentTests
noncomputable section
variable {k q : ℕ}

theorem activeLabels_mono {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q) (c : Column k q) :
    activeFiberLabels ∅ P c ⊆ activeFiberLabels ∅ Q c := by
  unfold activeFiberLabels
  simp only [notMem_empty,if_false]
  intro a ha
  obtain ⟨r,hr,ha'⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨r,h hr,ha'⟩

def labelEmbedding {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q) :
    (Σ c, activeFiberLabels ∅ P c) ↪ (Σ c, activeFiberLabels ∅ Q c) where
  toFun x := ⟨x.1,⟨x.2.val,activeLabels_mono h _ x.2.property⟩⟩
  inj' x y hEq := by
    have hc : x.1 = y.1 := congrArg (fun z : Σ c, activeFiberLabels ∅ Q c => z.1) hEq
    have hv : x.2.val = y.2.val := congrArg (fun z : Σ c, activeFiberLabels ∅ Q c => z.2.val) hEq
    exact Sigma.subtype_ext hc hv

theorem pathTest_embedding_eq {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q)
    (r : Construction.Path k q) (hr : r ∈ P) (i : Fin k) :
    labelEmbedding h (pathTest r (fun _ => mem_activeFiberLabels hr (notMem_empty _)) i) =
      pathTest r (fun _ => mem_activeFiberLabels (h hr) (notMem_empty _)) i := rfl

theorem modelOracle_pullLabels {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q)
    (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i : Fin k)
    (z : Finset (Σ c, activeFiberLabels ∅ Q c)) (r : Construction.Path k q) (hr : r ∈ P) (d : Fin k) :
    modelOracle R j i P (pullLabels (labelEmbedding h) z) (r d) d ↔ modelOracle R j i Q z (r d) d := by
  unfold modelOracle insertedTestOracle
  apply or_congr_right
  constructor
  · rintro ⟨ha,hm⟩
    exact ⟨activeLabels_mono h _ ha,(mem_pullLabels ..).mp hm⟩
  · rintro ⟨_,hm⟩
    exact ⟨mem_activeFiberLabels hr (notMem_empty _),(mem_pullLabels ..).mpr hm⟩

theorem modelBulk_pullLabels {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q)
    (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i : Fin k) (d : BulkHitTest i (twoPaths R j i))
    (hd : d.paths ⊆ P) (z : Finset (Σ c, activeFiberLabels ∅ Q c)) :
    testIndicator d.accepts (modelOracle R j i Q z) =
      testIndicator d.accepts (modelOracle R j i P (pullLabels (labelEmbedding h) z)) := by
  exact (testIndicator_congr (d.accepts_congr (fun r hr a => modelOracle_pullLabels h R j i z r (hd hr) a))).symm

theorem pathTests_map {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q)
    (r : Construction.Path k q) (hr : r ∈ P) (S : Finset (Fin k)) :
    (S.map (pathTest r (fun _ => mem_activeFiberLabels hr (notMem_empty _)))).map (labelEmbedding h) =
      S.map (pathTest r (fun _ => mem_activeFiberLabels (h hr) (notMem_empty _))) := by
  rw [map_map]
  congr 1

theorem stageMask_map {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q)
    (R : Fin 2 → RegularRecord k q) (i : Fin k) (j : Fin 2) (hP : ∀ j, twoPaths R j ∈ P) :
    (StageMasks.prefixTests (model_label_mem R P hP) j i ∪ StageMasks.deficit (model_label_mem R P hP) j i).map
      (labelEmbedding h) = StageMasks.prefixTests (model_label_mem R Q (fun j => h (hP j))) j i ∪
        StageMasks.deficit (model_label_mem R Q (fun j => h (hP j))) j i := by
  unfold StageMasks.prefixTests StageMasks.deficit
  simp only [map_union]
  rw [pathTests_map h (twoPaths R j) (hP j) (Iio i),
    pathTests_map h (twoPaths R j.rev) (hP j.rev) (synchronousDates (twoPaths R)),
    pathTests_map h (twoPaths R j.rev) (hP j.rev) (deficitRivalDates (twoPaths R) j i)]

theorem stageMean_marginal (R : Fin 2 → RegularRecord k q) (j : Fin 2) (i t : Fin k)
    (d : BulkHitTest i (twoPaths R j i)) {P Q : Finset (Construction.Path k q)} (h : P ⊆ Q)
    (hd : d.paths ⊆ P) (hP : ∀ j, twoPaths R j ∈ P)
    {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let A := model_label_mem R P hP
    let B := model_label_mem R Q (fun j => h (hP j))
    forcedMean hp hp' (StageMasks.prefixTests B j i ∪ StageMasks.deficit B j i)
        {pathTest (twoPaths R j.rev) (B j.rev) t} (fun bits => testIndicator d.accepts (modelOracle R j i Q bits)) =
      forcedMean hp hp' (StageMasks.prefixTests A j i ∪ StageMasks.deficit A j i)
        {pathTest (twoPaths R j.rev) (A j.rev) t} (fun bits => testIndicator d.accepts (modelOracle R j i P bits)) := by
  dsimp only
  rw [← stageMask_map h R i j hP]
  simp_rw [modelBulk_pullLabels h R j i d hd]
  have hS : ({pathTest (twoPaths R j.rev) (model_label_mem R P hP j.rev) t} : Finset _).map (labelEmbedding h) =
    {pathTest (twoPaths R j.rev) (model_label_mem R Q (fun j => h (hP j)) j.rev) t} := by
    rw [map_singleton]
    exact congrArg singleton (pathTest_embedding_eq h (twoPaths R j.rev) (hP j.rev) t)
  rw [← hS]
  exact forcedMean_pullLabels hp hp' (labelEmbedding h) _ _
    (fun bits => testIndicator d.accepts (modelOracle R j i P bits))

end
end SubadditiveProphet.Refined.TwoBaseline
