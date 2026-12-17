import SubadditiveProphet.Refined.TwoAlignedChecker
import SubadditiveProphet.Refined.TwoProfile

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset Budgets.Interval

noncomputable section

theorem indexed_bin_early {n m : ℕ} (hN : 16 ∣ n) (i : Fin (n*m)) :
    (makeBin n (stageBin i).val).early = true ↔ Schedule.early i := by
  let p := finProdFinEquiv.symm i
  have hp : binStage p.1 p.2 = i := finProdFinEquiv.apply_symm_apply i
  rw [← hp,stageBin_binStage]
  simpa [makeBin] using (early_of_bin_iff hN p.1 p.2).symm


/-- Identify the arithmetic checker phases with the market's actual
coincident early and late dates. -/
theorem aligned_box_margin {n m q : ℕ} (hm : 0 < m) (hn : 0 < n) (hN : 16 ∣ n)
    (W : Fin 2 → Construction.Path (n*m) q) (R : Rectangle) (te tz : ℚ)
    (hGeo : ∀ i < n, binGeometryValid n i = true) (hcheck : passesWith n ((List.range n).map (makeBin n)) R te tz = true)
    (he : R.x.Contains (earlyOverlap W)) (hz : R.y.Contains (lateOverlap W))
    (helo : 0 ≤ R.x.lo) (hzlo : 0 ≤ R.y.lo) (hehi : R.x.hi ≤ 5/16) :
    let e := earlyOverlap W
    let z := lateOverlap W
    let x := overlapFraction W
    let f := r^2*Real.exp x
    let qStage (i : Fin (n*m)) : ℝ := binRate (R.x.hi + R.y.hi) (makeBin n (stageBin i).val)
    let L := referenceLoss e x f qStage
    (∀ i, 0 ≤ qStage i ∧ qStage i ≤ incrementSlope (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ)) ∧
      qStage i*x ≤ incrementRoom (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ))) ∧
    (if x ≤ 1/16 then x/500 else complementaryCredit) ≤
      excess e z ((∑ i ∈ earlyDates (n*m), referenceX₀ i)/(n*m:ℝ))
        ((∑ i ∈ earlySharedDates W, L i)/(n*m:ℝ)) ((∑ i ∈ lateSharedDates W, L i)/(n*m:ℝ)) := by
  let E := synchronousDates W
  have hEarly : (univ : Finset (Fin (n*m))).filter (fun i => (makeBin n (stageBin i).val).early = true) =
      earlyDates (n*m) := by
    ext i
    simp [earlyDates,indexed_bin_early hN]
  have hEarlyShared : E.filter (fun i => (makeBin n (stageBin i).val).early = true) = earlySharedDates W := by
    ext i
    simp [earlySharedDates,indexed_bin_early hN,E]
  have hLateShared : E.filter (fun i => (makeBin n (stageBin i).val).early = false) = lateSharedDates W := by
    ext i
    simp [lateSharedDates,← Bool.eq_false_eq_not_eq_true,indexed_bin_early hN,E]
  have heq : phaseMass E true = earlyOverlap W := by rw [phaseMass,hEarlyShared,earlyOverlap,Nat.cast_mul]
  have hzq : phaseMass E false = lateOverlap W := by rw [phaseMass,hLateShared,lateOverlap,Nat.cast_mul]
  have he₀ : R.x.Contains (phaseMass E true) := by rwa [heq]
  have hz₀ : R.y.Contains (phaseMass E false) := by rwa [hzq]
  have h := aligned_checker_margin hm hn E R te tz hGeo hcheck he₀ hz₀ helo hzlo hehi
  dsimp only at h ⊢
  rwa [heq,hzq,overlap_split,hEarly,hEarlyShared,hLateShared] at h

end

end SubadditiveProphet.Refined.TwoBaseline
