import SubadditiveProphet.Refined.Assembly
import SubadditiveProphet.Refined.FourCertified
import SubadditiveProphet.Refined.FiveBasicTransfer
import SubadditiveProphet.Refined.FiveCertificate.Certificate

namespace SubadditiveProphet.Refined
open Filter Topology Finset

set_option maxRecDepth 4000

theorem aligned_four_basic_bound : AlignedBasicBound (· = 4) (fun _ _ _ => True) := by
  classical
  obtain ⟨e,he,h⟩ := uniform_four_basic_budget_verified
  have hshift : Tendsto (fun n => gridIndex n+2) atTop atTop := (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  refine ⟨fun n => e (gridIndex n+2),he.comp hshift,?_⟩
  filter_upwards [hshift.eventually h] with n h
  dsimp only
  intro hk J hJ _
  exact h hk ((gridIndex n+2)^12) _ J (fun j => j.val.witness) hJ

theorem aligned_middle_cover : AlignedCoverBound (fun n => 4 ≤ n ∧ n ≤ 7) := by
  apply aligned_middle_cover_of_basic_bounds aligned_four_basic_bound
  unfold AlignedBasicBound
  obtain ⟨e, he, h⟩ := Five.aligned_five_small_basic_budget Five.five_small_scalar_bound
  refine ⟨e, he, ?_⟩
  filter_upwards [h] with n h
  dsimp only at h ⊢
  intro hk J hJ hNear
  refine (h hk J hJ hNear).trans_eq ?_
  let k := gridIndex n + 2
  let budget (d : DecidableEq (RegularRecord k (k^12))) : ℝ :=
    (@basicBudget _ k (k^12) d hk J (fun j => j.val.witness) J : ℝ)
  exact congrArg budget (Subsingleton.elim _ _)

end SubadditiveProphet.Refined
