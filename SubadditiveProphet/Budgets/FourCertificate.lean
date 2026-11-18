import SubadditiveProphet.Budgets.FourBudgetRows
import SubadditiveProphet.Verification.FourRecordData

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Interval Separation Verification
noncomputable section

/-- The generated rows have enough positive separation to allow certified
rounding with one million lattice units of extra slack in each coefficient. -/
def relaxedRow (v : Row) : Row := v.map fun z => z-(10^6 : ℤ)

def relaxedCertificate (C : Certificate) : Certificate := C.map fun (a,v) => (a,relaxedRow v)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem relaxed_pass : fourRecordLeaves.all (passes ∘ relaxedCertificate) = true := by
  decide +kernel

theorem relaxedRowValue_le (P : Profile) (v : Row) (f : Fin 15 → ℝ)
    (h : ∀ j : Fin 15, (((relaxedRow v)[j.val]?.getD 0 : ℤ) : ℝ) ≤ (10^12 : ℝ)*f j) :
    rowValue P.weight (relaxedRow v) ≤ (10^12 : ℝ)*P.mean f := by
  unfold rowValue Profile.mean
  rw [mul_sum]
  refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (h j) (P.nonneg j)).trans_eq ?_
  ring

theorem fourRecordRoot_contains (P : Profile) : ∀ j, (fourRecordRoot j).Contains (P.duplicateRate j) := by
  have hx : ∀ j : Fin 11, ((fourSubsets j).card-1 : ℕ) = (if j.val<6 then 1 else if j.val<10 then 2 else 3) := by decide
  intro j
  obtain ⟨h₀,h₁⟩ := P.duplicateRate_bounds j
  refine ⟨by simpa [fourRecordRoot] using h₀,?_⟩
  unfold fourRecordRoot
  rw [hx j] at h₁
  split_ifs <;> simpa [*] using h₁

/-- Every four-record profile lies in a verified separating leaf. To use the
certificate, each selected row must follow from the corresponding inequalities
on that leaf's box. -/
theorem fourRecord_excludes (P : Profile)
    (h : ∀ R C, (R,C) ∈ fourRecordTree.leaves fourRecordRoot → (∀ j, (R j).Contains (P.duplicateRate j)) →
      ∀ row ∈ C, rowValue P.weight (relaxedRow row.2) ≤ 0) : False := by
  obtain ⟨R,C,hRC,hC,hR⟩ := fourRecordTree_covers P.duplicateRate (fourRecordRoot_contains P)
  have ok := List.all_eq_true.mp relaxed_pass C hC
  exact excludes _ ok P.weight P.nonneg P.total (by
    intro z hz
    obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hz
    exact h R C hRC hR row hrow)

end
end SubadditiveProphet.Budgets.FourRecords
