import SubadditiveProphet.Budgets.FourRowChecks

namespace SubadditiveProphet.Budgets.FourRecords

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private theorem all_of_blocks {α : Type} (p : α → Bool) (size count : Nat)
    (xs : List α) (hLen : xs.length ≤ count*size)
    (hCheck : ∀ i : Fin count, ((xs.drop (i.val*size)).take size).all p = true) :
    xs.all p = true := by
  induction count generalizing xs with
  | zero =>
    rw [Nat.zero_mul] at hLen
    have h : xs.length = 0 := by omega
    have he : xs = [] := List.length_eq_zero_iff.mp h
    simp [he]
  | succ n ih =>
    have h₀ := hCheck 0
    change ((xs.drop (0*size)).take size).all p = true at h₀
    rw [Nat.zero_mul,List.drop_zero] at h₀
    have hTail : (xs.drop size).all p = true := by
      apply ih
      · rw [List.length_drop]
        rw [Nat.succ_mul] at hLen
        omega
      · intro i
        have h := hCheck i.succ
        change ((xs.drop ((i.val+1)*size)).take size).all p = true at h
        simpa only [List.drop_drop,Nat.succ_mul,Nat.add_comm] using h
    calc
      xs.all p = ((xs.take size) ++ (xs.drop size)).all p :=
        congrArg (fun t => t.all p) (List.take_append_drop size xs).symm
      _ = true := by
        rw [List.all_append]
        exact Bool.and_eq_true_iff.mpr ⟨h₀,hTail⟩

def fourRowBlockPass (i : Fin 43) : Bool :=
  ((fourData.drop (i.val*8)).take 8).all checkLeaf

/-- Assemble the closed batches without recomputing their arithmetic. -/
theorem fourRowsCertificate_of_blocks (h : ∀ i : Fin 43, fourRowBlockPass i = true) :
    fourRowsCertificate = true := by
  unfold fourRowsCertificate
  apply Bool.and_eq_true_iff.mpr
  have hLen : fourData.length ≤ 43*8 := by decide +kernel
  exact ⟨by decide +kernel, all_of_blocks checkLeaf 8 43 fourData hLen h⟩

end SubadditiveProphet.Budgets.FourRecords
