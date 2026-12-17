import SubadditiveProphet.Refined.TwoFiniteAlgebra

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset

def binStage {n m : ℕ} (i : Fin n) (j : Fin m) : Fin (n*m) :=
  finProdFinEquiv (i,j)

def stageBin {n m : ℕ} (i : Fin (n*m)) : Fin n := ((finProdFinEquiv (m := n) (n := m)).symm i).1

@[simp] theorem stageBin_binStage {n m : ℕ} (i : Fin n) (j : Fin m) :
    stageBin (binStage i j) = i := by simp [stageBin,binStage]

theorem stage_date_in_bin {n m : ℕ} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    (i.val:ℝ)/(n:ℝ) < ((binStage i j).val+1:ℝ)/(n*m:ℝ) ∧
      ((binStage i j).val+1:ℝ)/(n*m:ℝ) ≤ (i.val+1:ℝ)/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj : (j.val:ℝ) < m := by exact_mod_cast j.isLt
  have hj₀ : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  have hstage : ((binStage i j).val:ℝ) = (i.val:ℝ)*(m:ℝ) + (j.val:ℝ) := by
    change (((j.val + m*i.val : ℕ) : ℝ)) = _
    push_cast
    ring
  rw [hstage]
  constructor
  · apply (lt_div_iff₀ (mul_pos hn hm')).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
    linarith only [hj₀]
  · apply (div_le_iff₀ (mul_pos hn hm')).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hn.ne']
    have h : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    nlinarith only [h]

theorem stage_predecessor_in_bin {n m : ℕ} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    (i.val:ℝ)/(n:ℝ) ≤ ((binStage i j).val:ℝ)/(n*m:ℝ) ∧
      ((binStage i j).val:ℝ)/(n*m:ℝ) ≤ (i.val+1:ℝ)/(n:ℝ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hstage : ((binStage i j).val:ℝ) = (i.val:ℝ)*(m:ℝ) + (j.val:ℝ) := by
    change (((j.val + m*i.val : ℕ) : ℝ)) = _
    push_cast
    ring
  refine ⟨?_,?_⟩
  · apply (le_div_iff₀ (mul_pos hn hm')).mpr
    rw [← mul_assoc,div_mul_cancel₀ _ hn.ne',hstage]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · exact (div_le_div_of_nonneg_right (by linarith : ((binStage i j).val:ℝ) ≤
      ((binStage i j).val:ℝ)+1) (by positivity)).trans (stage_date_in_bin hm i j).2

theorem later_bin_later_stage {n m : ℕ} {i i' : Fin n} (h : i < i') (j j' : Fin m) :
    binStage i j < binStage i' j' := by
  change j.val+m*i.val < j'.val+m*i'.val
  have hs : m*(i.val+1) ≤ m*i'.val := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  rw [Nat.mul_add, Nat.mul_one] at hs
  have hj := j.isLt
  omega

/-- The finite mass of the selected stages in one equal-size bin. -/
noncomputable def binWeight {n m : ℕ} (E : Finset (Fin (n*m))) (i : Fin n) : ℝ :=
  (((univ.filter fun j : Fin m => binStage i j ∈ E).card : ℕ) : ℝ)/(n*m:ℝ)

theorem binWeight_bounds {n m : ℕ} (hm : 0 < m) (E : Finset (Fin (n*m))) (i : Fin n) :
    0 ≤ binWeight E i ∧ binWeight E i ≤ 1/(n:ℝ) := by
  unfold binWeight
  have hk : (0:ℝ) < (n:ℝ)*m := mul_pos (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)) (by exact_mod_cast hm)
  refine ⟨by positivity, (div_le_iff₀ hk).mpr ?_⟩
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  rw [show (1/(n:ℝ))*((n:ℝ)*m) = m by field_simp]
  exact_mod_cast (show (univ.filter fun j : Fin m => binStage i j ∈ E).card ≤ m by
    simpa using card_filter_le (univ : Finset (Fin m)) (fun j => binStage i j ∈ E))

theorem sum_groups_eq {n m : ℕ} (E : Finset (Fin (n*m))) (B : Finset (Fin n))
    (f : Fin (n*m) → ℝ) :
    (∑ i ∈ E.filter (fun i => stageBin i ∈ B), f i) =
      ∑ b ∈ B, ∑ j ∈ univ.filter (fun j : Fin m => binStage b j ∈ E), f (binStage b j) := by
  classical
  calc
    _ = ∑ i, if i ∈ E ∧ stageBin i ∈ B then f i else 0 := by
      have he : E.filter (fun i => stageBin i ∈ B) =
          univ.filter (fun i => i ∈ E ∧ stageBin i ∈ B) := by
        ext i
        simp
      rw [he,sum_filter]
    _ = ∑ p : Fin n × Fin m, if binStage p.1 p.2 ∈ E ∧ p.1 ∈ B then f (binStage p.1 p.2) else 0 := by
      apply (Fintype.sum_equiv finProdFinEquiv _ _ ?_).symm
      intro p
      change _ = if binStage p.1 p.2 ∈ E ∧ stageBin (binStage p.1 p.2) ∈ B then f (binStage p.1 p.2) else 0
      rw [stageBin_binStage]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ i, if i ∈ B then ∑ j : Fin m, if binStage i j ∈ E then f (binStage i j) else 0 else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ B <;> simp [hi]
        _ = _ := by
          rw [← sum_filter]
          simp [sum_filter]

theorem binned_sum_upper {n m : ℕ} (E : Finset (Fin (n*m))) (B : Finset (Fin n))
    (f : Fin (n*m) → ℝ) (upper : Fin n → ℝ)
    (hf : ∀ i ∈ E, stageBin i ∈ B → f i ≤ upper (stageBin i)) :
    (∑ i ∈ E.filter (fun i => stageBin i ∈ B), f i)/(n*m:ℝ) ≤
      ∑ b ∈ B, upper b*binWeight E b := by
  classical
  rw [sum_groups_eq, sum_div]
  apply sum_le_sum
  intro b hb
  have h := sum_le_sum (s := univ.filter (fun j : Fin m => binStage b j ∈ E))
    (fun j hj => by
      have hs : stageBin (binStage b j) ∈ B := by simpa using hb
      simpa only [stageBin_binStage] using hf (binStage b j) (mem_filter.mp hj).2 hs)
  simp only [sum_const,nsmul_eq_mul] at h
  apply (div_le_div_of_nonneg_right h (by positivity)).trans_eq
  unfold binWeight
  ring

theorem sum_binWeight {n m : ℕ} (E : Finset (Fin (n*m))) (B : Finset (Fin n)) :
    (∑ b ∈ B, binWeight E b) =
      (((E.filter fun i => stageBin i ∈ B).card : ℕ):ℝ)/(n*m:ℝ) := by
  have h := sum_groups_eq E B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  unfold binWeight
  rw [← sum_div, ← h]

/-- Every strictly later bin contributes its entire rate to the discrete
future average. Omitting the rest of the current bin is safe. -/
theorem tail_ge_later_bins {n m : ℕ} (hm : 0 < m) (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i)
    (i : Fin n) (j : Fin m) :
    (∑ b ∈ univ.filter (i < ·), q b)/(n:ℝ) ≤
      discreteTail (fun s : Fin (n*m) => q (stageBin s)) (binStage i j) := by
  classical
  let B := (univ : Finset (Fin n)).filter (i < ·)
  let S := (B ×ˢ (univ : Finset (Fin m))).map finProdFinEquiv.toEmbedding
  have hs : S ⊆ univ.filter (binStage i j < ·) := by
    intro s hs
    obtain ⟨⟨b,j'⟩,hmem,rfl⟩ := mem_map.mp hs
    have hi := (mem_filter.mp (mem_product.mp hmem).1).2
    exact mem_filter.mpr ⟨mem_univ _,later_bin_later_stage hi j j'⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hs (fun s _ _ => hq (stageBin s))
  unfold discreteTail
  apply le_trans _ (div_le_div_of_nonneg_right hsum (by positivity))
  apply le_of_eq
  dsimp [S]
  rw [sum_map, sum_product]
  change (∑ b ∈ B,q b)/(n:ℝ) = (∑ b ∈ B, ∑ j : Fin m, q (stageBin (binStage b j)))/((n*m:ℕ):ℝ)
  simp only [stageBin_binStage,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  change (∑ b ∈ B,q b)/(n:ℝ) = (m:ℝ)*(∑ b ∈ B,q b)/(n*m:ℝ)
  field_simp

end SubadditiveProphet.Refined.TwoBaseline
