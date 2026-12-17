import SubadditiveProphet.Refined.FourLocalRebate
import SubadditiveProphet.Refined.FourDateWeights
import SubadditiveProphet.Budgets.FourEmpirical

namespace SubadditiveProphet.Refined
open Finset CommonPartition Budgets.FourRecords

noncomputable section

def stageStart {k : ℕ} (i : Fin k) : ℝ := (i.val:ℝ)/k

def stageEnd {k : ℕ} (i : Fin k) : ℝ := (i.val+1:ℝ)/k

private theorem stageStart_le_end {k : ℕ} (i : Fin k) :
    stageStart i ≤ stageEnd i := by
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

private theorem stageEnd_le_one {k : ℕ} (i : Fin k) :
    stageEnd i ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)

private theorem stageEnd_le_start {k : ℕ} {i j : Fin k} (h : i < j) :
    stageEnd i ≤ stageStart j :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) (Nat.cast_nonneg _)

/-- The cells crossing boundaries, including the early cutoff. -/
def boundaryStages (k : ℕ) : Finset (Fin k) := by
  classical
  exact (univ : Finset (Fin 16)).biUnion fun b => univ.filter fun i =>
    stageStart i < (b.val:ℝ)/16 ∧ (b.val:ℝ)/16 < stageEnd i

theorem boundaryStages_card (k : ℕ) : (boundaryStages k).card ≤ 16 := by
  classical
  unfold boundaryStages
  refine (card_biUnion_le).trans ?_
  have h (b : Fin 16) : (univ.filter (fun i : Fin k =>
      stageStart i < (b.val:ℝ)/16 ∧ (b.val:ℝ)/16 < stageEnd i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨_,hi₁,hi₂⟩ := mem_filter.mp hi
    obtain ⟨_,hj₁,hj₂⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((hi₂.trans_le (stageEnd_le_start h)).not_ge hj₁.le).elim
    · exact h
    · exact ((hj₂.trans_le (stageEnd_le_start h)).not_ge hi₁.le).elim
  exact (sum_le_sum fun b _ => h b).trans_eq (by simp)

private theorem stage_no_boundary {k : ℕ} {i : Fin k} (hi : i ∉ boundaryStages k) (b : Fin 16) :
    ¬(stageStart i < (b.val:ℝ)/16 ∧ (b.val:ℝ)/16 < stageEnd i) :=
  fun h => hi (mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

private theorem stage_bin_bounds {k : ℕ} {i : Fin k} {b : Fin 16}
    (hi : i ∉ boundaryStages k) (h : 0 < stageBinWeight b i) :
    (b.val:ℝ)/16 ≤ stageStart i ∧ stageEnd i ≤ (b.val+1:ℝ)/16 := by
  have h' : max ((b.val:ℝ)/16) (stageStart i) <
      min ((b.val+1:ℝ)/16) (stageEnd i) := by
    exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have h₁ := (le_max_left ..).trans_lt (h'.trans_le (min_le_right ..))
  have h₂ := (le_max_right ..).trans_lt (h'.trans_le (min_le_left ..))
  constructor
  · exact le_of_not_gt (fun h => stage_no_boundary hi b ⟨h,h₁⟩)
  · by_cases hb : b.val+1 < 16
    · let b' : Fin 16 := ⟨b.val+1,hb⟩
      have hEq : (b'.val:ℝ)/16 = (b.val+1:ℝ)/16 := by dsimp [b']; push_cast; rfl
      exact le_of_not_gt (fun ht => stage_no_boundary hi b' (by rw [hEq]; exact ⟨h₂,ht⟩))
    · have he : (b.val+1:ℝ)/16 = 1 := by
        have : b.val+1 = 16 := by have := b.isLt; omega
        norm_cast
        norm_num [this]
      rw [he]
      exact stageEnd_le_one i

theorem stage_early_iff {k : ℕ} (i : Fin k) :
    Schedule.early i ↔ stageEnd i ≤ window := by
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  unfold Schedule.early stageEnd window
  rw [div_le_iff₀ hk]
  constructor <;> intro h
  · have hh : (16:ℝ)*(i.val+1) ≤ 5*k := by exact_mod_cast h
    linarith only [hh]
  · exact_mod_cast (show (16:ℝ)*(i.val+1) ≤ 5*k by linarith only [h])

private theorem stage_premium_base {k : ℕ} (i : Fin k) :
    0 ≤ Real.exp (-stageStart i)-Real.exp (-stageEnd i) ∧
      Real.exp (-stageStart i)-Real.exp (-stageEnd i) ≤ Real.exp (-stageStart i)/(k:ℝ) := by
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (stageStart_le_end i)))
  · have hEnd : stageEnd i = stageStart i+1/(k:ℝ) := add_div ..
    have h := Real.add_one_le_exp (-(1/(k:ℝ)))
    have h' := mul_le_mul_of_nonneg_left (show 1-Real.exp (-(1/(k:ℝ))) ≤ 1/(k:ℝ) by linarith only [h])
      (Real.exp_pos (-stageStart i)).le
    rw [hEnd,neg_add,Real.exp_add]
    simpa only [div_eq_mul_inv,one_mul,mul_sub,mul_one] using h'

/-- The schedule's date weight dominates the exact cell integral except
when that cell contains a boundary. -/
theorem weightedCell_le_slot {k : ℕ} (i : Fin k) (hi : i ∉ boundaryStages k) :
    weightedCell k i.val ≤
      fourPremiumFactor (decide (Schedule.early i))*Real.exp (-stageStart i)/(k:ℝ) := by
  have h := stage_premium_base i
  change weightedPrefix (stageEnd i)-weightedPrefix (stageStart i) ≤ _
  unfold weightedPrefix fourPremiumFactor
  by_cases hE : Schedule.early i
  · have hw := (stage_early_iff i).mp hE
    rw [min_eq_left hw,min_eq_left ((stageStart_le_end i).trans hw),if_pos (decide_eq_true hE)]
    have h₀ := mul_le_mul_of_nonneg_left h.2 (zero_le_one.trans earlyPremiumFactor_ge_one)
    rw [← mul_div_assoc] at h₀
    linarith only [h₀,show earlyPremiumFactor*(Real.exp (-stageStart i)-Real.exp (-stageEnd i)) =
      1-Real.exp (-stageEnd i)+(earlyPremiumFactor-1)*(1-Real.exp (-stageEnd i))-
      (1-Real.exp (-stageStart i)+(earlyPremiumFactor-1)*(1-Real.exp (-stageStart i))) by ring]
  · have hw : window < stageEnd i := lt_of_not_ge (fun hw => hE ((stage_early_iff i).mpr hw))
    have hw' : window ≤ stageStart i := by
      exact le_of_not_gt (fun ht => stage_no_boundary hi (5:Fin 16) (by norm_num [window] at ht hw ⊢; exact ⟨ht,hw⟩))
    rw [min_eq_right hw.le,min_eq_right hw',if_neg (by simpa only [decide_eq_true_eq] using hE),one_mul]
    linarith only [h.2]

/-- A uniform bound also applies on cells that cross a boundary. -/
theorem weightedCell_uniform {k : ℕ} (i : Fin k) :
    weightedCell k i.val ≤ earlyPremiumFactor/(k:ℝ) := by
  change weightedPrefix (stageEnd i)-weightedPrefix (stageStart i) ≤ _
  have h := stage_premium_base i
  have hU : Real.exp (-stageStart i) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by unfold stageStart; positivity))
  have h' : Real.exp (-stageStart i)-Real.exp (-stageEnd i) ≤ 1/(k:ℝ) :=
    h.2.trans (div_le_div_of_nonneg_right hU (Nat.cast_nonneg _))
  unfold weightedPrefix
  have hc : earlyPremiumFactor-1 ≥ 0 := sub_nonneg.mpr earlyPremiumFactor_ge_one
  have hc' : Real.exp (-(min (stageStart i) window))-Real.exp (-(min (stageEnd i) window)) ≤ 1/(k:ℝ) := by
    rcases le_total (stageEnd i) window with hT | hT
    · rw [min_eq_left hT,min_eq_left ((stageStart_le_end i).trans hT)]
      exact h'
    · rw [min_eq_right hT]
      rcases le_total (stageStart i) window with hs | hs
      · rw [min_eq_left hs]
        have he := Real.exp_le_exp.mpr (neg_le_neg hT)
        linarith only [he,h']
      · rw [min_eq_right hs,sub_self]
        positivity
  have hh := mul_le_mul_of_nonneg_left hc' hc
  linarith only [h',hh,show earlyPremiumFactor/(k:ℝ) = 1/k+(earlyPremiumFactor-1)*(1/k) by ring]

/-- The bin test needed for the third-rival estimate applies to the left
endpoint of every cell with positive weight away from a bin boundary. -/
theorem stage_good_bin {k : ℕ} {i : Fin k} {b : Fin 16}
    (hi : i ∉ boundaryStages k) (h : 0 < stageBinWeight b i) :
    let early : Bool := decide (Schedule.early i)
    let s := stageStart i
    (if early then s ≤ window else window ≤ s) ∧
      (b.val < 5 ↔ early = true) ∧ (b.val:ℝ)/16 ≤ s ∧ s ≤ (b.val+1:ℝ)/16 := by
  dsimp only
  obtain ⟨hl,hr⟩ := stage_bin_bounds hi h
  have hb₁ : b.val < 5 → stageEnd i ≤ window := by
    intro h
    have he : (b.val+1:ℝ) ≤ 5 := by exact_mod_cast (show b.val+1 ≤ 5 by omega)
    exact hr.trans (by norm_num [window]; linarith only [he])
  have hb₂ : ¬ b.val < 5 → window ≤ stageStart i := by
    intro h
    have he : (5:ℝ) ≤ b.val := by exact_mod_cast (not_lt.mp h)
    exact (by norm_num [window]; linarith only [he] : window ≤ (b.val:ℝ)/16).trans hl
  have hEquiv : b.val < 5 ↔ Schedule.early i := by
    refine ⟨fun h => (stage_early_iff i).mpr (hb₁ h),?_⟩
    intro h
    by_contra h'
    have hlt : stageStart i < stageEnd i :=
      div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt))
    exact (hlt.trans_le ((stage_early_iff i).mp h)).not_ge (hb₂ h')
  refine ⟨?_,by simpa only [decide_eq_true_eq] using hEquiv,hl,(stageStart_le_end i).trans hr⟩
  by_cases he : Schedule.early i
  · rw [if_pos (decide_eq_true he)]
    exact (stageStart_le_end i).trans ((stage_early_iff i).mp he)
  · rw [if_neg (by simpa only [decide_eq_true_eq] using he)]
    exact hb₂ (fun hb => he (hEquiv.mp hb))

end
end SubadditiveProphet.Refined
