import SubadditiveProphet.Refined.ThreeDateSelector
import SubadditiveProphet.Refined.Market
import Mathlib.Data.Fin.Tuple.Basic

namespace SubadditiveProphet.Refined.ThreeDateCertificate
open Finset
open scoped BigOperators

abbrev GridDate (k : ℕ) := Fin bins × Fin (k/bins)

private def blockStart (k i : ℕ) : ℕ := (i*k)/bins

private theorem blockStart_mono (k : ℕ) : Monotone (blockStart k) :=
  fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right k h)

private theorem blockStart_next (k i : ℕ) :
    blockStart k i + k/bins ≤ blockStart k (i+1) := by
  unfold blockStart
  rw [Nat.add_mul,one_mul]
  exact Nat.div_add_div_le_add_div

private theorem blockDate_lt_next {k : ℕ} (a : GridDate k) :
    blockStart k a.1 + a.2.val < blockStart k (a.1+1) :=
  (Nat.add_lt_add_left a.2.isLt _).trans_le (blockStart_next k a.1)

private theorem blockStart_end (k : ℕ) : blockStart k bins = k := by
  have hb : 0 < bins := by decide
  unfold blockStart
  rw [Nat.mul_comm, Nat.mul_div_cancel _ hb]

/-- Each complete equal-width group uses dates inside its corresponding bin.
The omitted dates contribute at most one stage per bin. -/
def decodeDate {k : ℕ} (a : GridDate k) : Fin k :=
  ⟨blockStart k a.1 + a.2.val, (blockDate_lt_next a).trans_le
    ((blockStart_mono k (Nat.succ_le_of_lt a.1.isLt)).trans_eq (blockStart_end k))⟩

theorem decodeDate_injective {k : ℕ} : Function.Injective (@decodeDate k) := by
  intro a b he
  have hv := congrArg Fin.val he
  change blockStart k a.1 + a.2.val = blockStart k b.1 + b.2.val at hv
  have h₁ : a.1.val = b.1.val := by
    rcases lt_trichotomy a.1.val b.1.val with hn | hn | hn
    · have h := (blockDate_lt_next a).trans_le (blockStart_mono k (Nat.succ_le_of_lt hn))
      omega
    · exact hn
    · have h := (blockDate_lt_next b).trans_le (blockStart_mono k (Nat.succ_le_of_lt hn))
      omega
  have h₂ : a.2.val = b.2.val := by
    rw [h₁] at hv
    omega
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

def dateEmbedding (k : ℕ) : GridDate k ↪ Fin k := ⟨decodeDate, decodeDate_injective⟩

theorem block_left {k : ℕ} (a : GridDate k) :
    a.1.val*k < bins*((decodeDate a).val+1) := by
  have hb : 0 < bins := by decide
  rw [Nat.mul_comm bins, ← Nat.div_lt_iff_lt_mul hb]
  change blockStart k a.1 < blockStart k a.1 + a.2.val + 1
  omega

theorem block_right {k : ℕ} (a : GridDate k) :
    bins*((decodeDate a).val+1) ≤ (a.1.val+1)*k := by
  have hb : 0 < bins := by decide
  rw [Nat.mul_comm bins, ← Nat.le_div_iff_mul_le hb]
  exact Nat.succ_le_of_lt (blockDate_lt_next a)

theorem early_iff {k : ℕ} (a : GridDate k) : Refined.Schedule.early (decodeDate a) ↔ a.1.val < 30 := by
  have hpos : 0 < k := Nat.zero_lt_of_lt (decodeDate a).isLt
  have hr := block_right a
  have hl := block_left a
  change 96*((decodeDate a).val+1) ≤ (a.1.val+1)*k at hr
  change a.1.val*k < 96*((decodeDate a).val+1) at hl
  unfold Refined.Schedule.early
  constructor
  · intro ha
    by_contra! h
    have hh : 30*k ≤ a.1.val*k := Nat.mul_le_mul_right k h
    omega
  · intro ha
    have hh : (a.1.val+1)*k ≤ 30*k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt ha)
    omega

theorem stage_breakpoint_lower {k : ℕ} (a : GridDate k) :
    (endpointBound a.1.val : ℝ) ≤
      (earlyFactor a.1.val : ℝ) * SubadditiveProphet.r * Real.exp (-(((decodeDate a).val+1 : ℕ):ℝ)/k) := by
  rw [neg_div]
  apply bin_lower a.1.isLt
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (decodeDate a).isLt
  apply (div_le_div_iff₀ hk (by norm_num : (0:ℝ) < 96)).2
  rw [mul_comm _ (96:ℝ)]
  exact_mod_cast (show 96*((decodeDate a).val+1) ≤ (a.1.val+1)*k from block_right a)

def gridWeight {k : ℕ} (a b c : GridDate k) : ℕ := binWeight a.1 b.1 c.1

theorem grid_section_sum (k : ℕ) (f : Fin bins → Fin bins → ℕ) :
    (∑ b : GridDate k, ∑ c : GridDate k, f b.1 c.1) =
      (k/bins)^2 * ∑ i : Fin bins, ∑ j : Fin bins, f i j := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,←mul_sum]
  ring

theorem grid_section_weight {k : ℕ} (a : GridDate k) :
    (∑ b : GridDate k, ∑ c : GridDate k, gridWeight a b c) =
      (k/bins)^2 * rowWeight[a.1.val]?.getD 0 := by
  have h := grid_section_sum k (binWeight a.1)
  rw [section_weight_exact] at h
  exact h

theorem grid_total_weight (k : ℕ) :
    (∑ a : GridDate k, ∑ b : GridDate k, ∑ c : GridDate k, gridWeight a b c) = (k/bins)^3 * totalWeight := by
  simp_rw [grid_section_weight]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←mul_sum]
  have h : (∑ i : Fin bins, rowWeight[i.val]?.getD 0) = totalWeight := by
    simpa only [section_weight_exact] using total_weight_exact
  rw [h]
  ring

theorem grid_section_area {k : ℕ} (a : GridDate k) :
    (∑ b : GridDate k, ∑ c : GridDate k, if selectedBin a.1 b.1 c.1 then 1 else 0) =
      (k/bins)^2 * rowCount[a.1.val]?.getD 0 := by
  have h := grid_section_sum k (fun b c => if selectedBin a.1 b c then 1 else 0)
  rw [section_area_exact] at h
  exact h

theorem grid_total_area (k : ℕ) :
    (∑ a : GridDate k, ∑ b : GridDate k, ∑ c : GridDate k,
      if selectedBin a.1 b.1 c.1 then 1 else 0) = (k/bins)^3 * totalCount := by
  simp_rw [grid_section_area]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,←mul_sum]
  have h : (∑ i : Fin bins, rowCount[i.val]?.getD 0) = totalCount := by
    simpa only [section_area_exact] using total_area_exact
  rw [h]
  ring

end SubadditiveProphet.Refined.ThreeDateCertificate
