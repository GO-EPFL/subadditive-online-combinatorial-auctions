import SubadditiveProphet.Refined.FourThirdMass
import SubadditiveProphet.Refined.Market
import SubadditiveProphet.Construction.PrefixRebate

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology
open Construction (sliceMass pairCoincidenceCount tripleCoincidenceCount RealizesInventoryPiece)
open scoped BigOperators

noncomputable section

variable {k q : ℕ}

/-- The triple piece extends the pair by exactly the tests counted in the
third-rival increment. -/
theorem triple_mass_eq_pair_add_increment (own r₁ r₂ r₃ : Construction.Path k q) (i : Fin k)
    {B₂ B₃ : Finset (Good k q)}
    (h₂ : ∀ x, x ∈ B₂ ↔ x (own i) = i ∧ Construction.predecessors own i x ∧
      (RivalPiece.two r₁ r₂).accepts i x)
    (h₃ : ∀ x, x ∈ B₃ ↔ x (own i) = i ∧ Construction.predecessors own i x ∧
      (RivalPiece.three r₁ r₂ r₃).accepts i x) :
    sliceMass i (own i) B₃ = sliceMass i (own i) B₂ +
      sliceMass i (own i) (thirdRivalIncrement own r₁ r₂ r₃ i) := by
  classical
  have hsub : B₂ ⊆ B₃ := by
    intro x hx
    specialize h₂ x
    specialize h₃ x
    simp [RivalPiece.accepts] at h₂ h₃
    tauto
  have hdiff : B₃ \ B₂ = thirdRivalIncrement own r₁ r₂ r₃ i := by
    ext x
    simp only [Finset.mem_sdiff,h₂,h₃,RivalPiece.accepts,mem_thirdRivalIncrement]
    tauto
  have hc := card_sdiff_add_card_eq_card hsub
  rw [hdiff] at hc
  unfold sliceMass
  rw [← add_div,← Nat.cast_add,add_comm B₂.card,hc]

/-- Uniform lower bound on the mass that the pair contributes. The earlier
unanimous dates may be replaced by any common subset. -/
theorem uniform_fourPair_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : SalesRecord k q) (r₁ r₂ : Construction.Path k q) (i : Fin k)
        (B : Finset (Good k q)) (d : ℕ),
        r₁ i ≠ R.witness i → r₂ i ≠ R.witness i →
        RealizesInventoryPiece R i (.two r₁ r₂) B →
        d ≤ tripleCoincidenceCount R.witness r₁ r₂ (Iio i) →
        r*Real.exp (-(i.val:ℝ)/k)*(2-r*Real.exp ((pairCoincidenceCount r₁ r₂ univ:ℝ)/k) +
            (13/20)*((d:ℝ)/k))-e k ≤ (sliceMass i (R.witness i) B:ℝ) := by
  obtain ⟨s,hs,hS⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 2
  have hs' : Tendsto (fun k : ℕ => 36/(k:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 36
  refine ⟨fun k => 3*|s k|+36/(k:ℝ),by simpa using (hs.abs.const_mul 3).add hs',?_⟩
  filter_upwards [hS,eventually_ge_atTop 2] with k hS hk q R r₁ r₂ i B d h₁ h₂ hB hd
  let c := tripleCoincidenceCount R.witness r₁ r₂ (Iio i)
  let σ := pairCoincidenceCount r₁ r₂ univ
  let n := k+i.val-c
  let δ := k-σ
  let W : ℝ := SubadditiveProphet.Schedule.w k
  have hc : c ≤ i.val := (card_filter_le ..).trans_eq (by simp)
  have hσ : σ ≤ k := (card_filter_le ..).trans_eq (by simp)
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnR : (n:ℝ) = k+i.val-c := by
    dsimp [n]
    rw [Nat.cast_sub (by omega),Nat.cast_add]
  have hδR : (δ:ℝ) = k-σ := Nat.cast_sub hσ
  let X := Real.exp (-(n:ℝ)/k)
  let Y := Real.exp (-(δ:ℝ)/k)
  have hX : X ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hkR.le)
  have hY : Y ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hkR.le)
  have hY₀ : 0 ≤ Y := (Real.exp_pos _).le
  have hW : 0 ≤ W ∧ W ≤ 1 := by
    dsimp [W]
    exact ⟨by exact_mod_cast (SubadditiveProphet.Schedule.w_pos (show 1 < k by omega)).le,
      by exact_mod_cast (SubadditiveProphet.Schedule.w_lt_one (show 0 < k by omega)).le⟩
  have hX' : |W^n-X| ≤ |s k| :=
    (hS n (by dsimp [n]; have := i.isLt; omega)).trans (le_abs_self _)
  have hY' : |W^δ-Y| ≤ |s k| :=
    (hS δ (by dsimp [δ]; omega)).trans (le_abs_self _)
  have hp : X*(2-Y) - W^n*(2-W^δ) ≤ 3*|s k| := by
    have hA : (X-W^n)*(2-Y) ≤ 2*|s k| := by
      have h := ((abs_le.mp hX').1)
      calc
        _ ≤ |s k| *(2-Y) := mul_le_mul_of_nonneg_right (by linarith only [h]) (by linarith only [hY])
        _ ≤ |s k| *2 := mul_le_mul_of_nonneg_left (by linarith only [hY₀]) (abs_nonneg _)
        _ = _ := by ring
    have hB : W^n*(W^δ-Y) ≤ |s k| := by
      calc
        _ ≤ W^n*|s k| := mul_le_mul_of_nonneg_left (abs_le.mp hY').2 (pow_nonneg hW.1 _)
        _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hW.1 hW.2)
    linarith only [hA,hB,show X*(2-Y)-W^n*(2-W^δ) = (X-W^n)*(2-Y)+W^n*(W^δ-Y) by ring]
  have hXe : X = r*Real.exp (-(i.val:ℝ)/k)*Real.exp ((c:ℝ)/k) := by
    unfold X r
    rw [hnR,← Real.exp_add,← Real.exp_add]
    congr 1
    field_simp
    ring
  have hYe : Y = r*Real.exp ((σ:ℝ)/k) := by
    unfold Y r
    rw [hδR,← Real.exp_add]
    congr 1
    field_simp
    ring
  have hdc : (d:ℝ)/k ≤ (c:ℝ)/k :=
    div_le_div_of_nonneg_right (by exact_mod_cast hd) hkR.le
  have hd0 : 0 ≤ (d:ℝ)/k := by positivity
  have hE : 1+(d:ℝ)/k ≤ Real.exp ((c:ℝ)/k) :=
    (add_le_add_right hdc 1).trans (by simpa only [add_comm] using Real.add_one_le_exp ((c:ℝ)/k))
  have hL : 2-Y+(13/20)*((d:ℝ)/k) ≤ Real.exp ((c:ℝ)/k)*(2-Y) := by
    have h := mul_le_mul_of_nonneg_right hE (show 0 ≤ 2-Y by linarith only [hY])
    have h' := mul_nonneg hd0 (show 0 ≤ 1-Y by linarith only [hY])
    nlinarith only [h,h',hd0]
  have hf := mul_le_mul_of_nonneg_left hL
    (mul_nonneg (Real.exp_pos (-1)).le (Real.exp_pos (-(i.val:ℝ)/k)).le)
  change r*Real.exp (-(i.val:ℝ)/k)*(2-Y+(13/20)*((d:ℝ)/k)) ≤
    r*Real.exp (-(i.val:ℝ)/k)*(Real.exp ((c:ℝ)/k)*(2-Y)) at hf
  rw [← mul_assoc,← hXe] at hf
  conv at hf => lhs; rw [hYe]
  have hmass := (Rat.cast_le (K := ℝ)).mpr (Construction.twoRival_mass_lower_from_priorTriple
    (show 1 < k by omega) R r₁ r₂ i h₁ h₂ B hB)
  push_cast at hmass
  change W^n*(2-W^δ)-36/(k:ℝ) ≤ (sliceMass i (R.witness i) B:ℝ) at hmass
  linarith only [hp,hf,hmass]

end
end SubadditiveProphet.Refined
