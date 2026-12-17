import SubadditiveProphet.Refined.TwoFiniteCover
import SubadditiveProphet.Construction.OverlapEvents

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset Filter Topology CommonPartition
open Construction (overlapTestCount exponentialJointHit exponentialMiss overlapFrequency inventoryMass allHitGoods)

variable {k q : ℕ}

noncomputable section

theorem twoTestCount_eq (W : Fin 2 → Construction.Path k q) :
    overlapTestCount (univ : Finset (Fin 2)) W + (synchronousDates W).card = 2*k := by
  classical
  have hdate (i : Fin k) : ((univ : Finset (Fin 2)).image (fun j => W j i)).card +
      (if W 0 i = W 1 i then 1 else 0) = 2 := by
    rw [Finset.univ_fin2,image_insert,image_singleton]
    by_cases h : W 0 i = W 1 i <;> simp [h]
  have h := sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun i _ => hdate i)
  rw [sum_add_distrib, ← sum_filter, sum_const] at h
  simpa [overlapTestCount,synchronousDates,nsmul_eq_mul,mul_comm] using h

def overlapFraction (W : Fin 2 → Construction.Path k q) : ℝ :=
  ((synchronousDates W).card:ℝ)/k

private theorem exponential_singleMiss (hk : 0 < k) (W : Fin 2 → Construction.Path k q) (j : Fin 2) :
    exponentialMiss {j} W = r := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [exponentialMiss, overlapFrequency, overlapTestCount,hn]

private theorem exponential_pairMiss (hk : 0 < k) (W : Fin 2 → Construction.Path k q) :
    exponentialMiss univ W = r^2 * Real.exp (overlapFraction W) := by
  have he : (overlapTestCount (univ : Finset (Fin 2)) W:ℝ) + ((synchronousDates W).card:ℝ) = 2*(k:ℝ) := by
    exact_mod_cast twoTestCount_eq W
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold exponentialMiss overlapFrequency r overlapFraction
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat]
  congr 2
  field_simp
  nlinarith only [he]

theorem exponential_jointHit_two (hk : 0 < k) (W : Fin 2 → Construction.Path k q) :
    exponentialJointHit (univ : Finset (Fin 2)) W =
      c^2+r^2*(Real.exp (overlapFraction W)-1) := by
  have hP : (univ : Finset (Fin 2)).powerset = {∅,{0},{1},univ} := by decide
  have hp0 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)),{1},univ} : Finset (Finset (Fin 2))) := by decide
  have hp1 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)),univ} : Finset (Finset (Fin 2))) := by decide
  have hp2 : ({1} : Finset (Fin 2)) ∉ ({(univ : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by decide
  have he : exponentialMiss ∅ W = 1 := by simp [exponentialMiss,overlapFrequency,overlapTestCount]
  unfold exponentialJointHit
  rw [hP,sum_insert hp0,sum_insert hp1,sum_insert hp2,sum_singleton,he,
    exponential_singleMiss hk,exponential_singleMiss hk,exponential_pairMiss hk]
  simp [c]
  ring

theorem uniform_two_jointHit :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
        c^2+r^2*(Real.exp (overlapFraction (twoPaths R))-1)-e k ≤
          (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) := by
  obtain ⟨e,he,hAll⟩ := Construction.uniform_jointHit_and_near_limit (ι := Fin 2) 2
  refine ⟨e,he,?_⟩
  filter_upwards [hAll,eventually_ge_atTop 1] with k h hk q R
  let W := twoPaths R
  have hn : (univ : Finset (Fin 2)).Nonempty := ⟨0,mem_univ _⟩
  have h2 : (univ : Finset (Fin 2)).card ≤ 2 := by simp
  have hB := (abs_le.mp (h q univ W hn h2).1).1
  rw [exponential_jointHit_two hk W] at hB
  have hW : Construction.jointHitGoods univ W =
      allHitGoods univ (fun j => (R j).val) := Construction.jointHitGoods_eq_allHitGoods _ _
  rw [hW] at hB
  change c^2+r^2*(Real.exp (overlapFraction W)-1)-e k ≤ _
  linarith only [hB]

private theorem survival_pow_sub_le (hk : 1 < k) (n d : ℕ) :
    |(SubadditiveProphet.Schedule.w k:ℝ)^(n-d) - (SubadditiveProphet.Schedule.w k:ℝ)^n| ≤
      (d:ℝ)/k := by
  let v : ℝ := SubadditiveProphet.Schedule.w k
  have hv : (0:ℝ) ≤ v := by dsimp [v]; exact_mod_cast (SubadditiveProphet.Schedule.w_pos hk).le
  have hv' : v ≤ 1 := by dsimp [v]; exact_mod_cast (SubadditiveProphet.Schedule.w_lt_one (by omega : 0 < k)).le
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hvEq : 1-v = 1/(k:ℝ) := by simp [v,SubadditiveProphet.Schedule.w]
  have hStep : ∀ t : ℕ, 1-v^t ≤ (t:ℝ)/k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,Nat.cast_succ,add_div]
      have hb := mul_le_of_le_one_left (sub_nonneg.mpr hv') (pow_le_one₀ hv hv' (n := t))
      rw [hvEq] at hb
      rw [show 1-v^t*v = (1-v^t)+v^t*(1-v) by ring,hvEq]
      exact add_le_add ih hb
  have hpow := pow_le_pow_of_le_one hv hv' (Nat.sub_le n d)
  change |v^(n-d)-v^n| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hpow)]
  have hn : n-d+min n d = n := by omega
  have he : v^(n-d)-v^n = v^(n-d)*(1-v^(min n d)) := by
    calc
      _ = v^(n-d)-v^(n-d+min n d) := by rw [hn]
      _ = _ := by rw [pow_add]; ring
  rw [he]
  have hh := mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hv hv' (n := min n d)))
    (pow_le_one₀ hv hv' (n := n-d))
  exact (hh.trans (hStep _)).trans (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right n d) hk₀.le)

theorem uniform_return_survival :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (W : Fin 2 → Construction.Path k q) (d : ℕ), d ≤ 2 →
        |(SubadditiveProphet.Schedule.w k : ℝ)^(overlapTestCount (univ : Finset (Fin 2)) W-d) -
          r^2*Real.exp (overlapFraction W)| ≤ e k := by
  obtain ⟨a,ha,hApprox⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 2
  let e (k : ℕ) := a k+2/(k:ℝ)
  refine ⟨e, ?_, ?_⟩
  · unfold e
    simpa [div_eq_mul_inv] using
      ha.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2:ℝ))
  · filter_upwards [hApprox,eventually_ge_atTop 2] with k h hk q W d hd
    let N := overlapTestCount (univ : Finset (Fin 2)) W
    have hN : N ≤ 2*k := by
      simpa [N,Nat.mul_comm] using Construction.overlapTestCount_le (univ : Finset (Fin 2)) W
    have hRewrite : Real.exp (-(N:ℝ)/k) = r^2*Real.exp (overlapFraction W) := by
      have ht : (N:ℝ)+((synchronousDates W).card:ℝ) = 2*(k:ℝ) := by
        exact_mod_cast twoTestCount_eq W
      have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      rw [r, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold overlapFraction
      field_simp
      push_cast
      nlinarith only [ht]
    calc
      _ ≤ |(SubadditiveProphet.Schedule.w k:ℝ)^(N-d)-(SubadditiveProphet.Schedule.w k:ℝ)^N| +
          |(SubadditiveProphet.Schedule.w k:ℝ)^N-Real.exp (-(N:ℝ)/k)| := by
        rw [← hRewrite]
        exact abs_sub_le _ _ _
      _ ≤ (d:ℝ)/k+a k := add_le_add (survival_pow_sub_le (by omega) _ _) (h N hN)
      _ ≤ e k := by
        have h' := div_le_div_of_nonneg_right (by exact_mod_cast hd : (d:ℝ) ≤ 2) (Nat.cast_nonneg k)
        simpa [e,add_comm] using add_le_add_left h' (a k)

end

end SubadditiveProphet.Refined.TwoBaseline
