import SubadditiveProphet.Construction.InventoryProjection
import Mathlib.Algebra.BigOperators.Expect

namespace SubadditiveProphet.Refined
open Finset Projection
open scoped BigOperators
noncomputable section

/-- A uniform word has independent restrictions to disjoint column sets. -/
theorem expect_mul_of_disjoint_columns {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β]
    [DecidableEq ι] {J K : Finset ι} (hJK : Disjoint J K) (f g : (ι → β) → ℚ)
    (hf : proj J f = f) (hg : proj K g = g) :
    (𝔼 x, f x*g x) = (𝔼 x, f x)*(𝔼 x, g x) := by
  change pairing f g = _
  have h₁ : pairing f g = pairing f (proj J g) := by
    simpa only [hf] using self_adjoint J f g
  have h₂ : proj J g = proj ∅ g := by
    conv_lhs => rw [← hg]
    rw [proj_comp, disjoint_iff_inter_eq_empty.mp hJK]
  rw [h₁,h₂]
  have hEmpty (x y : ι → β) : splice ∅ x y = y := by ext i; simp [splice]
  simp only [pairing,proj,hEmpty,expect_mul]

theorem fresh_average_variance {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    (f : ι → Ω → ℚ) (m : ℚ) (hm : 0 ≤ m ∧ m ≤ 1)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    (hAverage : ∀ i, (𝔼 x, f i x) = m)
    (hInd : ∀ i j, i ≠ j → (𝔼 x, f i x*f j x) = m*m) :
    (𝔼 x, ((𝔼 i, f i x)-m)^2) ≤ 1/(Fintype.card ι:ℚ) := by
  classical
  let N : ℚ := Fintype.card ι
  let g (i : ι) (x : Ω) := f i x-m
  have hN : 0 < N := by dsimp [N]; positivity
  have hCov (i j : ι) (hne : i ≠ j) : (𝔼 x, g i x*g j x) = 0 := by
    simp only [g, sub_mul, mul_sub, expect_sub_distrib, ← mul_expect,
      Fintype.expect_const, hAverage, hInd i j hne]
    simp only [← expect_mul,hAverage,sub_self]
  have hDiag (i : ι) : (𝔼 x, g i x*g i x) ≤ 1 := by
    rw [← (Fintype.expect_const (ι := Ω) (1:ℚ))]
    apply expect_le_expect
    intro x _
    have hLo : -1 ≤ g i x := by dsimp [g]; linarith only [(hf i x).1,hm.2]
    have hHi : g i x ≤ 1 := by dsimp [g]; linarith only [(hf i x).2,hm.1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hHi) (show 0 ≤ 1+g i x by linarith only [hLo])]
  have hEq (x : Ω) : (𝔼 i, f i x)-m = (∑ i, g i x)/N := by
    rw [← Fintype.expect_const (ι := ι) m,← expect_sub_distrib,Fintype.expect_eq_sum_div_card]
  simp_rw [hEq,div_pow]
  rw [show (𝔼 x, (∑ i, g i x)^2/N^2) = (𝔼 x, (∑ i, g i x)^2)/N^2 by
    simp only [div_eq_mul_inv,expect_mul]]
  apply (div_le_iff₀ (sq_pos_of_pos hN)).2
  rw [show 1/N*N^2 = N by field_simp]
  simp only [pow_two,sum_mul,mul_sum,expect_sum_comm]
  have hSum (i : ι) : ∑ j : ι, (𝔼 x, g i x * g j x) = 𝔼 x, g i x*g i x :=
    sum_eq_single_of_mem i (mem_univ _) (fun j _ h => hCov i j h.symm)
  rw [show N = ∑ _ : ι, (1:ℚ) by simp [N]]
  exact sum_le_sum (fun i _ => by
    simpa only [mul_comm] using (hSum i).trans_le (hDiag i))

/-- An arbitrary set has small overlap with at least one member of a
large pairwise independent family with the same marginal mass. -/
theorem exists_fresh_small_overlap {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Nonempty ι]
    (f : ι → Ω → ℚ) (g : Ω → ℚ) (m e : ℚ)
    (hm : 0 ≤ m ∧ m ≤ 1) (he : 0 ≤ e) (hN : 1/(Fintype.card ι:ℚ) ≤ e^2)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hAverage : ∀ i, (𝔼 x, f i x) = m)
    (hInd : ∀ i j, i ≠ j → (𝔼 x, f i x*f j x) = m*m) :
    ∃ i, (𝔼 x, f i x*g x) ≤ m*(𝔼 x, g x)+e := by
  classical
  let avg (x : Ω) := 𝔼 i, f i x
  have hVar := (fresh_average_variance f m hm hf hAverage hInd).trans hN
  have hVar₀ : 0 ≤ (𝔼 x, (avg x-m)^2) := expect_nonneg (fun x _ => sq_nonneg _)
  have hg2 : (𝔼 x, (g x)^2) ≤ 1 := by
    rw [← Fintype.expect_const (ι := Ω) (1:ℚ)]
    exact expect_le_expect (fun x _ => pow_le_one₀ (hg x).1 (hg x).2)
  have h := expect_mul_sq_le_sq_mul_sq (univ : Finset Ω) (fun x => avg x-m) g
  have hh := mul_le_mul hVar hg2 (expect_nonneg (fun x _ => sq_nonneg _)) (sq_nonneg e)
  rw [mul_one] at hh
  have hCS : |𝔼 x, (avg x-m)*g x| ≤ e :=
    abs_le_of_sq_le_sq (h.trans hh) he
  have hBound : (𝔼 i, 𝔼 x, f i x*g x) ≤ m*(𝔼 x, g x)+e := by
    rw [expect_comm]
    simp only [← expect_mul]
    have heq : (𝔼 x, (avg x-m)*g x) = (𝔼 x, avg x*g x)-m*(𝔼 x, g x) := by
      simp only [sub_mul,expect_sub_distrib,mul_expect]
    rw [heq] at hCS
    linarith only [(abs_le.mp hCS).2]
  by_contra! hAll
  let i : ι := Classical.choice inferInstance
  have hlt := expect_lt_expect (s := (univ : Finset ι)) (fun j _ => (hAll j).le)
    ⟨i,mem_univ _,hAll i⟩
  rw [Fintype.expect_const] at hlt
  exact (not_lt_of_ge hBound) hlt

end
end SubadditiveProphet.Refined
