import SubadditiveProphet.Construction.Limit

namespace SubadditiveProphet.Schedule
open Filter Topology

private theorem exp_diff_le {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
    Real.exp y-Real.exp x ≤ y-x := by
  have h := Real.add_one_le_exp (x-y)
  have h₁ : 0 ≤ 1-Real.exp (x-y) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hxy))
  calc
    _ = Real.exp y * (1-Real.exp (x-y)) := by rw [Real.exp_sub]; field_simp [(Real.exp_pos y).ne']
    _ ≤ 1-Real.exp (x-y) := mul_le_of_le_one_left h₁ (Real.exp_le_one_iff.mpr hy)
    _ ≤ _ := by linarith

private theorem abs_exp_sub_le {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x-Real.exp y| ≤ |x-y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [exp_diff_le h hy]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_diff_le h hx

/-- The Bernoulli survival factor on the finite grid converges uniformly to
the date exponential over any bounded number of records. -/
theorem uniform_survival_limit (B : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n ≤ B*k →
        |(w k : ℝ)^n - Real.exp (-(n:ℝ)/k)| ≤ e k := by
  have hr : 0 < SubadditiveProphet.r := Real.exp_pos _
  have hlog := (Real.continuousAt_log hr.ne').tendsto.comp tendsto_r
  have hconst : Real.log SubadditiveProphet.r = -1 := Real.log_exp _
  rw [hconst] at hlog
  let e (k : ℕ) : ℝ := (B:ℝ)*|Real.log (r k:ℝ)+1|
  refine ⟨e, ?_, ?_⟩
  · simpa [e,Function.comp_def] using (hlog.add_const (1:ℝ)).abs.const_mul (B:ℝ)
  · filter_upwards [eventually_ge_atTop 2] with k hk n hn
    have hw : (0:ℝ) < (w k:ℝ) := by exact_mod_cast w_pos hk
    have hw' : (w k:ℝ) ≤ 1 := by exact_mod_cast (w_lt_one (show 0<k by omega)).le
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
    have hspan : (n:ℝ)/k ≤ B := (div_le_iff₀ hk').mpr (by exact_mod_cast hn)
    have hlog' : Real.log (r k:ℝ) = (k:ℝ)*Real.log (w k:ℝ) := by
      rw [r,Rat.cast_pow,Real.log_pow]
    have he : (w k:ℝ)^n = Real.exp ((n:ℝ)*Real.log (w k:ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hw]
    rw [he]
    calc
      _ ≤ |(n:ℝ)*Real.log (w k:ℝ) - (-(n:ℝ)/k)| :=
        abs_exp_sub_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos hw.le hw'))
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hk'.le)
      _ = |((n:ℝ)/k)*(Real.log (r k:ℝ)+1)| := by
        congr 1
        rw [hlog']
        field_simp
        ring
      _ ≤ e k := by
        unfold e
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/k)]
        exact mul_le_mul_of_nonneg_right hspan (abs_nonneg _)

end SubadditiveProphet.Schedule
