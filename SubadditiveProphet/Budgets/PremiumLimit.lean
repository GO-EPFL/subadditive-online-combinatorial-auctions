import SubadditiveProphet.Construction.SurvivalLimit

namespace SubadditiveProphet.Budgets
open Filter Topology

/-- The stagewise two-rival premium converges uniformly in both the stage and
the number of equal-column dates shared by the rivals. -/
theorem uniform_premium_factor :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (i : Fin k) (o : ℕ), o ≤ k →
        r^3*(Schedule.u i:ℝ)*(1-Real.exp ((o:ℝ)/k-1)) - e k ≤
          (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*(1-(Schedule.w k:ℝ)^(k-o)) := by
  obtain ⟨e,he,hq⟩ := Schedule.uniform_survival_limit 1
  let e' (k : ℕ) : ℝ := max 0 (e k) + |(Schedule.r k:ℝ)^3-r^3|
  refine ⟨e', ?_, fun _ => add_nonneg (le_max_left ..) (abs_nonneg _), ?_⟩
  · have hAbs := ((Schedule.tendsto_r.pow 3).sub_const (r^3)).abs
    have hz : |(r^3:ℝ)-r^3|=0 := abs_eq_zero.mpr (sub_self _)
    rw [hz] at hAbs
    have hE : Tendsto (fun k => max 0 (e k)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0:ℝ))).max he
    simpa only [e',add_zero] using hE.add hAbs
  · filter_upwards [eventually_ge_atTop 2,hq] with k hk h i o ho
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k≠0 by omega)
    let u := (Schedule.u i:ℝ)
    let w := (Schedule.w k:ℝ)
    let r' := (Schedule.r k:ℝ)
    let v := 1-w^(k-o)
    let v' := 1-Real.exp ((o:ℝ)/k-1)
    have hu : 0 ≤ u ∧ u ≤ 1 := ⟨Rat.cast_nonneg.mpr (pow_nonneg (Schedule.w_pos hk).le _),
      by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (Schedule.u_le_one hk i)⟩
    have hw : 0 < w ∧ w ≤ 1 := ⟨Rat.cast_pos.mpr (Schedule.w_pos hk),
      by simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr (Schedule.w_lt_one (show 0<k by omega)).le⟩
    have hv : 0 ≤ v ∧ v ≤ 1 := ⟨sub_nonneg.mpr (pow_le_one₀ hw.1.le hw.2),
      sub_le_self _ (pow_nonneg hw.1.le _)⟩
    have hr : 0 ≤ r ∧ r ≤ 1 := ⟨(Real.exp_pos _).le, by linarith [r_coarse.2]⟩
    have hP : v'-v ≤ max 0 (e k) := by
      have hh := (abs_le.mp (h (k-o) (by omega))).2
      rw [Nat.cast_sub ho, show -((k:ℝ)-(o:ℝ))/k = (o:ℝ)/k-1 by field_simp; ring] at hh
      unfold v v' w
      linarith only [hh,le_max_right 0 (e k)]
    have hprod : (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*w = r'^3*u := by
      have hh := congrArg (fun x : ℚ => (x:ℝ)) (Schedule.lam_mul_u_mul_w i)
      push_cast at hh
      dsimp [u,w,r']
      simp only [Schedule.a,Rat.cast_mul]
      linear_combination ((Schedule.r k:ℝ)^2)*(Schedule.u i:ℝ)*hh
    have hp : r'^3*u ≤ (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2 := by
      rw [← hprod]
      have hh : 0 ≤ (Schedule.lam i:ℝ) := by exact_mod_cast (Schedule.lam_mem i).1
      exact mul_le_of_le_one_right (mul_nonneg hh (sq_nonneg _)) hw.2
    have h1 : r^3*u*(v'-v) ≤ max 0 (e k) :=
      (mul_le_mul_of_nonneg_left hP (mul_nonneg (pow_nonneg hr.1 3) hu.1)).trans
        (mul_le_of_le_one_left (le_max_left ..)
          ((mul_le_of_le_one_right (pow_nonneg hr.1 3) hu.2).trans (pow_le_one₀ hr.1 hr.2)))
    have h2 : (r^3-r'^3)*(u*v) ≤ |r'^3-r^3| := by
      have h := le_abs_self (r^3-r'^3)
      rw [abs_sub_comm] at h
      exact (mul_le_mul_of_nonneg_right h (mul_nonneg hu.1 hv.1)).trans
        (mul_le_of_le_one_right (abs_nonneg _)
          ((mul_le_of_le_one_right hu.1 hv.2).trans hu.2))
    have hh := mul_le_mul_of_nonneg_right hp hv.1
    change r^3*u*v'-e' k ≤ (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2*v
    dsimp only [e']
    nlinarith only [h1,h2,hh]

end SubadditiveProphet.Budgets
