import SubadditiveProphet.Construction.SliceSum
import SubadditiveProphet.Refined.Market

namespace SubadditiveProphet.Refined.Schedule
open Finset Filter Topology
open SubadditiveProphet.Schedule (w u lam w_pos w_lt_one lam_mul_u_mul_w tendsto_r)

def earlyCount (k : ℕ) : ℕ := 5*k/16
def earlyProduct (k : ℕ) : ℚ := (w k)^(earlyCount k)
def sliceLoss {k : ℕ} (i : Fin k) : ℚ := lam i * plateau i
def averageSliceLoss (k : ℕ) : ℚ := (∑ i : Fin k, sliceLoss i) / k

private theorem early_filter {k : ℕ} :
    (univ.filter fun i : Fin k => early i) = univ.map (Fin.castLEEmb (show earlyCount k ≤ k by
      unfold earlyCount; omega)) := by
  ext i
  simp only [mem_filter, mem_univ, true_and, Finset.mem_map, early]
  constructor
  · intro h
    exact ⟨⟨i.val, by unfold earlyCount; omega⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    change 16*(j.val+1) ≤ 5*k
    unfold earlyCount at hj
    omega

private theorem average_prefix_one (k n : ℕ) :
    (∑ j ∈ range n, (w k)^j) / (k : ℚ) = 1 - (w k)^n := by
  have h := geom_sum_mul_neg (w k) n
  rw [show 1 - w k = 1/(k:ℚ) by unfold w; ring] at h
  simpa [div_eq_mul_inv] using h

private theorem average_prefix_two (k n : ℕ) (hk : 1 < k) :
    (∑ j ∈ range n, ((w k)^j)^2) / (k : ℚ) = (1 - ((w k)^n)^2) / (1+w k) := by
  have h := geom_sum_mul_neg ((w k)^2) n
  have hw : 0 < 1 + w k := by linarith only [w_pos hk]
  apply (eq_div_iff hw.ne').mpr
  have equiv_pow (j : ℕ) : ((w k)^j)^2 = ((w k)^2)^j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [equiv_pow]
  rw [show 1 - (w k)^2 = (1/(k:ℚ))*(1+w k) by unfold w; ring] at h
  linear_combination h

private theorem average_early_one (k : ℕ) :
    (∑ i ∈ (univ.filter fun i : Fin k => early i), u i) / (k : ℚ) = 1 - earlyProduct k := by
  rw [early_filter, sum_map]
  simp only [earlyProduct,u, Fin.castLEEmb_apply, Fin.val_castLE, Fin.sum_univ_eq_sum_range]
  exact average_prefix_one k (earlyCount k)

private theorem average_early_two (k : ℕ) (hk : 1 < k) :
    (∑ i ∈ (univ.filter fun i : Fin k => early i), (u i)^2) / (k : ℚ) =
      (1 - (earlyProduct k)^2)/(1+w k) := by
  rw [early_filter, sum_map]
  simp only [earlyProduct,u, Fin.castLEEmb_apply, Fin.val_castLE]
  rw [Fin.sum_univ_eq_sum_range (f := fun j => ((w k)^j)^2)]
  exact average_prefix_two k (earlyCount k) hk

private theorem averageSliceLoss_eq (k : ℕ) (hk : 1 < k) :
    averageSliceLoss k = (SubadditiveProphet.Schedule.r k)^3 / w k *
      (3 * SubadditiveProphet.Schedule.c k -
       2 * SubadditiveProphet.Schedule.r k * ((1-(SubadditiveProphet.Schedule.r k)^2)/(1+w k)) +
       3 * ((21/16:ℚ)^2-1) * (1-earlyProduct k) -
       2 * SubadditiveProphet.Schedule.r k * ((21/16:ℚ)^3-1) * ((1-(earlyProduct k)^2)/(1+w k))) := by
  let r := SubadditiveProphet.Schedule.r k
  have hw := (w_pos hk).ne'
  have hterm (i : Fin k) : sliceLoss i = r^3 / w k *
      ((3*u i - 2*r*(u i)^2) + if early i then
        3*((21/16:ℚ)^2-1)*u i - 2*r*((21/16:ℚ)^3-1)*(u i)^2 else 0) := by
    have h := lam_mul_u_mul_w i
    change lam i * u i * w k = r at h
    have hmass : lam i * (r*u i)^2 = r^3/w k*u i := by
      field_simp [hw]
      linear_combination (r^2 * u i) * h
    let factor : ℚ := if early i then 21/16 else 1
    change lam i * ((r*u i*factor)^2*(3-2*(r*u i*factor))) = _
    rw [show lam i * ((r*u i*factor)^2*(3-2*(r*u i*factor))) =
      (lam i * (r*u i)^2)*(factor^2*(3-2*r*u i*factor)) by ring, hmass]
    by_cases he : early i <;> simp only [factor,he,if_true,if_false] <;> ring
  unfold averageSliceLoss
  simp only [hterm, ← mul_sum, sum_add_distrib, sum_sub_distrib]
  rw [← sum_filter, sum_sub_distrib]
  simp only [← mul_sum]
  have hpone := average_early_one k
  have hptwo := average_early_two k hk
  have hone := SubadditiveProphet.Schedule.average_u k
  have htwo := SubadditiveProphet.Schedule.average_u_sq k hk
  calc
    _ = r^3 / w k *
      (3*((∑ i : Fin k, u i)/(k:ℚ)) - 2*r*((∑ i : Fin k, (u i)^2)/(k:ℚ)) +
        3*((21/16:ℚ)^2-1)*((∑ i ∈ univ.filter (fun i : Fin k => early i), u i)/(k:ℚ)) -
        2*r*((21/16:ℚ)^3-1)*((∑ i ∈ univ.filter (fun i : Fin k => early i), (u i)^2)/(k:ℚ))) := by ring
    _ = _ := by rw [hpone,hptwo,hone,htwo]

theorem earlyCount_ratio :
    Tendsto (fun k : ℕ => ((earlyCount k : ℕ) : ℝ)/k) atTop (𝓝 window) := by
  have hlo : Tendsto (fun k : ℕ => window-1/(k:ℝ)) atTop (𝓝 window) := by
    simpa using (tendsto_const_nhds (x := window)).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h : (5:ℝ)*k < 16*((earlyCount k:ℝ)+1) := by
      exact_mod_cast (show 5*k < 16*(earlyCount k+1) by unfold earlyCount; omega)
    unfold window
    field_simp
    linarith only [h]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h : 16*(earlyCount k : ℝ) ≤ 5*(k:ℝ) := by
      exact_mod_cast (show 16*earlyCount k ≤ 5*k by unfold earlyCount; omega)
    unfold window
    field_simp
    linarith only [h]

theorem earlyProduct_tendsto :
    Tendsto (fun k => (earlyProduct k : ℝ)) atTop (𝓝 earlySurvival) := by
  have hr : r ≠ 0 := (Real.exp_pos _).ne'
  have h := tendsto_r.rpow earlyCount_ratio (Or.inl hr)
  have he : r ^ window = earlySurvival := by
    rw [r, ← Real.exp_mul]
    simp [earlySurvival]
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hw : 0 ≤ ((w k : ℚ) : ℝ) := by exact_mod_cast (w_pos (by omega : 1 < k)).le
  simp only [SubadditiveProphet.Schedule.r, earlyProduct, Rat.cast_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (k:ℝ)*((earlyCount k:ℝ)/k) = (earlyCount k:ℝ) by field_simp, Real.rpow_natCast]

theorem averageSliceLoss_tendsto :
    Tendsto (fun k => (averageSliceLoss k : ℝ)) atTop (𝓝 fullSliceLoss) := by
  have hw : Tendsto (fun k => (w k : ℝ)) atTop (𝓝 1) := by
    simpa [w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  let F (p : ℝ × ℝ × ℝ) : ℝ :=
    let a := p.1
    let e := p.2.1
    let w := p.2.2
    a^3/w * (3*(1-a) - 2*a*((1-a^2)/(1+w)) +
      3*((21/16:ℝ)^2-1)*(1-e) - 2*a*((21/16:ℝ)^3-1)*((1-e^2)/(1+w)))
  have hF : ContinuousAt F (r,earlySurvival,1) := by
    dsimp [F]
    fun_prop (disch := norm_num)
  have h := hF.tendsto.comp (tendsto_r.prodMk_nhds (earlyProduct_tendsto.prodMk_nhds hw))
  have hval : F (r,earlySurvival,1) = fullSliceLoss := by
    unfold F fullSliceLoss firstRebateIntegral firstBreakpointIntegral earlyFactor window
    dsimp
    ring
  rw [hval] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  have he := congrArg (fun x : ℚ => (x : ℝ)) (averageSliceLoss_eq k (by omega))
  push_cast at he
  simp [F, SubadditiveProphet.Schedule.c] at he ⊢
  exact he.symm

end SubadditiveProphet.Refined.Schedule
