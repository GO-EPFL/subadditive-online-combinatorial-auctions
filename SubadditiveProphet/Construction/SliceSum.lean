import SubadditiveProphet.Construction.Limit

namespace SubadditiveProphet.Schedule
open Finset Filter Topology

theorem average_u (k : ℕ) : (∑ i : Fin k, u i)/(k:ℚ) = c k := by
  have h := geom_sum_mul_neg (w k) k
  rw [show (1:ℚ)-w k = 1/k by unfold w; ring] at h
  simp only [u, Fin.sum_univ_eq_sum_range, div_eq_mul_inv, one_mul, c, r] at h ⊢
  exact h

theorem average_u_sq (k : ℕ) (hk : 1 < k) :
    (∑ i : Fin k, (u i)^2)/(k:ℚ) = (1-(r k)^2)/(1+w k) := by
  have hfactor : 1-(w k)^2 = (1/k)*(1+w k) := by unfold w; ring
  have hr : ((w k)^2)^k = (r k)^2 := by
    unfold r
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have h := geom_sum_mul_neg ((w k)^2) k
  rw [hfactor, hr] at h
  have hw : 0 < 1+w k := by linarith [w_pos hk]
  apply (eq_div_iff hw.ne').mpr
  simp only [u]
  have he (i : ℕ) : ((w k)^i)^2 = ((w k)^2)^i := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range]
  linear_combination h

theorem early_count (k : ℕ) : (univ.filter fun i : Fin k => early i).card = 91*k/500 := by
  let N := 91*k/500
  have hN : N ≤ k := by dsimp [N]; omega
  let e := Fin.castLEEmb hN
  have h : (univ.filter fun i : Fin k => early i) = univ.map e := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, early, decide_eq_true_eq]
    constructor
    · intro hi
      exact ⟨⟨i.val, by dsimp [N]; omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      change 500*(j.val+1) ≤ 91*k
      dsimp [N] at hj
      omega
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- Full-slice losses summed over the equal-sized slices of the common column. -/
def averageSliceLoss (k : ℕ) : ℚ := (∑ i : Fin k, sliceLoss i)/(k:ℚ)

private theorem averageSliceLoss_eq (k : ℕ) (hk : 1 < k) :
    let u₂ := (1-(r k)^2)/(1+w k)
    averageSliceLoss k = (r k)^3/w k*(3*c k-2*r k*u₂) +
      3*((r k)^3*c k*(c k-u₂)/2 + boost k*((91*k/500 : ℕ):ℚ)/k) := by
  dsimp only
  have hterm (i : Fin k) : sliceLoss i = (r k)^3/w k*(3*u i-2*r k*(u i)^2) +
      3*((r k)^3*c k/2*(u i-(u i)^2) + if early i then boost k else 0) := by
    have h := lam_mul_u_mul_w i
    have hprod : lam i * (a i)^2 = (r k)^3/w k*u i := by
      field_simp [(w_pos hk).ne']
      unfold a
      linear_combination (r k)^2*u i*h
    unfold sliceLoss z j
    calc
      _ = lam i*(a i)^2*(3-2*a i) +
          3*((r k)^3*c k*u i*(1-u i)/2 + if early i then boost k else 0) := by ring
      _ = _ := by rw [hprod]; unfold a; ring
  unfold averageSliceLoss
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hb : (∑ i : Fin k, if early i then boost k else 0) = ((91*k/500 : ℕ) : ℚ)*boost k := by
    rw [← sum_filter, sum_const, early_count, nsmul_eq_mul]
  rw [hb]
  calc
    _ = (r k)^3/w k*(3*((∑ i : Fin k, u i)/k)-2*r k*((∑ i : Fin k, (u i)^2)/k)) +
        3*((r k)^3*c k/2*(((∑ i : Fin k, u i)/k)-((∑ i : Fin k, (u i)^2)/k)) +
          boost k*((91*k/500 : ℕ):ℚ)/k) := by ring
    _ = _ := by rw [average_u, average_u_sq k hk]; ring

theorem tendsto_averageSliceLoss :
    Tendsto (fun k => (averageSliceLoss k : ℝ)) atTop (𝓝 (Dstar+3*H)) := by
  have hW : Tendsto (fun k => (w k : ℝ)) atTop (𝓝 1) := by
    simpa [w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  have hC : Tendsto (fun k => (c k : ℝ)) atTop (𝓝 SubadditiveProphet.c) := by
    simpa [c, SubadditiveProphet.c] using tendsto_r.const_sub (1:ℝ)
  let second (k : ℕ) : ℝ := (1-(r k:ℝ)^2)/(1+(w k:ℝ))
  have hU : Tendsto second atTop (𝓝 ((1-SubadditiveProphet.r^2)/2)) := by
    have h := ((tendsto_r.pow 2).const_sub (1:ℝ)).div (hW.const_add (1:ℝ)) (by norm_num)
    simpa only [second, Pi.div_def, one_add_one_eq_two] using h
  have hB : Tendsto (fun k => (boost k:ℝ)) atTop (𝓝 SubadditiveProphet.boost) := by
    have h := (((tendsto_r.pow 3).const_mul (7/25:ℝ)).mul hC).mul
      (tendsto_expT.mul (tendsto_expT.const_sub (1:ℝ)))
    convert h using 1
    · funext k
      simp [boost]
      ring
    · unfold SubadditiveProphet.boost
      ring
  let f (k : ℕ) : ℝ := (r k : ℝ)^3/(w k : ℝ)*(3*(c k : ℝ)-2*(r k : ℝ)*second k) +
    3*((r k : ℝ)^3*(c k : ℝ)*((c k : ℝ)-second k)/2 +
      (boost k : ℝ)*(((91*k/500 : ℕ) : ℝ)/k))
  have hlim :=
    (((tendsto_r.pow 3).div hW one_ne_zero).mul
      ((hC.const_mul (3:ℝ)).sub ((tendsto_r.const_mul (2:ℝ)).mul hU))).add
      ((((((tendsto_r.pow 3).mul hC).mul (hC.sub hU)).div_const (2:ℝ)).add
        (hB.mul date_limit)).const_mul (3:ℝ))
  have hlim' : Tendsto f atTop (𝓝 (Dstar+3*H)) := by
    convert hlim using 1
    · funext k
      rfl
    · unfold Dstar Z H SubadditiveProphet.c
      ring
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  have he := congrArg (fun x : ℚ => (x : ℝ)) (averageSliceLoss_eq k hk)
  push_cast at he
  dsimp [f,second]
  rw [he]
  ring

end SubadditiveProphet.Schedule
