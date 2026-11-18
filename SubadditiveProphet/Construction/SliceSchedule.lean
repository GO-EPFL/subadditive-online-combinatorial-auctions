import SubadditiveProphet.Construction.Limit
import SubadditiveProphet.Interpolation

namespace SubadditiveProphet.Schedule
open Filter Topology

theorem a_pos {k : ℕ} (hk : 1 < k) (i : Fin k) : 0 < a i :=
  mul_pos (pow_pos (w_pos hk) _) (pow_pos (w_pos hk) _)

theorem a_le_r {k : ℕ} (hk : 1 < k) (i : Fin k) : a i ≤ r k :=
  mul_le_of_le_one_right (pow_nonneg (w_pos hk).le _) (u_le_one hk i)

private theorem premium_mul_w {k : ℕ} (i : Fin k) :
    premium i * w k = (r k)^3 * c k * u i := by
  unfold premium a
  linear_combination (r k)^2 * c k * u i * lam_mul_u_mul_w i

theorem normalizedBump_eq {k : ℕ} (hk : 1 < k) (i : Fin k) :
    normalizedBump i = w k * ((1-u i)/2 +
      if early i then (7/25)*expT k*(1-expT k)/u i else 0) := by
  have hu : 0 < u i := pow_pos (w_pos hk) _
  have hr : 0 < r k := pow_pos (w_pos hk) _
  have hw : 0 < w k := w_pos hk
  have hc : 0 < c k := c_pos hk
  unfold normalizedBump j boost
  rw [(eq_div_iff hw.ne').mpr (premium_mul_w i)]
  split_ifs
  all_goals field_simp [hr.ne', hc.ne', hu.ne', hw.ne']
  all_goals ring

theorem normalizedBump_bounds {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5)
    (hT : 3/4 ≤ expT k) (i : Fin k) :
    0 ≤ normalizedBump i ∧ normalizedBump i ≤ c k / 2 := by
  have he : expT k ≤ 1 := pow_le_one₀ (w_pos hk).le (w_lt_one (by omega)).le
  have hu : 0 < u i := pow_pos (w_pos hk) _
  have hu' := u_le_one hk i
  have hInner : 0 ≤ (1-u i)/2 +
      (if early i then (7/25)*expT k*(1-expT k)/u i else 0) ∧
      (1-u i)/2 + (if early i then (7/25)*expT k*(1-expT k)/u i else 0) ≤ c k/2 := by
    split_ifs with hi
    · have hTe : expT k ≤ u i := expT_le_u_of_early hk i hi
      have he' : 0 ≤ 1-expT k := sub_nonneg.mpr he
      have hb : (7/25)*expT k*(1-expT k)/u i ≤ (7/25)*(1-expT k) := by
        apply (div_le_iff₀ hu).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hTe) he']
      unfold c
      exact ⟨add_nonneg (by linarith) (by positivity), by linarith⟩
    · have hru := r_le_u hk i
      unfold c
      constructor <;> linarith
  rw [normalizedBump_eq hk]
  exact ⟨mul_nonneg (w_pos hk).le hInner.1,
    (mul_le_of_le_one_left hInner.1 (w_lt_one (by omega)).le).trans hInner.2⟩

theorem vertexFraction_bounds {k : ℕ} (hk : 1 < k) (i : Fin k)
    (hy : 0 ≤ normalizedBump i) (hyc : normalizedBump i ≤ c k) :
    0 ≤ (vertexFraction i : ℝ) ∧ (vertexFraction i : ℝ) ≤ (normalizedBump i : ℝ) ∧
      2 * (c k : ℝ) * (vertexFraction i : ℝ) - (vertexFraction i : ℝ)^2 ≤
        (c k : ℝ) * (normalizedBump i : ℝ) := by
  have hc : (0:ℝ) < (c k : ℝ) := by exact_mod_cast c_pos hk
  have hy' : (0:ℝ) ≤ (normalizedBump i : ℝ) := by exact_mod_cast hy
  have hyc' : (normalizedBump i : ℝ) ≤ (c k : ℝ) := by exact_mod_cast hyc
  have h := two_vertex_slack hc hy' hyc'
  unfold vertexFraction
  split_ifs
  · have he : ((normalizedBump i / 2 + normalizedBump i ^ 2 / (8 * c k) +
        normalizedBump i ^ 3 / (16 * c k ^ 2) + 5 * normalizedBump i ^ 4 / (128 * c k ^ 3) : ℚ) : ℝ) =
        (c k : ℝ) * boostPoly ((normalizedBump i : ℝ) / (c k : ℝ)) := by
      push_cast
      unfold boostPoly
      field_simp [hc.ne']
    simpa only [he] using h
  · push_cast
    exact ⟨le_rfl, hy', by simpa using mul_nonneg hc.le hy'⟩

theorem cast_rebate_normalized {k : ℕ} (hk : 1 < k) (i : Fin k) (m : ℚ)
    (hp : (vertexFraction i : ℝ) < (c k : ℝ)) :
    (rebate i m : ℝ) / (lam i : ℝ) = SliceProduct.rebateAt
      (a i : ℝ) (c k : ℝ) ((j i : ℝ) / (lam i : ℝ)) (vertexFraction i : ℝ) (m : ℝ) := by
  have hd : (0:ℝ) < (lam i : ℝ) := by exact_mod_cast lam_pos hk i
  have ha : (0:ℝ) < (a i : ℝ) := by exact_mod_cast a_pos hk i
  have hA : (A i : ℝ) = (1+(c k : ℝ))*(a i : ℝ) := by simp [A]
  have hV : ((a i*(1+vertexFraction i) : ℚ) : ℝ) = (a i : ℝ)*(1+(vertexFraction i : ℝ)) := by
    push_cast
    rfl
  have hgap : 0 < (A i : ℝ)-((a i*(1+vertexFraction i) : ℚ) : ℝ) := by
    rw [hA,hV]
    apply sub_pos.mpr
    rw [mul_comm (a i : ℝ) (1+(vertexFraction i : ℝ))]
    exact mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt le_rfl hp) ha
  simp only [rebate, SliceProduct.rebateAt, SliceProduct.small, SliceProduct.middle,
    SliceProduct.large, ← hV, ← hA, Rat.cast_le]
  split_ifs
  · push_cast [z]
    field_simp [hd.ne',ha.ne']
  · push_cast [z]
    field_simp [hd.ne']
  · push_cast [z,premium] at hgap ⊢
    rw [hA]
    rw [hA] at hgap
    field_simp [hd.ne',hgap.ne']
    ring
  · have hslope : ((↑(z i + premium i + 2*j i + lam i*a i*(m-A i)) : ℝ) / (lam i : ℝ)) =
        (a i : ℝ)^2*(2-(a i : ℝ))+(a i : ℝ)^2*(c k : ℝ)+2*((j i : ℝ)/(lam i : ℝ))+
          (a i : ℝ)*((m : ℝ)-(A i : ℝ)) := by
      push_cast [z,premium]
      field_simp [hd.ne']
    have hcap : ((sliceLoss i : ℝ)/(lam i : ℝ)) =
        2*((a i : ℝ)^2*(2-(a i : ℝ)))-(a i : ℝ)^2+3*((j i : ℝ)/(lam i : ℝ)) := by
      push_cast [sliceLoss,z]
      field_simp [hd.ne']
    rw [Rat.cast_min, ← min_div_div_right hd.le, hslope, hcap]

theorem cast_bump_mul {k : ℕ} (hk : 1 < k) (i : Fin k) :
    (j i : ℝ) / (lam i : ℝ) = (a i : ℝ)^2*(c k : ℝ)*(normalizedBump i : ℝ) := by
  have ha : (0:ℝ) < (a i : ℝ) := by exact_mod_cast a_pos hk i
  have hc : (0:ℝ) < (c k : ℝ) := by exact_mod_cast c_pos hk
  have hd : (0:ℝ) < (lam i : ℝ) := by exact_mod_cast lam_pos hk i
  push_cast [normalizedBump,premium]
  field_simp [ha.ne',hc.ne',hd.ne']

theorem rebate_interpolated {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) {m : ℚ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    SliceProduct.Interpolated (SliceProduct.vertex (a i : ℝ) (c k : ℝ)
      ((a i : ℝ)^2*(c k : ℝ)*(normalizedBump i : ℝ)) (vertexFraction i : ℝ))
      ⟨(m : ℝ), (rebate i m : ℝ)/(lam i : ℝ)⟩ := by
  obtain ⟨hy,hy'⟩ := normalizedBump_bounds hk hr hT i
  have hc : 0 < c k := c_pos hk
  have hyc : normalizedBump i < c k := by linarith
  have hp := (vertexFraction_bounds hk i hy hyc.le).2.1.trans_lt
    (show (normalizedBump i : ℝ) < (c k : ℝ) by exact_mod_cast hyc)
  rw [cast_rebate_normalized hk i m hp, cast_bump_mul hk]
  exact SliceProduct.rebateAt_interpolated (by exact_mod_cast a_pos hk i) hp
    (by exact_mod_cast hm) (by exact_mod_cast hm')

theorem rebate_price_floor {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) {m : ℚ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    m/10 ≤ m - rebate i m / lam i := by
  obtain ⟨hy,hy'⟩ := normalizedBump_bounds hk hr hT i
  have ha : (0 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (a_pos hk i).le
  have ha' : (a i : ℝ) ≤ (2/5 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr ((a_le_r hk i).trans hr)
    simpa using h
  have hc : (0 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast (c_pos hk).le
  have hc' : (c k : ℝ) ≤ 1 := by
    have h : c k ≤ 1 := sub_le_self _ (pow_nonneg (w_pos hk).le _)
    exact_mod_cast h
  have hy₀ : (0 : ℝ) ≤ (normalizedBump i : ℝ) := by exact_mod_cast hy
  have hy₁ : (normalizedBump i : ℝ) ≤ (c k : ℝ)/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hy'
    push_cast at h
    exact h
  have hp := (vertexFraction_bounds hk i hy (hy'.trans (by linarith [c_pos hk]))).1
  have h := SliceProduct.interpolated_rebate_le (SliceProduct.vertex_rebate_le ha ha' hc hc' hy₀ hy₁ hp)
    (rebate_interpolated hk hr hT i hm hm')
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  change (rebate i m : ℝ)/(lam i : ℝ) ≤ (9/10)*(m : ℝ) at h
  linarith

/-- Affine rebate savings are bounded by the slice loss once the overlap of
all nonsingleton pieces is estimated by their product of miss probabilities. -/
theorem rebate_product_bound {k : ℕ} (hk : 1 < k) (hr : r k ≤ 2/5) (hT : 3/4 ≤ expT k)
    (i : Fin k) (ms : List ℚ) (hms : ∀ m ∈ ms, 0 ≤ m ∧ m ≤ 1) :
    SliceProduct.saving (ms.map fun m : ℚ => ⟨(m : ℝ), (rebate i m : ℝ)/(lam i : ℝ)⟩) ≤
      (sliceLoss i : ℝ)/(lam i : ℝ) := by
  obtain ⟨hy,hy'⟩ := normalizedBump_bounds hk hr hT i
  have hc : 0 < c k := c_pos hk
  have hac : a i + c k ≤ 1 := by unfold c; linarith [a_le_r hk i]
  have hyc : normalizedBump i ≤ c k := by linarith
  obtain ⟨hp, hpY, hp₂⟩ := vertexFraction_bounds hk i hy hyc
  have hy'₁ : (normalizedBump i : ℝ) ≤ (c k : ℝ)/2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hy'
    push_cast at h
    exact h
  have hc₀ : 0 ≤ (c k : ℝ) := by exact_mod_cast hc.le
  have hca : (c k : ℝ) ≤ 1-(a i : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hac
    push_cast at h
    linarith
  have hySq : (c k : ℝ)*(normalizedBump i : ℝ) ≤ (1-(a i : ℝ))^2 := by
    have h := mul_le_mul_of_nonneg_left hy'₁ hc₀
    nlinarith only [h,sq_nonneg (c k : ℝ),pow_le_pow_left₀ hc₀ hca 2]
  have hh := SliceProduct.full_slice_product (a := (a i : ℝ)) (c := (c k : ℝ))
    (Y := (normalizedBump i : ℝ)) (p := (vertexFraction i : ℝ))
    (by exact_mod_cast (a_pos hk i).le) hc₀ (by exact_mod_cast hac) (by exact_mod_cast hy)
    (by exact_mod_cast hyc) hySq hp hpY hp₂
    (ms.map fun m : ℚ => ⟨(m : ℝ), (rebate i m : ℝ)/(lam i : ℝ)⟩) (by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
      exact rebate_interpolated hk hr hT i (hms _ hm).1 (hms _ hm).2)
  convert hh using 1
  rw [← cast_bump_mul hk]
  have hd : (0 : ℝ) < (lam i : ℝ) := by exact_mod_cast lam_pos hk i
  push_cast [sliceLoss,z]
  field_simp [hd.ne']

end SubadditiveProphet.Schedule
