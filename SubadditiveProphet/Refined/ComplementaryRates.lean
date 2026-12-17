import SubadditiveProphet.Refined.ComplementaryRebate

namespace SubadditiveProphet.Refined
noncomputable section

theorem cappedRebate_nonnegative {b v : ℝ} (hb : b ∈ Set.Icc 0 1) (hv : 0 ≤ v) :
    0 ≤ cappedRebate b v := by
  have h : 0 ≤ b*(2-b) := mul_nonneg hb.1 (by linarith only [hb.2])
  have h' : 0 ≤ b^2*(1-b) := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb.2)
  have h'' : 0 ≤ b^2*(3-2*b) := mul_nonneg (sq_nonneg b) (by linarith only [hb.2])
  exact le_min (mul_nonneg h hv) (le_min (add_nonneg h' (mul_nonneg hb.1 hv)) h'')

/-- Coarse uniform bounds for the available correction on a nonshared date. -/
theorem complementary_stage_rates {b e R D : ℝ}
    (hb : b ∈ Set.Icc (135/1000) (483/1000)) (hR : 0 ≤ R)
    (he : 0 ≤ e) (he' : e ≤ (1065/1000)*b)
    (hD : D ≤ R*(48/100))
    (hRate : (168/1000 ≤ R*e) ∨ (b ≤ 27/100 ∧ 134/1000 ≤ R*e)) :
    let κ := e-cappedRebate b e
    0 ≤ κ ∧ (44/1000:ℝ) < R*κ ∧ (6/100:ℝ) < b*(2-b)-e ∧ D ≤ R*(1-κ) := by
  let κ := e-cappedRebate b e
  have hb₀ : 0 ≤ b := by linarith only [hb.1]
  have hb₁ : b ≤ 1 := by linarith only [hb.2]
  have hRed := cappedRebate_le_tangent b e
  have hκ : e*(1-b)^2 ≤ κ := by unfold κ; nlinarith only [hRed]
  have hκ₀ : 0 ≤ κ := (mul_nonneg he (sq_nonneg _)).trans hκ
  have hκ₁ : κ ≤ e := sub_le_self _ (cappedRebate_nonnegative ⟨hb₀,hb₁⟩ he)
  have hRate' : 44/1000 < R*κ := by
    have hn := mul_le_mul_of_nonneg_left hκ hR
    have hMul (v z : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1-b) (hz : 0 ≤ z) (hz' : z ≤ R*e) :
        z*v^2 ≤ R*κ := by
      have hs := pow_le_pow_left₀ hv hv' 2
      exact ((mul_le_mul_of_nonneg_left hs hz).trans
        (mul_le_mul_of_nonneg_right hz' (sq_nonneg _))).trans (by nlinarith only [hn])
    rcases hRate with h | ⟨hb',h⟩
    · have h := hMul (517/1000) (168/1000) (by norm_num) (by linarith only [hb.2]) (by norm_num) h
      norm_num at h ⊢
      linarith only [h]
    · have h := hMul (73/100) (134/1000) (by norm_num) (by linarith only [hb']) (by norm_num) h
      norm_num at h ⊢
      linarith only [h]
  have hSlack : 6/100 < b*(2-b)-e := by
    have h₁ := mul_nonneg hb₀ (show 0 ≤ 483/1000-b by linarith only [hb.2])
    nlinarith only [h₁,hb.1,he']
  have hRoom : D ≤ R*(1-κ) := by
    have hE : κ ≤ 1-48/100 := by linarith only [hκ₁,he',hb.2]
    exact hD.trans (mul_le_mul_of_nonneg_left (by linarith only [hE]) hR)
  exact ⟨hκ₀,hRate',hSlack,hRoom⟩

/-- Allow either single-hit lower bound to be negative when converting
positive association to a deficit from the nominal pair credit. -/
theorem joint_credit_lower {b c q q' d d' j : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hd : 0 ≤ d) (hd' : 0 ≤ d') (h₁ : b-d ≤ q) (h₂ : c-d' ≤ q') (hj : q*q' ≤ j) :
    b*c - c*d - b*d' ≤ j := by
  by_cases hB : b-d ≤ 0
  · have h₀ := mul_nonneg hc (neg_nonneg.mpr hB)
    have h₁ := mul_nonneg hb hd'
    nlinarith only [h₀,h₁,(mul_nonneg hq hq').trans hj]
  by_cases hC : c-d' ≤ 0
  · have h₀ := mul_nonneg hb (neg_nonneg.mpr hC)
    have h₂ := mul_nonneg hc hd
    nlinarith only [h₀,h₂,(mul_nonneg hq hq').trans hj]
  have hp := (mul_le_mul h₁ h₂ (le_of_not_ge hC) hq).trans hj
  nlinarith only [hp,mul_nonneg hd hd']

/-- The covariance and the local mass shortfall pay the whole weighted
single-hit deficit attributable to one stage. -/
theorem complementary_deficit_paid {α : Type} (I : Finset α) (weight loss : α → ℝ)
    {k a bmax J gap shortfall covariance : ℝ} (hk : 0 < k)
    (ha : 0 ≤ a) (hs : 0 ≤ shortfall)
    (hw : ∀ t ∈ I, 0 ≤ weight t ∧ weight t ≤ bmax)
    (hl : ∀ t ∈ I, 0 ≤ loss t)
    (hJ : (∑ t ∈ I, weight t/k) ≤ J)
    (hGap : a*J ≤ gap)
    (hC : a*bmax*(∑ t ∈ I, loss t/k) ≤ covariance) :
    a*(∑ t ∈ I, weight t*(shortfall+loss t)/k) ≤ gap*shortfall+covariance := by
  have hRow : (∑ t ∈ I, weight t*(shortfall+loss t)/k) ≤
      (∑ t ∈ I, weight t/k)*shortfall + bmax*(∑ t ∈ I, loss t/k) := by
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have h := mul_le_mul_of_nonneg_right (hw t ht).2 (div_nonneg (hl t ht) hk.le)
    calc
      _ = weight t/k*shortfall+weight t*(loss t/k) := by ring
      _ ≤ _ := add_le_add_right h _
  have hS := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ ha) hs).trans
    (mul_le_mul_of_nonneg_right hGap hs)
  nlinarith only [mul_le_mul_of_nonneg_left hRow ha,hS,hC]

/-- Coupling errors are paid before dividing by the positive piece mass.
The row loss therefore remains uniform for all actual complementary covers. -/
theorem conditional_covariance_error {e e' w w' joint joint' q err : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ err)
    (hme : |e-e'| ≤ err) (hmw : |w-w'| ≤ err) (hmj : |joint-joint'| ≤ err)
    (hBound : e'*q ≤ joint') :
    e*(q-w') ≤ joint-e*w+3*err := by
  have hd := mul_le_mul_of_nonneg_right (abs_le.mp hme).2 hq.1
  have hd' := mul_le_of_le_one_right hr hq.2
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp hmw).2 he
  have hw' := mul_le_of_le_one_left hr he'
  have hj := (abs_le.mp hmj).1
  nlinarith only [hd,hd',hw,hw',hj,hBound]

end
end SubadditiveProphet.Refined
