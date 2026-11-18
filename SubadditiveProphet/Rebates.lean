import SubadditiveProphet.SetCover

/-! Local rebates, including the two-date interpolation vertex. -/
namespace SubadditiveProphet
open Finset
noncomputable section

/-- The four terms used in the two-record construction, as a polynomial
in the dimensionless ratio Y/c. -/
def boostPoly (t : ℝ) : ℝ := t/2 + t^2/8 + t^3/16 + 5*t^4/128

theorem boostPoly_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ boostPoly t ∧ boostPoly t ≤ t ∧ 2 * boostPoly t - (boostPoly t)^2 ≤ t := by
  have hp (i : ℕ) : t^(i+1) ≤ t := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht' (n := i)) ht).trans_eq (one_mul _)
  refine ⟨by unfold boostPoly; positivity, ?_, ?_⟩
  · unfold boostPoly
    have h₂ : t^2 ≤ t := hp 1
    have h₃ : t^3 ≤ t := hp 2
    have h₄ : t^4 ≤ t := hp 3
    linarith
  · have h : t - 2*boostPoly t + (boostPoly t)^2 =
        t^5*(896 + 224*t + 80*t^2 + 25*t^3)/16384 := by unfold boostPoly; ring
    have : 0 ≤ t^5*(896 + 224*t + 80*t^2 + 25*t^3)/16384 := by positivity
    linarith

/-- This inequality pays for the increased saving at two enlarged vertices. -/
theorem two_vertex_slack {c Y : ℝ} (hc : 0 < c) (hY : 0 ≤ Y) (hYc : Y ≤ c) :
    let p := c * boostPoly (Y/c)
    0 ≤ p ∧ p ≤ Y ∧ 2*c*p - p^2 ≤ c*Y := by
  have h := boostPoly_bounds (div_nonneg hY hc.le) ((div_le_one hc).mpr hYc)
  dsimp only
  refine ⟨mul_nonneg hc.le h.1, ?_, ?_⟩
  · calc
      _ ≤ c*(Y/c) := mul_le_mul_of_nonneg_left h.2.1 hc.le
      _ = Y := by field_simp
  · calc
      _ = c^2*(2*boostPoly (Y/c) - (boostPoly (Y/c))^2) := by ring
      _ ≤ c^2*(Y/c) := mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg _)
      _ = _ := by field_simp

/-- Per-slice welfare in a normalized local cover menu. -/
def sliceWelfare (mass cover discount : ℚ) : ℚ := (1-discount)*mass + discount*cover

theorem sliceWelfare_le_mass {mass cover discount : ℚ} (hd : 0 ≤ discount)
    (h : cover ≤ mass) : sliceWelfare mass cover discount ≤ mass := by
  unfold sliceWelfare
  nlinarith [mul_le_mul_of_nonneg_left h hd]

theorem sliceWelfare_le_rebate {mass cover discount v d excess rest : ℚ}
    (hd : 0 < discount) (hcover : cover ≤ v-d/discount+rest)
    (hmass : v+rest=mass+excess) :
    sliceWelfare mass cover discount ≤ mass-d+discount*excess := by
  have h := mul_le_mul_of_nonneg_left hcover hd.le
  have h' : discount * (v-d/discount+rest) = discount*(mass+excess)-d := by
    rw [← hmass]
    field_simp
    ring
  unfold sliceWelfare
  linarith only [h.trans_eq h', show (1-discount)*mass+discount*(mass+excess) =
    mass+discount*excess by ring]

end
end SubadditiveProphet
