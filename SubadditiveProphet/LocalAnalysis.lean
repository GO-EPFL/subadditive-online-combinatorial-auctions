import SubadditiveProphet.Constants
import SubadditiveProphet.Rebates

namespace SubadditiveProphet
noncomputable section

/-- Dimensionless rebate as a function of u = exp(-s). -/
def rebateY (u : ℝ) : ℝ :=
  (1-u)/2 + if earlyExp ≤ u then (7/25)*earlyExp*(1-earlyExp)/u else 0

theorem local_parameters {u : ℝ} (hu : r ≤ u) (hu' : u ≤ 1) :
    0 ≤ rebateY u ∧ rebateY u < c ∧ 2*rebateY u ≤ 1-r*u ∧
      c*rebateY u < (1-r*u)^2 := by
  have hr := r_coarse
  have he := earlyExp_coarse
  have hc : 0 < c := by unfold c; linarith
  have hu₀ : 0 < u := by linarith
  have he₀ : 0 < earlyExp := by linarith
  have hY : 0 ≤ rebateY u ∧ rebateY u ≤ c/2 := by
    unfold rebateY
    split_ifs with h
    · have he' : 0 ≤ 1-earlyExp := by linarith
      have hd : (7/25)*earlyExp*(1-earlyExp)/u ≤ (7/25)*(1-earlyExp) := by
        apply (div_le_iff₀ hu₀).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) he']
      unfold c
      constructor
      · exact add_nonneg (by linarith) (by positivity)
      · linarith
    · simp only [add_zero]
      unfold c
      constructor <;> linarith
  have ha : c ≤ 1-r*u := by
    unfold c
    nlinarith only [mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hu')]
  refine ⟨hY.1, by linarith, by linarith, ?_⟩
  have hs := pow_le_pow_left₀ hc.le ha 2
  nlinarith only [hs, mul_nonneg hc.le (show 0 ≤ c/2-rebateY u by linarith), sq_pos_of_pos hc]

/-- The four marginal-overlap comparisons for the full-slice product bound. -/
theorem slice_vertex_inequalities {a c Y lam : ℝ}
    (hc : 0 ≤ c) (hl : 0 ≤ lam) (hY : 0 ≤ Y)
    (h₁ : Y ≤ c) (h₂ : 2*Y ≤ 1-a) (h₃ : c*Y ≤ (1-a)^2) :
    let A := (1+c)*a
    let z := lam*a^2*(2-a)
    let d := lam*a^2*c
    let j := lam*a^2*c*Y
    j ≤ lam*a^2*c^2 ∧ z+d+2*j ≤ lam*A*(1-(1-a)^2) ∧
      z+j ≤ lam*a*(1-(1-a)*(1-A)) ∧ j ≤ lam*a^2*(1-a)^2 := by
  dsimp only
  have hn : 0 ≤ lam*a^2 := mul_nonneg hl (sq_nonneg _)
  have hd := mul_nonneg hn hc
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [mul_nonneg hd (sub_nonneg.mpr h₁)]
  · nlinarith only [mul_nonneg hd (sub_nonneg.mpr h₂)]
  · nlinarith only [mul_nonneg hd (show 0 ≤ 1-a-Y by linarith)]
  · nlinarith only [mul_nonneg hn (sub_nonneg.mpr h₃)]

/-- The pointwise slack used to pay for erasing coincident two-record dates.
Bounding the rectangular boost by its full height works on the entire interval. -/
theorem twoRecord_date_slack {u : ℝ} (hu : u ≤ 1) :
    4/1000 < r^2/2 + r^3*c*(u-r) - r^3*u*(2-r*u) -
      (r^3*c/2*u*(1-u)+boost) := by
  have hr := r_coarse
  have h := twoRecord_slack_at_zero
  unfold c at h ⊢
  have hpos : 0 < r := by linarith
  have hfactor : 0 ≤ (1-r)+(1+r)*(1-u) := by
    have : 0 ≤ (1+r)*(1-u) := mul_nonneg (by linarith) (sub_nonneg.mpr hu)
    linarith
  nlinarith only [h, mul_nonneg (mul_nonneg (pow_nonneg hpos.le 3) (sub_nonneg.mpr hu)) hfactor]

end
end SubadditiveProphet
