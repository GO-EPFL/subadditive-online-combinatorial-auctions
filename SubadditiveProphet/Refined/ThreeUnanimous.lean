import SubadditiveProphet.Refined.ThreeLocalRebate

namespace SubadditiveProphet.Refined.ThreeRecords

theorem clipped_rebate_lower {b m : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    b*(2-b)*min m b ≤ cappedRebate b m := by
  have h := show 0 ≤ b*(2-b) from mul_nonneg hb (by linarith only [hb'])
  have h₀ := mul_le_mul_of_nonneg_left (min_le_left m b) h
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left m b) hb
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right m b) hb
  have h₃ := mul_le_mul_of_nonneg_left (min_le_right m b) h
  have h₄ := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb'))
    (sub_nonneg.mpr (min_le_right m b))
  have h₅ := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb')
  apply le_min h₀
  exact le_min (by nlinarith only [h₁,h₂,h₄]) (by nlinarith only [h₃,h₅])

private theorem exp_three_lower (a b c : ℝ) :
    3 * Real.exp ((a+b+c)/3) ≤ Real.exp a+Real.exp b+Real.exp c := by
  let m := (a+b+c)/3
  have h (v : ℝ) : Real.exp m*(1+(v-m)) ≤ Real.exp v := by
    have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-m)) (Real.exp_pos m).le
    rw [← Real.exp_add, show m+(v-m)=v by ring] at h'
    linarith only [h']
  have hm : (1+(a-m))+(1+(b-m))+(1+(c-m)) = 3 := by dsimp [m]; ring
  have h' := congrArg (fun s => Real.exp m*s) hm
  change 3*Real.exp m ≤ _
  nlinarith only [h a,h b,h c,h']

/-- When all records use the current column, a shared rebate may be
clipped separately for each record. Bounding their common multiplier
before Jensen's inequality avoids an assumption on the separate losses. -/
theorem shared_three_rebate_lower {a b c f B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 0 ≤ B) (hf : 0 ≤ f) :
    3 * min f B * Real.exp (-(a+b+c)/3) ≤
      min (f*Real.exp (-a)) B + min (f*Real.exp (-b)) B + min (f*Real.exp (-c)) B := by
  have h (v : ℝ) (hv : 0 ≤ v) : min f B * Real.exp (-v) ≤ min (f*Real.exp (-v)) B := by
    apply le_min (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.exp_pos _).le)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)))
  have hJ := mul_le_mul_of_nonneg_left (exp_three_lower (-a) (-b) (-c)) (le_min hf hB)
  rw [show (-a + -b + -c)/3 = -(a+b+c)/3 by ring] at hJ
  linarith only [hJ,h a ha,h b hb,h c hc]

end SubadditiveProphet.Refined.ThreeRecords
