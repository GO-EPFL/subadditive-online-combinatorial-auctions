import SubadditiveProphet.Budgets.Secants

namespace SubadditiveProphet.Budgets.Interval.Box

private def scale : ℚ := 10^12

private def rounded (I : Box) : Box :=
  ⟨(⌊I.lo*scale⌋:ℚ)/scale,(⌈I.hi*scale⌉:ℚ)/scale⟩

private theorem Contains.roundedFine {I : Box} {x : ℝ} (h : I.Contains x) : I.rounded.Contains x := by
  apply h.weaken
  · exact (div_le_iff₀ (by norm_num [scale])).mpr (Int.floor_le _)
  · exact (le_div_iff₀ (by norm_num [scale])).mpr (Int.le_ceil _)

private def squareRounds (I : Box) : ℕ → Box
  | 0 => I
  | n+1 => let J := squareRounds I n; (J.mul J).rounded

private theorem squareRounds_sound {I : Box} {x : ℝ} (h : I.Contains x) (n : ℕ) :
    (squareRounds I n).Contains (x^((2:ℕ)^n)) := by
  induction n with
  | zero => simpa [squareRounds] using h
  | succ n ih =>
    rw [pow_succ (2:ℕ),pow_mul,pow_two]
    exact (ih.mul ih).roundedFine

/-- Tight exponential intervals using range reduction and outward-rounded
squaring. The bounded branch keeps the rational denominators small. -/
def fineExp (I : Box) : Box :=
  if |I.lo| ≤ 8 ∧ |I.hi| ≤ 8 then
    squareRounds ((Box.mk (I.lo/64) (I.hi/64)).exp 10).rounded 6
  else I.expAny

theorem Contains.fineExp {I : Box} {x : ℝ} (h : I.Contains x) : I.fineExp.Contains (Real.exp x) := by
  unfold Box.fineExp
  split_ifs with hb
  · let J : Box := ⟨I.lo/64,I.hi/64⟩
    have hJ : J.Contains (x/64) := by
      exact ⟨by push_cast [J]; exact div_le_div_of_nonneg_right h.1 (by norm_num),
        by push_cast [J]; exact div_le_div_of_nonneg_right h.2 (by norm_num)⟩
    have hlo : |J.lo| ≤ 1 := by
      dsimp [J]; rw [abs_div,abs_of_pos (by norm_num : (0:ℚ)<64)]
      exact (div_le_one (by norm_num)).mpr (hb.1.trans (by norm_num))
    have hhi : |J.hi| ≤ 1 := by
      dsimp [J]; rw [abs_div,abs_of_pos (by norm_num : (0:ℚ)<64)]
      exact (div_le_one (by norm_num)).mpr (hb.2.trans (by norm_num))
    have he := squareRounds_sound ((hJ.exp (n := 10) (by decide) hlo hhi).roundedFine) 6
    rw [← Real.exp_nat_mul, show (↑((2:ℕ)^6):ℝ)*(x/64)=x by norm_num; ring] at he
    exact he
  · exact h.expAny

end SubadditiveProphet.Budgets.Interval.Box
