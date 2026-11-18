import SubadditiveProphet.Budgets.FineExponential

namespace SubadditiveProphet.Budgets.Interval.Box

private def unit : ℕ := 10^18

private theorem unit_pos : 0 < unit := by norm_num [unit]

private structure Mantissa where
  lo : ℕ
  hi : ℕ

private def Mantissa.box (I : Mantissa) : Box :=
  ⟨(I.lo:ℚ)/unit, (I.hi:ℚ)/unit⟩

private def Mantissa.mul (I J : Mantissa) : Mantissa :=
  ⟨I.lo * J.lo / unit, I.hi * J.hi / unit + 1⟩

private theorem mantissa_mul {I J : Mantissa} {x y : ℝ}
    (hx : I.box.Contains x) (hy : J.box.Contains y) : (I.mul J).box.Contains (x*y) := by
  have hP : (0:ℝ) < unit := by exact_mod_cast unit_pos
  have h₀ (b : ℕ) : 0 ≤ (b:ℝ)/(unit:ℝ) := by positivity
  have hL : ((I.lo * J.lo / unit : ℕ):ℝ)/(unit:ℝ) ≤
      ((I.lo:ℝ)/(unit:ℝ))*((J.lo:ℝ)/(unit:ℝ)) := by
    have h : ((I.lo * J.lo / unit : ℕ):ℝ)*(unit:ℝ) ≤ (I.lo:ℝ)*(J.lo:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (I.lo*J.lo) unit
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ hP (mul_pos hP hP)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h hP.le]
  have hU : ((I.hi:ℝ)/(unit:ℝ))*((J.hi:ℝ)/(unit:ℝ)) ≤
      ((I.hi * J.hi / unit + 1 : ℕ):ℝ)/(unit:ℝ) := by
    have h : (I.hi:ℝ)*(J.hi:ℝ) ≤ ((I.hi * J.hi / unit + 1 : ℕ):ℝ)*(unit:ℝ) := by
      exact_mod_cast (show I.hi*J.hi ≤ (I.hi*J.hi/unit+1)*unit from
        by simpa only [Nat.mul_comm unit] using (Nat.lt_mul_div_succ (I.hi*J.hi) unit_pos).le)
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos hP hP) hP).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h hP.le]
  unfold Mantissa.box Contains at hx hy
  push_cast at hx hy
  unfold Mantissa.mul Mantissa.box Contains
  push_cast
  push_cast at hU
  exact ⟨hL.trans (mul_le_mul hx.1 hy.1 (h₀ _) ((h₀ _).trans hx.1)),
    (mul_le_mul hx.2 hy.2 ((h₀ _).trans hy.1) (h₀ _)).trans hU⟩

private def posAtom : Mantissa := ⟨1000977039492416535,1000977039492416536⟩
private def negAtom : Mantissa := ⟨999023914181975662,999023914181975663⟩

private theorem posAtom_sound : posAtom.box.Contains (Real.exp (1/1024)) := by
  have h := contains_expPoint (1/1024:ℚ) 8 (by decide)
    (abs_le.mpr ⟨by norm_num, by norm_num⟩)
  push_cast at h
  exact h.weaken
    (by norm_num [Mantissa.box,posAtom,unit,expPoint,Finset.sum_range_succ])
    (by norm_num [Mantissa.box,posAtom,unit,expPoint,Finset.sum_range_succ])

private theorem negAtom_sound : negAtom.box.Contains (Real.exp (-1/1024)) := by
  have h := contains_expPoint (-1/1024:ℚ) 8 (by decide)
    (abs_le.mpr ⟨by norm_num, by norm_num⟩)
  push_cast at h
  exact h.weaken
    (by norm_num [Mantissa.box,negAtom,unit,expPoint,Finset.sum_range_succ])
    (by norm_num [Mantissa.box,negAtom,unit,expPoint,Finset.sum_range_succ])

private def Mantissa.power (A : Mantissa) : ℕ → ℕ → Mantissa
  | 0, _ => ⟨unit,unit⟩
  | fuel+1, n =>
    if n=0 then ⟨unit,unit⟩ else
    let h := A.power fuel (n/2)
    let s := h.mul h
    if n%2=0 then s else s.mul A

private theorem mantissa_power {I : Mantissa} {x : ℝ} (hI : I.box.Contains x) :
    ∀ fuel n : ℕ, n<2^fuel → (I.power fuel n).box.Contains (x^n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h : n=0 := by simpa using hn
    subst n
    simp [Mantissa.power,Mantissa.box,Contains,unit]
  | succ fuel ih =>
    intro n hn
    by_cases hnz : n=0
    · simp [hnz,Mantissa.power,Mantissa.box,Contains,unit]
    have hf : n/2<2^fuel := by rw [pow_succ] at hn; omega
    have hs := mantissa_mul (ih (n/2) hf) (ih (n/2) hf)
    rw [← pow_add] at hs
    rw [Mantissa.power,if_neg hnz]
    split_ifs with hm
    · rw [show x^n=x^(n/2+n/2) by congr 1; omega]
      exact hs
    · rw [show x^n=x^(n/2+n/2+1) by congr 1; omega, pow_succ]
      exact mantissa_mul hs hI

private def atInteger (n : ℤ) : Box :=
  if n < 0 then (negAtom.power 14 n.natAbs).box else (posAtom.power 14 n.natAbs).box

private theorem atInteger_sound (n : ℤ) (hn : n.natAbs < 16384) :
    (atInteger n).Contains (Real.exp ((n:ℝ)/1024)) := by
  unfold atInteger
  split_ifs with h
  · have h₁ := mantissa_power negAtom_sound 14 n.natAbs (by simpa using hn)
    rw [←Real.exp_nat_mul] at h₁
    convert h₁ using 2
    have hn' : ((n.natAbs:ℕ):ℤ) = -n := by omega
    have hn'' : (n.natAbs:ℝ) = -(n:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:ℝ)) hn'
    linarith only [hn'']
  · have h₁ := mantissa_power posAtom_sound 14 n.natAbs (by simpa using hn)
    rw [←Real.exp_nat_mul] at h₁
    convert h₁ using 2
    have hn' : ((n.natAbs:ℕ):ℤ) = n := by omega
    have hn'' : (n.natAbs:ℝ) = (n:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hn'
    linarith only [hn'']

/-- A fast interval for exponential values on the 1/1024 grid. The
general rational branch uses the existing Taylor interval. -/
def dyadicExpPoint (a : ℚ) : Box :=
  let n := ⌊a*1024⌋
  if (n:ℚ) = a*1024 ∧ n.natAbs < 16384 then atInteger n else (Box.pt a).fineExp

theorem dyadicExpPoint_contains (a : ℚ) : (dyadicExpPoint a).Contains (Real.exp (a:ℝ)) := by
  unfold dyadicExpPoint
  dsimp only
  split_ifs with h
  · have h' := congrArg (fun q : ℚ => (q:ℝ)) h.1
    push_cast at h'
    convert atInteger_sound _ h.2 using 2
    linarith only [h']
  · exact (Box.contains_pt a).fineExp

end SubadditiveProphet.Budgets.Interval.Box
