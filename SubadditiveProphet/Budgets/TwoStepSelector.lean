import SubadditiveProphet.Budgets.TwoRecords

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Filter Topology Set intervalIntegral MeasureTheory
noncomputable section

/-- Lower rectangle approximation using the left profile and right kernel
values in each equal-width cell. -/
def lowerRectangles (b : ℕ) (endTime : ℝ) (profile kernel : ℝ → ℝ) : ℝ :=
  let width := endTime / b
  width * ∑ i ∈ range b, profile ((i:ℝ)*width) * kernel (((i+1:ℕ):ℝ)*width)

theorem lowerRectangles_bounds {endTime : ℝ} (ht : 0 < endTime)
    {b : ℕ} (hb : 0 < b) {profile kernel : ℝ → ℝ}
    (hp : Continuous profile) (hK : Continuous kernel)
    (hp0 : ∀ t ∈ Icc (0:ℝ) endTime, 0 ≤ profile t)
    (hK0 : ∀ t ∈ Icc (0:ℝ) endTime, 0 ≤ kernel t)
    (hpM : MonotoneOn profile (Icc (0:ℝ) endTime))
    (hKM : AntitoneOn kernel (Icc (0:ℝ) endTime)) :
    lowerRectangles b endTime profile kernel ≤ ∫ t in (0:ℝ)..endTime, profile t*kernel t ∧
      (∫ t in (0:ℝ)..endTime, profile t*kernel t) -
        (endTime/(b:ℝ))*((profile endTime-profile 0)*kernel 0+
          (kernel 0-kernel endTime)*profile endTime) ≤ lowerRectangles b endTime profile kernel := by
  let w := endTime/(b:ℝ)
  let t (i : ℕ) := (i:ℝ)*w
  let L (i : ℕ) := profile (t i)*kernel (t (i+1))
  let U (i : ℕ) := profile (t (i+1))*kernel (t i)
  have hbr : (0:ℝ)<b := by exact_mod_cast hb
  have hw : 0 ≤ w := div_nonneg ht.le hbr.le
  have ht0 : t 0 = 0 := by simp [t]
  have htb : t b = endTime := by
    unfold t w
    rw [mul_div_cancel₀ _ hbr.ne']
  have hmono : Monotone t := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw
  have hI (i : ℕ) (hi : i ≤ b) : t i ∈ Icc (0:ℝ) endTime := by
    rw [← ht0,← htb]
    exact ⟨hmono (Nat.zero_le _),hmono hi⟩
  have hCell (i : ℕ) : t (i+1)-t i = w := by unfold t; push_cast; ring
  have hIntegrable (i : ℕ) : IntervalIntegrable (fun t => profile t*kernel t) volume (t i) (t (i+1)) :=
    (hp.mul hK).intervalIntegrable _ _
  have hSum : (∑ i ∈ range b, ∫ s in t i..t (i+1), profile s*kernel s) =
      ∫ s in (0:ℝ)..endTime, profile s*kernel s := by
    rw [sum_integral_adjacent_intervals (fun i _ => hIntegrable i),ht0,htb]
  have hLo (i : ℕ) (hi : i ∈ range b) :
      w*L i ≤ ∫ s in t i..t (i+1), profile s*kernel s := by
    have hLt := mem_range.mp hi
    have h0 := hI i hLt.le
    have h1 := hI (i+1) hLt
    calc
      _ = ∫ s in t i..t (i+1), L i := by rw [intervalIntegral.integral_const,hCell,smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_on (hmono (Nat.le_succ _)) intervalIntegrable_const (hIntegrable i)
        intro s hs
        have hsI : s ∈ Icc (0:ℝ) endTime := ⟨h0.1.trans hs.1,hs.2.trans h1.2⟩
        exact mul_le_mul (hpM h0 hsI hs.1) (hKM hsI h1 hs.2) (hK0 _ h1) (hp0 _ hsI)
  have hHi (i : ℕ) (hi : i ∈ range b) :
      (∫ s in t i..t (i+1), profile s*kernel s) ≤ w*U i := by
    have hLt := mem_range.mp hi
    have h0 := hI i hLt.le
    have h1 := hI (i+1) hLt
    calc
      _ ≤ ∫ s in t i..t (i+1), U i := by
        apply integral_mono_on (hmono (Nat.le_succ _)) (hIntegrable i) intervalIntegrable_const
        intro s hs
        have hsI : s ∈ Icc (0:ℝ) endTime := ⟨h0.1.trans hs.1,hs.2.trans h1.2⟩
        exact mul_le_mul (hpM hsI h1 hs.2) (hKM h0 hsI hs.1) (hK0 _ hsI) (hp0 _ h1)
      _ = _ := by rw [intervalIntegral.integral_const,hCell,smul_eq_mul]
  have hLoSum := sum_le_sum hLo
  have hHiSum := sum_le_sum hHi
  rw [← mul_sum,hSum] at hLoSum
  rw [← mul_sum,hSum] at hHiSum
  have hE (i : ℕ) (hi : i ∈ range b) :
      U i-L i ≤ (profile (t (i+1))-profile (t i))*kernel 0 +
        (kernel (t i)-kernel (t (i+1)))*profile endTime := by
    have hLt := mem_range.mp hi
    have h0 := hI i hLt.le
    have h1 := hI (i+1) hLt
    have hK := hKM ⟨le_rfl,ht.le⟩ h0 h0.1
    have hP := hpM h0 ⟨ht.le,le_rfl⟩ h0.2
    have hd₁ := sub_nonneg.mpr (hpM h0 h1 (hmono (Nat.le_succ _)))
    have hd₂ := sub_nonneg.mpr (hKM h0 h1 (hmono (Nat.le_succ _)))
    dsimp [L,U]
    nlinarith only [mul_le_mul_of_nonneg_left hK hd₁,mul_le_mul_of_nonneg_left hP hd₂]
  have hE' := sum_le_sum hE
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,
    Finset.sum_range_sub (fun i => profile (t i)),Finset.sum_range_sub' (fun i => kernel (t i)),ht0,htb] at hE'
  have hgap := mul_le_mul_of_nonneg_left hE' hw
  change w*(∑ i ∈ range b, L i) ≤ _ ∧ _ ≤ w*(∑ i ∈ range b, L i)
  exact ⟨hLoSum, by nlinarith only [hHiSum,hgap]⟩

theorem lowerRectangles_tendsto {endTime : ℝ} (ht : 0 < endTime)
    {profile kernel : ℝ → ℝ}
    (hp : Continuous profile) (hK : Continuous kernel)
    (hp0 : ∀ t ∈ Icc (0:ℝ) endTime, 0 ≤ profile t)
    (hK0 : ∀ t ∈ Icc (0:ℝ) endTime, 0 ≤ kernel t)
    (hpM : MonotoneOn profile (Icc (0:ℝ) endTime))
    (hKM : AntitoneOn kernel (Icc (0:ℝ) endTime)) :
    Tendsto (fun b : ℕ => lowerRectangles b endTime profile kernel) atTop
      (𝓝 (∫ t in (0:ℝ)..endTime, profile t*kernel t)) := by
  let I := ∫ t in (0:ℝ)..endTime, profile t*kernel t
  let C := (profile endTime-profile 0)*kernel 0+(kernel 0-kernel endTime)*profile endTime
  have hE : Tendsto (fun b : ℕ => (endTime/(b:ℝ))*C) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul endTime).mul_const C)
  have hL : Tendsto (fun b : ℕ => I-(endTime/(b:ℝ))*C) atTop (𝓝 I) := by simpa using hE.const_sub I
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with b hb
    exact (lowerRectangles_bounds ht hb hp hK hp0 hK0 hpM hKM).2
  · filter_upwards [eventually_ge_atTop 1] with b hb
    exact (lowerRectangles_bounds ht hb hp hK hp0 hK0 hpM hKM).1

/-- The symmetric gain kernel on a selector row. -/
def twoRowKernel (s : ℝ) : ℝ := 2*(1+c)*r*Real.exp (-s)-1

theorem rowLength_continuous : Continuous rowLength := by
  have h : Continuous earlyY := by
    unfold earlyY
    simp_rw [div_eq_mul_inv,← Real.exp_neg,neg_neg]
    fun_prop
  unfold rowLength
  fun_prop

private theorem twoRowKernel_antitone : Antitone twoRowKernel := by
  intro s t h
  have hp : 0 ≤ 2*(1+c)*r := by
    have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
    have hr : 0 ≤ r := (Real.exp_pos _).le
    positivity
  unfold twoRowKernel
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) hp) _

/-- A fixed equal-bin step function suffices for the strict selector
inequalities. The subsequent integer grids may use this fixed subdivision
as the number of buyers increases. -/
theorem exists_two_selector_bins :
    ∃ b : ℕ, 0 < b ∧ rowLength T^2 < lowerRectangles b T rowLength (fun _ => 1) ∧
      b₂ < r^2*lowerRectangles b T rowLength twoRowKernel := by
  have ht : 0 < T := by norm_num [T]
  have hp0 : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ rowLength t := fun s hs => rowLength_nonneg hs.1
  have hpM : MonotoneOn rowLength (Icc (0:ℝ) T) := fun s hs t _ h => rowLength_mono hs.1 h
  have ha := lowerRectangles_tendsto (kernel := fun _ => (1:ℝ)) ht rowLength_continuous continuous_const hp0
    (fun _ _ => by norm_num) hpM antitoneOn_const
  have ha' : Tendsto (fun b => lowerRectangles b T rowLength (fun _ => 1)) atTop (𝓝 earlyArea) := by
    simpa [earlyArea] using ha
  have hg := lowerRectangles_tendsto ht rowLength_continuous
    (show Continuous twoRowKernel by unfold twoRowKernel; fun_prop) hp0
    (fun s hs => (early_kernel_pos hs.2).le) hpM (twoRowKernel_antitone.antitoneOn (Icc (0:ℝ) T))
  have hg' : Tendsto (fun b => r^2*lowerRectangles b T rowLength twoRowKernel) atTop (𝓝 earlyGain) := by
    simpa [earlyGain,twoRowKernel] using hg.const_mul (r^2)
  have hgain : b₂ < earlyGain :=
    (show b₂<(8710506/10^11:ℝ) by norm_num [b₂]).trans early_gain_lower
  have he : ∀ᶠ b : ℕ in atTop, 0 < b ∧ rowLength T^2 < lowerRectangles b T rowLength (fun _ => 1) ∧
      b₂ < r^2*lowerRectangles b T rowLength twoRowKernel := by
    filter_upwards [eventually_ge_atTop 1,ha'.eventually_const_lt early_selector_capacity,
      hg'.eventually_const_lt hgain] with b hb hA hG
    exact ⟨hb,hA,hG⟩
  exact he.exists

end
end SubadditiveProphet.Budgets.TwoRecords
