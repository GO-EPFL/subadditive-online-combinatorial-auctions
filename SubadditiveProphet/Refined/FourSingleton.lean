import SubadditiveProphet.Budgets.FourDateWeights

namespace SubadditiveProphet.Refined
open Finset Construction Budgets.FourRecords

noncomputable section

/-- Number of focal records for which all three other records have a
different current column. Each such focal record can add a third rival. -/
def singletonCount (p : Fin 15) : ℕ :=
  (univ.filter fun i : Fin 4 => (fourEligible p i).card = 3).card

def singletonLevel (i : Fin 4) (p : Fin 15) : ℝ :=
  if i.val + 1 ≤ singletonCount p then 1 else 0

theorem singletonLevel_sum (p : Fin 15) :
    (∑ i, singletonLevel i p) = singletonCount p := by
  have h : ∀ q : Fin 15,
      (∑ i : Fin 4, if i.val + 1 ≤ singletonCount q then (1 : ℕ) else 0) =
        singletonCount q := by
    decide +kernel
  unfold singletonLevel
  exact_mod_cast h p

/-- Joint masses of 16 date bins and the 15 equality patterns. -/
structure BinnedDates (P : Profile) where
  weight : Fin 16 → Fin 15 → ℝ
  nonneg : ∀ i p, 0 ≤ weight i p
  bin_mass : ∀ i, ∑ p, weight i p = 1 / 16
  partition_mass : ∀ p, ∑ i, weight i p = P.weight p

/-- The deficit of a constant trial rate relative to the interval rates,
integrated over the whole date axis. -/
def rateDeficit (rate : Fin 16 → ℝ) (trial : ℝ) : ℝ :=
  (∑ i, max 0 (trial - rate i)) / 16

def singletonAffine (rate : Fin 16 → ℝ) (trial : Fin 4 → ℝ) (p : Fin 15) : ℝ :=
  r^3 * ∑ j : Fin 4, (trial j * singletonLevel j p - rateDeficit rate (trial j))

def singletonPremium {P : Profile} (D : BinnedDates P) (rate : Fin 16 → ℝ) : ℝ :=
  r^3 * ∑ i : Fin 16, ∑ p : Fin 15, D.weight i p * rate i * singletonCount p

theorem BinnedDates.affine_subset_lower {P : Profile} (D : BinnedDates P)
    (rate : Fin 16 → ℝ) (trial : ℝ) (f : Fin 15 → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) :
    trial * P.mean f - rateDeficit rate trial ≤ ∑ i, ∑ p, D.weight i p * (rate i * f p) := by
  have hP : P.mean f = ∑ i, ∑ p, D.weight i p * f p := by
    simp only [Profile.mean, ← D.partition_mass, sum_mul]
    exact sum_comm
  have hterm (i : Fin 16) (p : Fin 15) :
      D.weight i p * (trial * f p) - D.weight i p * max 0 (trial-rate i) ≤
        D.weight i p * (rate i * f p) := by
    have hd := D.nonneg i p
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 (trial-rate i)) (hf p).1
    have h₂ := mul_le_mul_of_nonneg_left (hf p).2 (le_max_left 0 (trial-rate i))
    have h₃ : (trial-rate i) * f p ≤ max 0 (trial-rate i) := by linarith only [h₁,h₂]
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hd]
  have hs := sum_le_sum (s := (univ : Finset (Fin 16)))
    (fun i _ => sum_le_sum (s := (univ : Finset (Fin 15))) fun p _ => hterm i p)
  have hsum : (∑ i, ∑ p, D.weight i p * (trial * f p)) = trial * P.mean f := by
    rw [hP, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    exact sum_congr rfl (fun p _ => mul_left_comm _ _ _)
  have hdef : (∑ i, ∑ p, D.weight i p * max 0 (trial-rate i)) = rateDeficit rate trial := by
    unfold rateDeficit
    simp only [← sum_mul, D.bin_mass]
    rw [← mul_sum]
    ring
  simp only [sum_sub_distrib] at hs
  rwa [hsum,hdef] at hs

/-- Each trial is arbitrary. A search procedure can select trials without
supplying any proof of optimality. -/
theorem BinnedDates.singletonAffine_lower {P : Profile} (D : BinnedDates P)
    (rate : Fin 16 → ℝ) (trial : Fin 4 → ℝ) :
    P.mean (singletonAffine rate trial) ≤ singletonPremium D rate := by
  have h (j : Fin 4) := D.affine_subset_lower rate (trial j) (singletonLevel j)
    (fun p => by unfold singletonLevel; split_ifs <;> norm_num)
  unfold singletonAffine singletonPremium
  rw [P.mean_mul, P.mean_sum]
  simp only [P.mean_sub, P.mean_mul, P.mean_const]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.exp_pos _).le _)
  calc
    _ ≤ ∑ j : Fin 4, ∑ i : Fin 16, ∑ p : Fin 15,
        D.weight i p * (rate i * singletonLevel j p) := sum_le_sum (fun j _ => h j)
    _ = ∑ i : Fin 16, ∑ p : Fin 15, D.weight i p * rate i * singletonCount p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      simp_rw [← mul_assoc]
      rw [← mul_sum, singletonLevel_sum]

private def truncLength (a b x : ℝ) : ℝ := min b (max a x) - a

/-- Lebesgue length of the intersection of two intervals. -/
def intersectLength (a b l h : ℝ) : ℝ := max 0 (min b h - max a l)

private theorem intersectLength_eq {a b l h : ℝ} (hab : a ≤ b) (hlh : l ≤ h) :
    intersectLength a b l h = truncLength a b h - truncLength a b l := by
  unfold intersectLength truncLength
  rcases le_total h a with hha | hah
  · simp only [max_eq_left (hlh.trans hha), max_eq_left hha, min_eq_right hab,
      max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans hha))]
    ring
  · rw [max_eq_right hah]
    rcases le_total b l with hbl | hlb
    · rw [min_eq_left (hbl.trans hlh), min_eq_left (hbl.trans (le_max_right _ _)),
        max_eq_left (sub_nonpos.mpr (hbl.trans (le_max_right _ _)))]
      ring
    · rw [min_eq_right (max_le hab hlb)]
      have hm : max a l ≤ min b h := le_min (max_le hab hlb) (max_le hah hlh)
      rw [max_eq_right (sub_nonneg.mpr hm)]
      ring

private theorem sum_intersectLength {k : ℕ} (hk : 0 < k) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∑ i : Fin k, intersectLength a b (i.val / (k : ℝ)) ((i.val + 1) / (k : ℝ))) =
      b-a := by
  have h (i : ℕ) : (i:ℝ)/(k:ℝ) ≤ ((i:ℝ)+1)/(k:ℝ) :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  have hk' : (k : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ i : Fin k, (truncLength a b (↑(i.val+1)/(k:ℝ)) -
        truncLength a b (i.val/(k:ℝ))) := by
      apply sum_congr rfl
      intro i _
      push_cast
      exact intersectLength_eq hab (h i.val)
    _ = truncLength a b (k/(k:ℝ)) - truncLength a b (0/(k:ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i =>
        truncLength a b (↑(i+1)/(k:ℝ)) - truncLength a b (i/(k:ℝ)))]
      simpa only [Nat.cast_zero] using sum_range_sub (fun i : ℕ => truncLength a b (i/(k:ℝ))) k
    _ = b-a := by
      rw [div_self hk', zero_div]
      simp only [truncLength, max_eq_right (hab.trans hb), max_eq_left ha, min_eq_left hb,
        min_eq_right hab, sub_self, sub_zero]

private theorem intersectLength_comm (a b l h : ℝ) :
    intersectLength a b l h = intersectLength l h a b := by
  unfold intersectLength
  rw [min_comm b h, max_comm a l]

def stageBinWeight {k : ℕ} (i : Fin 16) (s : Fin k) : ℝ :=
  intersectLength (i.val / 16) ((i.val + 1) / 16) (s.val / (k:ℝ)) ((s.val + 1) / (k:ℝ))

theorem stageBinWeight_nonneg {k : ℕ} (i : Fin 16) (s : Fin k) : 0 ≤ stageBinWeight i s :=
  le_max_left _ _

private theorem sum_stageBinWeight_row {k : ℕ} (hk : 0 < k) (i : Fin 16) :
    (∑ s : Fin k, stageBinWeight i s) = 1/16 := by
  have hival : (i.val:ℝ)+1 ≤ 16 := by exact_mod_cast (show i.val+1 ≤ 16 by omega)
  unfold stageBinWeight
  rw [sum_intersectLength hk (by positivity) (by linarith) (by linarith only [hival])]
  ring

theorem sum_stageBinWeight_col {k : ℕ} (s : Fin k) :
    (∑ i : Fin 16, stageBinWeight i s) = 1/(k:ℝ) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt s.isLt)
  have hs : (s.val:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt s.isLt)
  unfold stageBinWeight
  simp_rw [intersectLength_comm (a := (_ : ℝ) / 16)]
  have h := sum_intersectLength (by decide : 0 < (16:ℕ)) (by positivity : 0 ≤ (s.val:ℝ)/k)
    (div_le_div_of_nonneg_right (by linarith : (s.val:ℝ) ≤ s.val + 1) hk.le) ((div_le_one hk).mpr hs)
  simpa only [Nat.cast_ofNat, add_div, add_sub_cancel_left] using h

/-- Use the exact length of intersection when a stage crosses a bin boundary. -/
def empiricalBinnedDates {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q) :
    BinnedDates (empiricalProfile hk W) where
  weight i p := ∑ s ∈ univ.filter (fun s : Fin k => fourPartitionAt W s = p), stageBinWeight i s
  nonneg i p := sum_nonneg (fun s _ => stageBinWeight_nonneg i s)
  bin_mass i := by
    simp only [sum_filter]
    rw [sum_comm]
    simpa using sum_stageBinWeight_row hk i
  partition_mass p := by
    unfold empiricalProfile fourPartitionFrequency
    simp only [sum_filter]
    rw [sum_comm]
    have h (s : Fin k) : (∑ i : Fin 16, if fourPartitionAt W s = p then stageBinWeight i s else 0) =
        if fourPartitionAt W s = p then 1/(k:ℝ) else 0 := by
      by_cases hs : fourPartitionAt W s = p <;> simp [hs, sum_stageBinWeight_col]
    simp only [h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]

end
end SubadditiveProphet.Refined
