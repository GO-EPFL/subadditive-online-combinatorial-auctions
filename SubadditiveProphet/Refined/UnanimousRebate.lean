import SubadditiveProphet.Refined.Rebates
import SubadditiveProphet.Refined.DateRank
import SubadditiveProphet.Construction.RivalMass

namespace SubadditiveProphet.Refined

open Finset CommonPartition
open Construction (sliceMass RealizesInventoryPiece pairCoincidenceCount)
open SubadditiveProphet.Schedule (w u lam a w_pos w_lt_one lam_mul_u_mul_w)

private theorem survival_mul_linear_le_one {k : ℕ} (hk : 1 < k) (n : ℕ) :
    (1+(n:ℚ)/k)*(w k)^n ≤ 1 := by
  have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (1+((n+1:ℕ):ℚ)/k)*w k ≤ 1+(n:ℚ)/k := by
      rw [Nat.cast_add,Nat.cast_one]
      have hEq : (1+((n:ℚ)+1)/k)*w k = 1+(n:ℚ)/k-((n:ℚ)+1)/k^2 := by
        unfold w
        field_simp
        ring
      rw [hEq]
      exact sub_le_self _ (by positivity)
    rw [pow_succ, show (1+((n+1:ℕ):ℚ)/k)*((w k)^n*w k) =
      ((1+((n+1:ℕ):ℚ)/k)*w k)*(w k)^n by ring]
    exact (mul_le_mul_of_nonneg_right hstep (pow_nonneg (w_pos hk).le _)).trans ih

/-- A shared prefix increases the nominal one-rival mass by at least
the linear prefix fraction. -/
theorem oneRival_mass_ge_of_overlap {k q : ℕ} (hk : 1 < k) (R : SalesRecord k q)
    (rival : Construction.Path k q) (i : Fin k) (hr : rival i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.one rival) B)
    {n : ℕ} (hn : n ≤ pairCoincidenceCount R.witness rival (Iio i)) :
    a i*(1+(n:ℚ)/k)-12/(k:ℚ) ≤ sliceMass i (R.witness i) B := by
  let d := pairCoincidenceCount R.witness rival (Iio i)
  have hd' : d ≤ i.val := by
    unfold d pairCoincidenceCount
    exact (card_filter_le ..).trans (by simp)
  have hA : a i = (w k)^(k+i.val) := by rw [SubadditiveProphet.Schedule.a,
    SubadditiveProphet.Schedule.r,u,← pow_add]
  have hab : a i*(1+(n:ℚ)/k) ≤ (w k)^(k+i.val-n) := by
    have hFact : a i = (w k)^(k+i.val-n)*(w k)^n := by
      rw [hA,← pow_add,Nat.sub_add_cancel (by omega)]
    rw [hFact]
    calc
      _ = (w k)^(k+i.val-n)*((1+(n:ℚ)/k)*(w k)^n) := by ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (survival_mul_linear_le_one hk n) (pow_nonneg (w_pos hk).le _)
  have hpow : (w k)^(k+i.val-n) ≤ (w k)^(k+i.val-d) :=
    pow_le_pow_of_le_one (w_pos hk).le (w_lt_one (by omega : 0 < k)).le (by omega)
  have hm := (abs_le.mp (Construction.oneRival_mass_approx R rival i hr B hB)).1
  linarith only [hab,hpow,hm]

def Schedule.overlapBasicRebate {k : ℕ} (i : Fin k) (n : ℕ) : ℚ :=
  Schedule.firstBasicRebate i + (13/20)*(lam i)*(a i)^2*(n:ℚ)/k

/-- A slot with an available rival earns the base rebate and a uniform
credit for the earlier shared tests. -/
theorem one_rival_overlap_rebate {k q : ℕ} (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (R : SalesRecord k q) (rival : Construction.Path k q) (i : Fin k) (hne : rival i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.one rival) B)
    {n : ℕ} (hn : n ≤ pairCoincidenceCount R.witness rival (Iio i)) :
    Schedule.overlapBasicRebate i n - 12/(k:ℚ) ≤ effectiveRebate i (R.witness i) B := by
  let r := SubadditiveProphet.Schedule.r k
  let a := a i
  let b := Schedule.breakpoint i
  let m : ℚ := B.card/(slice (R.witness i) i).card
  let l : ℚ := (n:ℚ)/k
  let δ : ℚ := 12/(k:ℚ)
  let μ := a*(1+(13/20)*l)
  have hMass : a*(1+l)-δ ≤ m := oneRival_mass_ge_of_overlap hk R rival i hne B hB hn
  have hBound : n ≤ i.val := hn.trans ((card_filter_le _ _).trans (by simp))
  have hl0 : 0 ≤ l := by dsimp [l]; positivity
  have hl1 : l ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (show n ≤ k by have := i.isLt; omega))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hA : 0 ≤ a := by
    have hw := (w_pos hk).le
    exact mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)
  have hb := Schedule.breakpoint_bounds hk hr i
  have ha := Schedule.a_le_breakpoint hk i
  have hNom : μ-δ ≤ m := by
    have hh := mul_nonneg hA hl0
    dsimp [μ]
    nlinarith only [hMass,hh]
  have hSurv : u i*(1+l) ≤ 1 := by
    have h := pow_le_pow_of_le_one (w_pos hk).le (w_lt_one (by omega : 0 < k)).le hBound
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left h (by linarith only [hl0])).trans (survival_mul_linear_le_one hk n)
  have hAprod : a*(1+l) ≤ 3/8 := by
    have hr₀ : 0 ≤ r := pow_nonneg (w_pos hk).le _
    change (r*u i)*(1+l) ≤ _
    rw [mul_assoc]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hSurv hr₀).trans (by simpa only [mul_one] using hr)
  have hRoom : 1-a ≥ (13/20)*l := by
    have hs := mul_nonneg hl0 (sub_nonneg.mpr hl1)
    have hi := mul_le_mul_of_nonneg_right hAprod (show 0 ≤ 1+l by linarith only [hl0])
    nlinarith only [hAprod,hs,hi,hl1]
  have hμ : μ ≤ b*(2-b) := by
    have h₁ := mul_le_mul_of_nonneg_left (show 1+(13/20)*l ≤ 2-a by linarith only [hRoom]) hA
    have h₂ : a*(2-a) ≤ b*(2-b) := by
      have h := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2-a-b by linarith only [ha,hb.2])
      nlinarith only [h]
    exact h₁.trans h₂
  let h := b*(2-b)
  let goal := h*a + a^2*(13/20)*l
  have hSpeed : a^2*(13/20)*l ≤ b*(μ-a) := by
    have h₁ := mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg hA (by norm_num : (0:ℚ) ≤ 13/20)) hl0)
    dsimp [μ]
    nlinarith only [h₁]
  have hh : 0 ≤ h ∧ h ≤ 1 := by
    refine ⟨mul_nonneg hb.1 (by linarith only [hb.2]),?_⟩
    dsimp [h]
    nlinarith only [sq_nonneg (1-b)]
  have hm₀ : 0 ≤ m := by dsimp [m]; positivity
  have hbase : h*a ≤ b^2*(1-b)+b*a := by
    dsimp [h]
    nlinarith only [mul_nonneg (mul_nonneg hb.1 (show 0 ≤ 1-b by linarith only [hb.2]))
      (sub_nonneg.mpr ha)]
  have hLin : goal - δ ≤ h*m := by
    have hs := mul_le_mul_of_nonneg_right (show a ≤ h from (le_trans ha (by
      dsimp [h]; nlinarith only [mul_nonneg hb.1 (show 0 ≤ 1-b by linarith only [hb.2])])))
      (mul_nonneg (mul_nonneg hA (by norm_num : (0:ℚ) ≤ 13/20)) hl0)
    have hh' := mul_le_mul_of_nonneg_left hNom hh.1
    have he := mul_le_of_le_one_left hδ hh.2
    dsimp [goal,μ] at *
    nlinarith only [hs,hh',he]
  have hMid : goal - δ ≤ b^2*(1-b)+b*m := by
    have hb' := mul_le_mul_of_nonneg_left hNom hb.1
    have he := mul_le_of_le_one_left hδ (show b ≤ 1 by linarith only [hb.2])
    dsimp [goal] at *
    nlinarith only [hbase,hSpeed,hb',he]
  have hEnd : goal - δ ≤ Schedule.plateau i := by
    have hb' := mul_le_mul_of_nonneg_left hμ hb.1
    unfold Schedule.plateau
    change _ ≤ b^2*(3-2*b)
    dsimp [goal]
    nlinarith only [hbase,hSpeed,hb',hδ]
  have hM : goal-δ ≤ min (Schedule.normalizedRebate i m) m :=
    le_min (le_min hLin (le_min hMid hEnd)) (hLin.trans (mul_le_of_le_one_left hm₀ hh.2))
  have hl := SubadditiveProphet.Schedule.lam_mem i
  have hScaled := mul_le_mul_of_nonneg_left hM hl.1
  have hE := mul_le_of_le_one_left hδ hl.2
  change lam i*(h*a) + (13/20)*lam i*a^2*(n:ℚ)/(k:ℚ) - δ ≤
    lam i*min (Schedule.normalizedRebate i m) m
  apply le_trans _ hScaled
  have hEq : lam i*(goal-δ) =
      lam i*(h*a)+(13/20)*lam i*a^2*(n:ℚ)/(k:ℚ)-lam i*δ := by
    unfold goal l
    ring
  rw [hEq]
  linarith only [hE]

end SubadditiveProphet.Refined
