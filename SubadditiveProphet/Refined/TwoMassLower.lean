import SubadditiveProphet.Refined.TwoPieces

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset CommonPartition
open SubadditiveProphet.Schedule (w)
open Construction (sliceMass pairCoincidenceCount prefixOneRivalCount)

variable {k q : ℕ}

private theorem survival_prefix_gain (hk : 1 < k) (m : ℕ) :
    (w k)^m * (1 + (m:ℚ)/k) ≤ 1 := by
  have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hw := (SubadditiveProphet.Schedule.w_pos hk).le
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hstep : w k*(1+((m+1:ℕ):ℚ)/k) ≤ 1+(m:ℚ)/k := by
      unfold w
      push_cast
      have hpos : 0 ≤ ((m:ℚ)+1)/(k:ℚ)^2 := by positivity
      linarith only [hpos, show (1+(m:ℚ)/k)-(1-1/(k:ℚ))*(1+((m:ℚ)+1)/k) =
        ((m:ℚ)+1)/(k:ℚ)^2 by ring]
    exact (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hstep (pow_nonneg hw _)).trans ih)

def priorOverlap (own rival : Construction.Path k q) (i : Fin k) : ℕ :=
  pairCoincidenceCount own rival (Iio i)

theorem nominalMass_prefix_lower (hk : 1 < k) (own rival : Construction.Path k q) (i : Fin k) :
    SubadditiveProphet.Schedule.a i*(1+(priorOverlap own rival i:ℚ)/k) ≤
      (w k)^(prefixOneRivalCount own rival i) := by
  let n := priorOverlap own rival i
  have hn : n ≤ i.val := by
    unfold n priorOverlap pairCoincidenceCount
    exact (card_filter_le _ _).trans_eq (Fin.card_Iio i)
  have h := mul_le_mul_of_nonneg_left (survival_prefix_gain hk n)
    (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le (prefixOneRivalCount own rival i))
  rw [← mul_assoc,← pow_add,
    show prefixOneRivalCount own rival i+n=k+i.val by
      rw [Construction.prefixOneRivalCount_eq]
      exact Nat.sub_add_cancel (hn.trans (Nat.le_add_left _ _)),
    pow_add, ← SubadditiveProphet.Schedule.r, ← SubadditiveProphet.Schedule.u, mul_one] at h
  exact h

private theorem a_le_one (hk : 1 < k) (i : Fin k) : SubadditiveProphet.Schedule.a i ≤ 1 := by
  have hr : SubadditiveProphet.Schedule.r k ≤ 1 := by
    unfold SubadditiveProphet.Schedule.r
    exact pow_le_one₀ (SubadditiveProphet.Schedule.w_pos hk).le
      (SubadditiveProphet.Schedule.w_lt_one (by omega : 0 < k)).le
  exact (SubadditiveProphet.Schedule.a_le_r hk i).trans hr

private theorem early_enlargement_bound {a p clean legal nominal mass inv : ℚ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hp : 0 ≤ p) (hl : 0 ≤ legal) (hi : 0 ≤ inv)
    (hclean : clean ≤ legal+inv) (hprefix : a*(1+p) ≤ nominal)
    (hMass : nominal*(1+legal)-9*inv ≤ mass) :
    a*(1+clean+p)-10*inv ≤ mass := by
  have haN : a ≤ nominal := (le_mul_of_one_le_right ha.1 (by linarith only [hp])).trans hprefix
  have h1 := mul_le_mul_of_nonneg_right haN hl
  have h2 := mul_le_mul_of_nonneg_left hclean ha.1
  have h3 := mul_le_mul_of_nonneg_right ha.2 hi
  nlinarith only [hMass,hprefix,h1,h2,h3]

set_option maxHeartbeats 1000000 in
/-- The nonshared early piece gains the prior shared miss factor and all
clean early sole-hit dates, with one extra comparison error to remove a
possible rival test in the currently fixed column. -/

theorem finiteEarly_baseline_mass_lower (hk : 1 < k) (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i ≠ twoPaths R j i) (hi : Schedule.early i) :
    let W := twoPaths R
    SubadditiveProphet.Schedule.a i * (1 + ((cleanEarlyDates W).card:ℚ)/k +
      (priorOverlap (W j) (W j.rev) i:ℚ)/k) - 10/(k:ℚ) ≤
      sliceMass i (W j i) ((baselinePieces R S j).piece i) := by
  let W := twoPaths R
  let a := SubadditiveProphet.Schedule.a i
  let n := priorOverlap (W j) (W j.rev) i
  let J := legalEarlyDates W j i
  let d : ℚ := (cleanEarlyDates W).card
  let z := (w k)^(prefixOneRivalCount (W j) (W j.rev) i)
  have hk0 : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlegal := baseline_early_mass hk R S j i hcol hi
  change z*(1+(J.card:ℚ)/k) - 9/(k:ℚ) ≤ _ at hlegal
  have hcard : d ≤ (J.card:ℚ)+1 := by
    dsimp [d,J]
    exact_mod_cast cleanEarlyDates_card_le_legal W j i
  have ha0 : 0 ≤ a := by
    change 0 ≤ w k^k * w k^i.val
    exact mul_nonneg (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _) (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
  have ha1 : a ≤ 1 := a_le_one hk i
  have hz : a*(1+(n:ℚ)/k) ≤ z := nominalMass_prefix_lower hk (W j) (W j.rev) i
  have hc : d/(k:ℚ) ≤ (J.card:ℚ)/k+1/k := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard hk0.le
  have hbase : z*(1+(J.card:ℚ)/k)-9*(1/(k:ℚ)) ≤
      sliceMass i (W j i) ((baselinePieces R S j).piece i) := by
    convert hlegal using 1
    ring
  have := early_enlargement_bound ⟨ha0,ha1⟩ (by positivity : 0 ≤ (n:ℚ)/k)
    (by positivity : 0 ≤ (J.card:ℚ)/k) (by positivity : 0 ≤ (1:ℚ)/k) hc hz hbase
  change a*(1+d/(k:ℚ)+(n:ℚ)/k)-10/(k:ℚ) ≤ _
  convert this using 1
  ring

theorem finiteLate_baseline_mass_lower (hk : 1 < k) (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i ≠ twoPaths R j i) (hi : ¬Schedule.early i) :
    let W := twoPaths R
    SubadditiveProphet.Schedule.a i * (1 +
      (priorOverlap (W j) (W j.rev) i:ℚ)/k) - 12/(k:ℚ) ≤
      sliceMass i (W j i) ((baselinePieces R S j).piece i) := by
  have hMass := (abs_le.mp (baseline_late_mass R S j i hcol hi)).1
  have hPrefix := nominalMass_prefix_lower hk (twoPaths R j) (twoPaths R j.rev) i
  linarith only [hMass,hPrefix]

theorem finiteShared_baseline_mass_lower (hk : 1 < k) (R : Fin 2 → RegularRecord k q)
    (S : Finset (Fin k)) (j : Fin 2) (i : Fin k)
    (hcol : twoPaths R j.rev i = twoPaths R j i) (hi : i ∈ S) :
    let W := twoPaths R
    SubadditiveProphet.Schedule.a i * (1+ (priorOverlap (W j) (W j.rev) i:ℚ)/k) - 12/(k:ℚ) ≤
      sliceMass i (W j i) ((baselinePieces R S j).piece i) := by
  have hMass := (abs_le.mp (baseline_shared_mass R S j i hcol hi)).1
  have hPrefix := nominalMass_prefix_lower hk (twoPaths R j) (twoPaths R j.rev) i
  let m := prefixOneRivalCount (twoPaths R j) (twoPaths R j.rev) i
  have hpow : w k^m ≤ w k^(m-1) :=
    pow_le_pow_of_le_one (SubadditiveProphet.Schedule.w_pos hk).le
      (SubadditiveProphet.Schedule.w_lt_one (by omega : 0 < k)).le (Nat.sub_le _ _)
  linarith only [hMass,hPrefix,hpow]

end SubadditiveProphet.Refined.TwoBaseline
