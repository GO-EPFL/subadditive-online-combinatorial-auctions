import SubadditiveProphet.Refined.TwoProbabilityLimits
import SubadditiveProphet.Refined.TwoClock

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset

noncomputable section

variable {k q : ℕ}

def lateSharedDates (W : Fin 2 → Construction.Path k q) : Finset (Fin k) :=
  (synchronousDates W).filter (fun i => ¬Schedule.early i)

def earlyOverlap (W : Fin 2 → Construction.Path k q) : ℝ := ((earlySharedDates W).card:ℝ)/k

def lateOverlap (W : Fin 2 → Construction.Path k q) : ℝ := ((lateSharedDates W).card:ℝ)/k

theorem overlap_split (W : Fin 2 → Construction.Path k q) :
    earlyOverlap W + lateOverlap W = overlapFraction W := by
  have h := card_filter_add_card_filter_not (s := synchronousDates W) Schedule.early
  unfold earlyOverlap lateOverlap overlapFraction
  change _ = ((synchronousDates W).card:ℝ)/k
  rw [← add_div, ← Nat.cast_add]
  exact congrArg (fun v : ℕ => (v:ℝ)/k) h

theorem overlap_domain (hk : 0 < k) (hK : 16 ∣ k) (W : Fin 2 → Construction.Path k q) :
    (0 ≤ earlyOverlap W ∧ earlyOverlap W ≤ 5/16) ∧
      (0 ≤ lateOverlap W ∧ lateOverlap W ≤ 11/16) := by
  have he := (Rat.cast_le (K := ℝ)).mpr (show ((earlySharedDates W).card:ℚ)/k ≤ 5/16 by
    have hh := cleanEarly_budget_exact hk hK W
    linarith only [hh,show 0 ≤ ((cleanEarlyDates W).card:ℚ)/k by positivity])
  push_cast at he
  have hz : (lateSharedDates W).card ≤ k-(earlyDates k).card := by
    have hs : lateSharedDates W ⊆ univ \ earlyDates k := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, fun hi' => (mem_filter.mp hi).2 ((mem_filter.mp hi').2)⟩
    exact (card_le_card hs).trans_eq (by simp [card_sdiff_of_subset (subset_univ (earlyDates k))])
  have hDates : ((earlyDates k).card:ℝ) / k = 5/16 := by
    obtain ⟨a,rfl⟩ := hK
    rw [earlyDates_card, show 5*(16*a)/16 = 5*a by omega]
    push_cast
    have ha : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    field_simp
  have hK' : (0:ℝ) < k := by exact_mod_cast hk
  have hD : ((earlyDates k).card:ℝ) = (5/16:ℝ)*k := (div_eq_iff hK'.ne').mp hDates
  refine ⟨⟨by unfold earlyOverlap; positivity,he⟩,⟨by unfold lateOverlap; positivity,?_⟩⟩
  unfold lateOverlap
  apply (div_le_iff₀ hK').mpr
  have hle : (earlyDates k).card ≤ k := by simpa using card_le_univ (earlyDates k)
  have hZ : ((lateSharedDates W).card:ℝ) ≤ (k:ℝ)-((earlyDates k).card:ℝ) := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hz
  linarith only [hZ,hD]

theorem overlap_le_one (W : Fin 2 → Construction.Path k q) : overlapFraction W ≤ 1 := by
  unfold overlapFraction
  by_cases h : k=0
  · simp [h]
  apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
  exact_mod_cast (show (synchronousDates W).card ≤ k by simpa using card_le_univ (synchronousDates W))

theorem asynchronousPrice_eq (hk : 0 < k) (hK : 16 ∣ k) (R : Fin 2 → RegularRecord k q) :
    (asynchronousPrice R : ℝ) = (window-earlyOverlap (twoPaths R))^2 *
      (SubadditiveProphet.Schedule.w k:ℝ)^(Construction.overlapTestCount univ (twoPaths R)-2) := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (cleanEarly_budget_exact hk hK (twoPaths R))
  push_cast at h
  have hh : ((cleanEarlyDates (twoPaths R)).card:ℝ)/k = window-earlyOverlap (twoPaths R) := by
    unfold window earlyOverlap
    linarith only [h]
  unfold asynchronousPrice
  push_cast
  rw [← hh]
  ring

end

end SubadditiveProphet.Refined.TwoBaseline
