import SubadditiveProphet.Budgets.AffineBounds
import SubadditiveProphet.Budgets.Interval
import SubadditiveProphet.Construction.OverlapPartitions

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Interval
noncomputable section

structure Profile where
  weight : Fin 15 → ℝ
  nonneg : ∀ p, 0 ≤ weight p
  total : ∑ p, weight p = 1

def Profile.mean (P : Profile) (f : Fin 15 → ℝ) : ℝ := ∑ p, P.weight p * f p

theorem Profile.mean_const (P : Profile) (z : ℝ) : P.mean (fun _ => z) = z := by
  rw [Profile.mean, ← sum_mul, P.total, one_mul]

theorem Profile.mean_add (P : Profile) (f g : Fin 15 → ℝ) :
    P.mean (fun x => f x+g x) = P.mean f+P.mean g := by
  simp only [Profile.mean,mul_add,sum_add_distrib]

theorem Profile.mean_sub (P : Profile) (f g : Fin 15 → ℝ) :
    P.mean (fun x => f x-g x) = P.mean f-P.mean g := by
  simp only [Profile.mean,mul_sub,sum_sub_distrib]

theorem Profile.mean_mul (P : Profile) (f : Fin 15 → ℝ) (a : ℝ) :
    P.mean (fun x => a*f x) = a*P.mean f := by
  unfold Profile.mean
  rw [mul_sum]
  exact sum_congr rfl (fun p _ => by ring)

theorem Profile.mean_sum (P : Profile) {ι : Type} [Fintype ι] (f : ι → Fin 15 → ℝ) :
    P.mean (fun x => ∑ i, f i x) = ∑ i, P.mean (f i) := by
  unfold Profile.mean
  simp only [mul_sum]
  exact sum_comm

theorem Profile.mean_mono (P : Profile) {f g : Fin 15 → ℝ} (h : ∀ x, f x ≤ g x) :
    P.mean f ≤ P.mean g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

def Profile.duplicateRate (P : Profile) (j : Fin 11) : ℝ := P.mean (fun p => fourFeature j p)

def Profile.unanimous (P : Profile) : ℝ := P.mean (fun p => fourUnanimous p)

def Profile.missProbability (P : Profile) (j : Fin 11) : ℝ :=
  Real.exp (P.duplicateRate j - (fourSubsets j).card)

def Profile.allHit (P : Profile) : ℝ :=
  1 - 4*r + ∑ j, (-1:ℝ)^((fourSubsets j).card) * P.missProbability j

def Profile.nearHit (P : Profile) : ℝ :=
  1 + ∑ j, (-1:ℝ)^((fourSubsets j).card) * (1-((fourSubsets j).card:ℝ)) * P.missProbability j

theorem Profile.duplicateRate_bounds (P : Profile) (j : Fin 11) :
    0 ≤ P.duplicateRate j ∧ P.duplicateRate j ≤ ((fourSubsets j).card-1 : ℕ) := by
  constructor
  · unfold Profile.duplicateRate
    rw [← P.mean_const 0]
    exact P.mean_mono fun _ => Nat.cast_nonneg _
  · unfold Profile.duplicateRate
    rw [← P.mean_const (((fourSubsets j).card-1 : ℕ):ℝ)]
    exact P.mean_mono (fun x => by exact_mod_cast fourFeature_le j x)

/-- A vector of tangent coefficients lower-bounds its overlap exponential
throughout the simplex. -/
theorem Profile.tangent_mean (P : Profile) (f : Fin 15 → ℝ) (s t : ℝ) :
    P.mean (fun p => Real.exp (t-s)*(1+f p-t)) ≤ Real.exp (P.mean f-s) := by
  rw [P.mean_mul]
  have h : P.mean (fun p => 1+f p-t) = 1+P.mean f-t := by
    rw [P.mean_sub,P.mean_add,P.mean_const,P.mean_const]
  rw [h]
  convert exp_tangent (t-s) (P.mean f-s) using 1
  ring

/-- A chord vector upper-bounds the overlap exponential on a box. -/
theorem Profile.chord_mean (P : Profile) (f : Fin 15 → ℝ) (s : ℝ) {lo hi : ℝ}
    (hl : lo ≤ P.mean f) (hh : P.mean f ≤ hi) (hgap : lo < hi) :
    Real.exp (P.mean f-s) ≤
      P.mean (fun p => Real.exp (lo-s)+(Real.exp (hi-s)-Real.exp (lo-s))/(hi-lo)*(f p-lo)) := by
  have h := exp_chord (sub_le_sub_right hl s) (sub_le_sub_right hh s) (sub_lt_sub_right hgap s)
  rw [P.mean_add,P.mean_mul,P.mean_sub,P.mean_const,P.mean_const]
  convert h using 1
  ring

theorem Profile.prefix_tangent_mean (P : Profile) (f : Fin 15 → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hf : 0 ≤ P.mean f) : rebatePrefix (P.mean f) ≤
      P.mean (fun p => rebatePrefix a+rebateDensity a*(f p-a)) := by
  rw [P.mean_add,P.mean_mul,P.mean_sub,P.mean_const,P.mean_const]
  exact rebatePrefix_tangent ha hf

end
end SubadditiveProphet.Budgets.FourRecords
