import SubadditiveProphet.Budgets.TwoRecords
import SubadditiveProphet.Construction.PrefixRebate

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset CommonPartition Construction
noncomputable section

private theorem oldStageFormula {a c Y v : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hv : a ≤ v) (hcap : v ≤ (1+c)*a) :
    SliceProduct.rebateAt a c (a^2*c*Y) 0 v = a^2*(2-a)+a^2*c*Y+a*(1+Y)*(v-a) := by
  have hgap : (1+c)*a-a ≠ 0 := by nlinarith only [mul_pos hc ha]
  rcases eq_or_lt_of_le hv with rfl | hlt
  · simp [SliceProduct.rebateAt,SliceProduct.small,ha.ne']
  · simp only [SliceProduct.rebateAt,SliceProduct.small,SliceProduct.middle,SliceProduct.large,
      add_zero,mul_one,mul_zero,if_neg hlt.not_ge,if_pos hcap]
    field_simp [hgap,ha.ne',hc.ne']
    ring

/-- Finite local gain from the asynchronous one-rival addition. A lower
approximation to the realized mass costs at most the stage discount times
its error. The baseline is the original, unboosted linear chord. -/
theorem asynchronous_rebate_lower {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (i : Fin k) (col : Column k q) (B : Finset (Good k q)) (hB : B ⊆ slice col i)
    {v w ε : ℚ} (hv : Schedule.a i ≤ v) (hw : 0 ≤ w) (hw' : w ≤ Schedule.vertexFraction i)
    (hc : v*(1+w) ≤ Schedule.A i) (hε : 0 ≤ ε) (hm : v*(1+w)-ε ≤ sliceMass i col B) :
    let gain := (Schedule.A i:ℝ)*(v:ℝ)*(w:ℝ) -
      (Schedule.a i:ℝ)*((Schedule.normalizedBump i:ℝ)+(Schedule.c k:ℝ)*(Schedule.vertexFraction i:ℝ))*
        ((v:ℝ)-(Schedule.a i:ℝ))
    (Schedule.z i:ℝ)+(Schedule.j i:ℝ)+(Schedule.oldRebateSlope i:ℝ)*((v:ℝ)-(Schedule.a i:ℝ)) +
      (Schedule.lam i:ℝ)*gain-(Schedule.lam i:ℝ)*(ε:ℝ) ≤ (effectiveInventoryRebate i col B:ℝ) := by
  dsimp only
  let a := (Schedule.a i:ℝ)
  let C := (Schedule.c k:ℝ)
  let Y := (Schedule.normalizedBump i:ℝ)
  let p := (Schedule.vertexFraction i:ℝ)
  let L := (Schedule.lam i:ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Schedule.a_pos hk i
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Schedule.c_pos hk
  have hL : 0 < L := by dsimp [L]; exact_mod_cast Schedule.lam_pos hk i
  obtain ⟨hY,hY'⟩ := Schedule.normalizedBump_bounds hk hr hT i
  have hCC := Schedule.c_pos hk
  have hYlt : Schedule.normalizedBump i < Schedule.c k := by linarith
  obtain ⟨_,hpY,_⟩ := Schedule.vertexFraction_bounds hk i hY hYlt.le
  have hpC : p < C := hpY.trans_lt (show Y < C by dsimp [Y,C]; exact_mod_cast hYlt)
  have hvR : a ≤ (v:ℝ) := by dsimp [a]; exact_mod_cast hv
  have hwR : 0 ≤ (w:ℝ) := by exact_mod_cast hw
  have hwR' : (w:ℝ) ≤ p := by dsimp [p]; exact_mod_cast hw'
  have hcap : (v:ℝ)*(1+(w:ℝ)) ≤ (1+C)*a := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast [Schedule.A] at h
    exact h
  have hA : (Schedule.A i:ℝ) = (1+C)*a := by simp [Schedule.A,C,a]
  have hvCap : (v:ℝ) ≤ (1+C)*a :=
    (le_mul_of_one_le_right (ha.le.trans hvR) (by linarith)).trans hcap
  have hGain := local_added_rebate_gain ha hC hpY hpC hvR hwR hwR' hcap
  have hNew := Schedule.cast_rebate_normalized hk i (v*(1+w)) hpC
  push_cast at hNew
  rw [Schedule.cast_bump_mul hk i] at hNew
  change (Schedule.rebate i (v*(1+w)):ℝ)/L =
    SliceProduct.rebateAt a C (a^2*C*Y) p ((v:ℝ)*(1+(w:ℝ))) at hNew
  rw [← hNew,oldStageFormula ha hC hvR hvCap] at hGain
  have hwBound := mul_le_mul_of_nonneg_left hGain hL.le
  have hSmall : (Schedule.z i:ℝ)+(Schedule.j i:ℝ) = L*(a^2*(2-a)+a^2*C*Y) := by
    have hj := Schedule.cast_bump_mul hk i
    change (Schedule.j i:ℝ)/L = a^2*C*Y at hj
    have hj' := (div_eq_iff hL.ne').mp hj
    simp only [Schedule.z,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_ofNat]
    change L*a^2*(2-a)+(Schedule.j i:ℝ) = _
    rw [hj']
    ring
  have hSlope : (Schedule.oldRebateSlope i:ℝ) = L*a*(1+Y) := by
    simp [Schedule.oldRebateSlope,a,Y,L]
  have hErr := (Rat.cast_le (K := ℝ)).mpr (Schedule.rebate_lower_after_mass_error hk hr hT i hε hm)
  push_cast at hErr
  rw [effectiveInventoryRebate_eq_schedule hk hr hT i col B hB]
  rw [hA,hSmall,hSlope]
  have he : L*((Schedule.rebate i (v*(1+w)):ℝ)/L) = (Schedule.rebate i (v*(1+w)):ℝ) :=
    mul_div_cancel₀ _ hL.ne'
  linarith only [hwBound,hErr,he,
    show L*((Schedule.rebate i (v*(1+w)):ℝ)/L-(a^2*(2-a)+a^2*C*Y+a*(1+Y)*((v:ℝ)-a))) =
      L*((Schedule.rebate i (v*(1+w)):ℝ)/L)-L*(a^2*(2-a)+a^2*C*Y)-L*a*(1+Y)*((v:ℝ)-a) by ring]

end
end SubadditiveProphet.Budgets.TwoRecords
