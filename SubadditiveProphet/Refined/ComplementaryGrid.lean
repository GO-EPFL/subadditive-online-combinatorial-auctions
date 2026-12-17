import SubadditiveProphet.Refined.SliceSum

namespace SubadditiveProphet.Refined
open Finset Filter Topology
open SubadditiveProphet.Schedule (w u)
noncomputable section

private def earlyDates (k : ℕ) : Finset (Fin k) := univ.filter Schedule.early

private theorem earlyDates_eq (k : ℕ) : earlyDates k = univ.map
    (Fin.castLEEmb (show Schedule.earlyCount k ≤ k by unfold Schedule.earlyCount; omega)) := by
  ext i
  simp only [earlyDates,mem_filter,mem_univ,true_and,Finset.mem_map,Schedule.early]
  constructor
  · intro h
    exact ⟨⟨i.val,by unfold Schedule.earlyCount; omega⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    have hj := j.isLt
    change 16*(j.val+1) ≤ 5*k
    unfold Schedule.earlyCount at hj
    omega

theorem card_earlyDates (k : ℕ) : (univ.filter (Schedule.early : Fin k → Prop)).card = Schedule.earlyCount k := by
  change (earlyDates k).card = _
  rw [earlyDates_eq,card_map,card_univ,Fintype.card_fin]

def averageEarlyBreakpoint (k : ℕ) : ℚ := ∑ i ∈ earlyDates k, Schedule.breakpoint i/(k:ℚ)

def averageLateBreakpoint (k : ℕ) : ℚ := ∑ i ∈ univ \ earlyDates k, Schedule.breakpoint i/(k:ℚ)

theorem averageEarlyBreakpoint_sum (k : ℕ) :
    averageEarlyBreakpoint k = ∑ i ∈ (univ : Finset (Fin k)).filter Schedule.early, Schedule.breakpoint i/(k:ℚ) := rfl

theorem averageLateBreakpoint_sum (k : ℕ) :
    averageLateBreakpoint k = ∑ i ∈ (univ : Finset (Fin k)) \ univ.filter Schedule.early, Schedule.breakpoint i/(k:ℚ) := rfl

theorem averageEarlyBreakpoint_eq (k : ℕ) :
    averageEarlyBreakpoint k = (21/16:ℚ)*SubadditiveProphet.Schedule.r k*(1-Schedule.earlyProduct k) := by
  have h (i : Fin k) (hi : i ∈ earlyDates k) : Schedule.breakpoint i = (21/16:ℚ)*SubadditiveProphet.Schedule.r k*u i := by
    have he := (mem_filter.mp hi).2
    rw [Schedule.breakpoint,if_pos he,SubadditiveProphet.Schedule.a]
    ring
  calc
    _ = ∑ i ∈ earlyDates k, (21/16:ℚ)*SubadditiveProphet.Schedule.r k*(u i/k) := by
      apply sum_congr rfl
      intro i hi
      rw [h i hi,mul_div_assoc]
    _ = (21/16:ℚ)*SubadditiveProphet.Schedule.r k*(1-Schedule.earlyProduct k) := by
      rw [← mul_sum,earlyDates_eq,sum_map]
      simp only [u,Fin.castLEEmb_apply,Fin.val_castLE]
      rw [Fin.sum_univ_eq_sum_range (f := fun j => (w k)^j/(k:ℚ)),← sum_div]
      have hg := geom_sum_mul_neg (w k) (Schedule.earlyCount k)
      rw [show 1-w k=1/(k:ℚ) by unfold w; ring] at hg
      have hh : (∑ j ∈ range (Schedule.earlyCount k), (w k)^j)/(k:ℚ) =
          1-Schedule.earlyProduct k := by
        simpa [Schedule.earlyProduct,div_eq_mul_inv] using hg
      rw [hh]

theorem averageLateBreakpoint_eq (k : ℕ) :
    averageLateBreakpoint k = SubadditiveProphet.Schedule.r k*(Schedule.earlyProduct k-SubadditiveProphet.Schedule.r k) := by
  unfold averageLateBreakpoint
  have h (i : Fin k) (hi : i ∈ univ \ earlyDates k) : Schedule.breakpoint i = SubadditiveProphet.Schedule.r k*u i := by
    have hn : ¬Schedule.early i := fun he => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    rw [Schedule.breakpoint,if_neg hn,SubadditiveProphet.Schedule.a,mul_one]
  calc
    _ = ∑ i ∈ univ \ earlyDates k, SubadditiveProphet.Schedule.r k*(u i/k) := by
      apply sum_congr rfl
      intro i hi
      rw [h i hi,mul_div_assoc]
    _ = _ := by
      rw [← mul_sum]
      have hFull := SubadditiveProphet.Schedule.average_u k
      rw [sum_div] at hFull
      have hEarly : (∑ i ∈ earlyDates k, u i/(k:ℚ)) = 1-Schedule.earlyProduct k := by
        rw [earlyDates_eq,sum_map]
        simp only [u,Fin.castLEEmb_apply,Fin.val_castLE]
        rw [Fin.sum_univ_eq_sum_range (f := fun j => (w k)^j/(k:ℚ)),← sum_div]
        have hg := geom_sum_mul_neg (w k) (Schedule.earlyCount k)
        rw [show 1-w k=1/(k:ℚ) by unfold w; ring] at hg
        simpa [Schedule.earlyProduct,div_eq_mul_inv] using hg
      have hSplit := sum_sdiff (f := fun i : Fin k => u i/(k:ℚ)) (subset_univ (earlyDates k))
      congr 1
      unfold SubadditiveProphet.Schedule.c at hFull
      linarith only [hFull,hEarly,hSplit]

theorem averageEarlyBreakpoint_tendsto :
    Tendsto (fun k : ℕ => (averageEarlyBreakpoint k:ℝ)) atTop (𝓝 earlyMassIntegral) := by
  simp_rw [averageEarlyBreakpoint_eq,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  have he : earlyFactor = ((21/16:ℚ):ℝ) := by norm_num [earlyFactor,window]
  rw [earlyMassIntegral,he]
  exact (SubadditiveProphet.Schedule.tendsto_r.const_mul ((21/16:ℚ):ℝ)).mul
    (Schedule.earlyProduct_tendsto.const_sub (1:ℝ))

theorem averageLateBreakpoint_tendsto :
    Tendsto (fun k : ℕ => (averageLateBreakpoint k:ℝ)) atTop (𝓝 lateMassIntegral) := by
  simp_rw [averageLateBreakpoint_eq,Rat.cast_mul,Rat.cast_sub]
  exact SubadditiveProphet.Schedule.tendsto_r.mul (Schedule.earlyProduct_tendsto.sub SubadditiveProphet.Schedule.tendsto_r)

/-- Removing a set of dates lowers the allowed pair mass by at most the
loss from each coordinate. -/
theorem outside_square_weight_loss {e l e' l' : ℝ} (he : 0 ≤ e' ∧ e' ≤ e) (hl : 0 ≤ l' ∧ l' ≤ l) :
    l^2+2*e*l-(l'^2+2*e'*l') ≤ 2*(e+l)*((e-e')+(l-l')) := by
  have h₀ := sq_nonneg (l-l')
  have h₁ := mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr hl.2)
  have h₂ := mul_nonneg (he.1.trans he.2) (sub_nonneg.mpr he.2)
  nlinarith only [h₀,h₁,h₂]

end
end SubadditiveProphet.Refined
