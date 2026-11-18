import SubadditiveProphet.Budgets.TwoFiniteProfile

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Filter Topology
noncomputable section

def finiteBinWidth (k b : ℕ) : ℝ := (earlyBinSize k b:ℝ)/k

def finiteStepArea (k b : ℕ) : ℝ := finiteBinWidth k b * ∑ g : Fin b,(finiteBinP k b g:ℝ)

def finiteSelectorQuota (k b : ℕ) (g h : Fin b) : ℕ :=
  profileQuota (earlyBinSize k b) (finiteBinWidth k b) (fun x => (finiteBinP k b x:ℝ)) g h

def quotaRowMass (k b : ℕ) (g : Fin b) : ℝ :=
  (∑ h, (finiteSelectorQuota k b g h:ℝ))/(k:ℝ)

theorem finiteSelectorQuota_symm (k b : ℕ) (g h : Fin b) :
    finiteSelectorQuota k b g h = finiteSelectorQuota k b h g :=
  profileQuota_symm _ _ _ g h

theorem finiteStepArea_limit {b : ℕ} (hb : 0 < b) :
    Tendsto (fun k => finiteStepArea k b) atTop (𝓝 (lowerRectangles b T rowLength (fun _ => 1))) := by
  have hSum := tendsto_finsetSum (univ : Finset (Fin b)) (fun g _ => finiteBinP_tendsto hb g)
  have hw := earlyBinSize_tendsto hb
  have h := hw.mul hSum
  have hFormula :
      ((91/500:ℝ)/b)*(∑ g : Fin b, rowLength ((g.val:ℝ)*(T/(b:ℝ)))) =
        lowerRectangles b T rowLength (fun _ => 1) := by
    unfold lowerRectangles T
    simp only [mul_one]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun g : ℕ => rowLength ((g:ℝ)*((91/500:ℝ)/b))) b
  rw [hFormula] at h
  exact h

theorem finiteBinP_upper {k b : ℕ} (hk : 1 < k) (g : Fin b) :
    finiteBinP k b g ≤ finiteEarlyP k (Schedule.expT k) := by
  have h0 := Schedule.w_pos hk
  have h1 : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have hCount : g.val*earlyBinSize k b ≤ 91*k/500 := by
    have h := Nat.mul_le_mul_right (earlyBinSize k b) g.isLt.le
    have hM : b*earlyBinSize k b ≤ 91*k/500 := by
      simpa [earlyBinSize,Nat.mul_comm] using Nat.div_mul_le_self (91*k/500) b
    exact h.trans hM
  unfold finiteBinP
  exact finiteEarlyP_antitone hk (pow_pos h0 _) (pow_le_pow_of_le_one h0.le h1 hCount)
    (pow_le_one₀ h0.le h1)

private theorem finiteBinP_nonneg {k b : ℕ} (hk : 1 < k) (g : Fin b) :
    0 ≤ finiteBinP k b g := by
  have h := Schedule.w_pos hk
  exact finiteEarlyP_nonneg hk (pow_pos h _) (pow_le_one₀ h.le (Schedule.w_lt_one (by omega : 0<k)).le)

theorem finiteBinP_le_stage {k b : ℕ} (hk : 1 < k)
    (x : Fin b × Fin (earlyBinSize k b)) :
    finiteBinP k b x.1 ≤ Schedule.vertexFraction (earlyGrid k b x) := by
  rw [← finiteEarlyP_stage hk _ (earlyGrid_is_early k b x)]
  unfold finiteBinP Schedule.u
  have h := Schedule.w_pos hk
  have h' : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0<k)).le
  apply finiteEarlyP_antitone hk (pow_pos h _) _ (pow_le_one₀ h.le h')
  apply pow_le_pow_of_le_one h.le h'
  change x.1.val*earlyBinSize k b ≤ x.2.val+earlyBinSize k b*x.1.val
  rw [Nat.mul_comm x.1.val]
  omega

/-- The finite quotas meet their capacity constraints eventually.
Each row mass is below its actual bin profile, with at most one rounding
position lost per column bin. -/
theorem eventual_quota_control {b : ℕ} (hb : 0 < b)
    (hStep : rowLength T^2 < lowerRectangles b T rowLength (fun _ => 1)) :
    ∀ᶠ k : ℕ in atTop,
      0 < earlyBinSize k b ∧ (∀ g h, finiteSelectorQuota k b g h ≤ earlyBinSize k b) ∧
        ∀ g, quotaRowMass k b g ≤ (finiteBinP k b g:ℝ) ∧
          (finiteBinP k b g:ℝ)-quotaRowMass k b g ≤ (b:ℝ)/k := by
  have hW : Tendsto (fun k => finiteBinWidth k b) atTop (𝓝 ((91/500:ℝ)/b)) :=
    earlyBinSize_tendsto hb
  have hW0 : 0 < (91/500:ℝ)/(b:ℝ) := by
    exact div_pos (by norm_num) (by exact_mod_cast hb)
  have hEnd : Tendsto (fun k => (finiteEarlyP k (Schedule.expT k):ℝ)) atTop (𝓝 (rowLength T)) :=
    finiteEarlyP_tendsto Schedule.tendsto_expT
  have hA : Tendsto (fun k => finiteStepArea k b - (finiteEarlyP k (Schedule.expT k):ℝ)^2)
      atTop (𝓝 (lowerRectangles b T rowLength (fun _ => 1)-rowLength T^2)) :=
    (finiteStepArea_limit hb).sub (hEnd.pow 2)
  filter_upwards [hW.eventually_const_lt hW0,hA.eventually_const_lt (sub_pos.mpr hStep),
    eventually_ge_atTop 2] with k hW hA hk
  have hk₁ : 1 < k := hk
  let m := earlyBinSize k b
  let p (g : Fin b) := (finiteBinP k b g:ℝ)
  let Δ := finiteBinWidth k b
  have hK : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hm : 0 < m := by
    have h : (0:ℝ) < m := (div_pos_iff_of_pos_right hK).mp hW
    exact_mod_cast h
  have hp (g : Fin b) : 0 ≤ p g := by dsimp [p]; exact_mod_cast finiteBinP_nonneg hk₁ g
  have hP (g : Fin b) : p g ≤ (finiteEarlyP k (Schedule.expT k):ℝ) := by
    dsimp [p]
    exact_mod_cast finiteBinP_upper hk₁ g
  have hArea : (finiteEarlyP k (Schedule.expT k):ℝ)^2 < Δ*∑ g,p g := sub_pos.mp hA
  have hSum : 0 < ∑ g,p g :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt hArea) hW.le
  have hc (g h : Fin b) : p g*p h ≤ Δ*∑ g,p g := by
    have hQ : 0 ≤ (finiteEarlyP k (Schedule.expT k):ℝ) := by
      exact_mod_cast finiteEarlyP_nonneg hk₁ (pow_pos (Schedule.w_pos hk₁) _)
        (pow_le_one₀ (Schedule.w_pos hk₁).le (Schedule.w_lt_one (by omega)).le)
    exact (mul_le_mul (hP g) (hP h) (hp h) hQ).trans
      (by simpa [sq] using hArea.le)
  have hRows (g : Fin b) := profileQuota_row_error hm hW p hSum hp hc g
  refine ⟨hm,fun g h => (hRows g).1 h,fun g => ?_⟩
  let Q := ∑ j : Fin b,(finiteSelectorQuota k b g j:ℝ)
  have hM : (0:ℝ) < m := by exact_mod_cast hm
  have hM' : (earlyBinSize k b:ℝ) ≠ 0 := hM.ne'
  have h1 : Δ*(Q/(m:ℝ)) = Q/(k:ℝ) := by
    dsimp [Δ,finiteBinWidth,m]
    field_simp [hM',hK.ne']
  have h2 : Δ*(p g/Δ) = p g := mul_div_cancel₀ _ (ne_of_gt hW)
  have h3 : Δ*((b:ℝ)/(m:ℝ)) = (b:ℝ)/(k:ℝ) := by
    dsimp [Δ,finiteBinWidth,m]
    field_simp [hM',hK.ne']
  have hL := mul_le_mul_of_nonneg_left (hRows g).2.1 hW.le
  have hR := mul_le_mul_of_nonneg_left (hRows g).2.2 hW.le
  change Δ*(Q/(m:ℝ)) ≤ Δ*(p g/Δ) at hL
  change Δ*(p g/Δ-Q/(m:ℝ)) ≤ Δ*((b:ℝ)/(m:ℝ)) at hR
  rw [h1,h2] at hL
  rw [mul_sub,h1,h2,h3] at hR
  exact ⟨hL,hR⟩

theorem quotaRowMass_limit {b : ℕ} (hb : 0 < b)
    (hStep : rowLength T^2 < lowerRectangles b T rowLength (fun _ => 1)) (g : Fin b) :
    Tendsto (fun k => quotaRowMass k b g) atTop (𝓝 (rowLength ((g.val:ℝ)*(T/(b:ℝ))))) := by
  have h := finiteBinP_tendsto hb g
  have hzero : Tendsto (fun k : ℕ => (b:ℝ)/k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h.sub hzero) h
  · filter_upwards [eventual_quota_control hb hStep] with k hk
    have hp := (hk.2.2 g).2
    change (finiteBinP k b g:ℝ)-(b:ℝ)/k ≤ quotaRowMass k b g
    linarith only [hp]
  · filter_upwards [eventual_quota_control hb hStep] with k hk
    exact (hk.2.2 g).1

/-- The exact row upper bound is measured in the finite stage's early
vertex fraction, so no additional truncation of quotas is required. -/
theorem selectorRow_mass_le_vertex {k b : ℕ} (hk : 1 < k) [NeZero (earlyBinSize k b)]
    (hQ : ∀ g h, finiteSelectorQuota k b g h ≤ earlyBinSize k b)
    (hRow : ∀ g, quotaRowMass k b g ≤ (finiteBinP k b g:ℝ))
    (x : Fin b × Fin (earlyBinSize k b)) :
    ((selectorRow k b (finiteSelectorQuota k b) x).card:ℝ)/k ≤ (Schedule.vertexFraction (earlyGrid k b x):ℝ) := by
  rw [selectorRow_card k b (finiteSelectorQuota k b) hQ]
  push_cast
  exact (hRow x.1).trans (by exact_mod_cast finiteBinP_le_stage hk x)

end
end SubadditiveProphet.Budgets.TwoRecords
