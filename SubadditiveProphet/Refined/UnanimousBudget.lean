import SubadditiveProphet.Refined.RearrangeRebate
import SubadditiveProphet.Refined.BasicBudget
import SubadditiveProphet.Refined.Harris
import SubadditiveProphet.Budgets.HarrisUniform

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology
open Budgets (lateDates unanimousDates)
open SubadditiveProphet.Schedule (w u a lam w_pos w_lt_one tendsto_r lam_mul_u_mul_w)
open Construction (inventoryMass nearJointHitGoods jointHitGoods inventoryLaw inventoryHits)

noncomputable section

private def prefixFactor (k : ℕ) : ℚ := (13/20)*(SubadditiveProphet.Schedule.r k)^3/w k

private theorem overlap_rebate_tail_eq {k m : ℕ} (hk : 1 < k) (hm : m ≤ k) :
    (∑ i ∈ lateDates k m, Schedule.overlapBasicRebate i m)/(k:ℚ) =
      (∑ i ∈ lateDates k m, Schedule.firstBasicRebate i)/(k:ℚ) +
        prefixFactor k*((w k)^m-SubadditiveProphet.Schedule.r k)*(m:ℚ)/k := by
  have hTerm (i : Fin k) : Schedule.overlapBasicRebate i m =
      Schedule.firstBasicRebate i+(prefixFactor k*(m:ℚ)/k)*u i := by
    have h := lam_mul_u_mul_w i
    have hA : lam i*(a i)^2 = (SubadditiveProphet.Schedule.r k)^3/w k*u i := by
      unfold a
      field_simp [(w_pos hk).ne']
      linear_combination (SubadditiveProphet.Schedule.r k)^2*u i*h
    unfold Schedule.overlapBasicRebate prefixFactor
    rw [show (13/20:ℚ)*lam i*(a i)^2 = (13/20:ℚ)*(lam i*(a i)^2) by ring,hA]
    ring
  simp only [hTerm,sum_add_distrib,← mul_sum,add_div]
  have h := Budgets.late_survival_average hm
  have hEq : (prefixFactor k*(m:ℚ)/k)*(∑ i ∈ lateDates k m, u i)/k =
      prefixFactor k*((∑ i ∈ lateDates k m,u i)/k)*(m:ℚ)/k := by ring
  rw [hEq,h]

private theorem lateDates_card {k m : ℕ} :
    (lateDates k m).card = k-m := by
  have h := congrArg Finset.card (Budgets.lateDates_map_val k m)
  rwa [card_map,Nat.card_Ico] at h

theorem unanimous_average_uniform :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ E : Finset (Fin k),
        unanimousBase ((E.card:ℝ)/k)-(baseOpening-c)-e k ≤
          ((∑ i ∈ univ \ E, Schedule.overlapBasicRebate i (prefixCount E i) : ℚ):ℝ)/k := by
  obtain ⟨d,hd,hD⟩ := nonunanimous_base_uniform
  obtain ⟨s,hs,hS⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 1
  let A : ℝ := (13/20)*r^3
  let err (k : ℕ) := |(prefixFactor k:ℝ)-A| + A*(|s k|+|(SubadditiveProphet.Schedule.r k:ℝ)-r|)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (pow_nonneg (Real.exp_pos _).le 3)
  have hw : Tendsto (fun k => (w k:ℝ)) atTop (𝓝 1) := by
    simpa [w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  have hc : Tendsto (fun k => (prefixFactor k:ℝ)) atTop (𝓝 A) := by
    simpa [prefixFactor,A,Pi.div_def] using ((tendsto_r.pow 3).const_mul (13/20:ℝ)).div hw one_ne_zero
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (hc.sub_const A).abs.add ((hs.abs.add (tendsto_r.sub_const r).abs).const_mul A)
  have hr : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨fun k => d k+err k,by simpa using hd.add he,?_⟩
  filter_upwards [hD,hS,eventually_ge_atTop 2,tendsto_r.eventually_lt_const hr] with k hD hS hk hR E
  let m := E.card
  let x : ℝ := (m:ℝ)/k
  let U := Real.exp (-x)
  let Y : ℝ := ((w k):ℝ)^m
  let r' : ℝ := SubadditiveProphet.Schedule.r k
  have hm : m ≤ k := by simpa [m] using card_le_univ E
  have hX : x ∈ Set.Icc 0 1 := ⟨by dsimp [x]; positivity,(div_le_one (by positivity)).2 (by exact_mod_cast hm)⟩
  have hPrev : (univ \ lateDates k m).card = m := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,lateDates_card]
    omega
  have hBase := hD (univ \ lateDates k m)
  rw [hPrev,Finset.sdiff_sdiff_eq_self (subset_univ _),neg_div] at hBase
  change largeRecordBase U-(baseOpening-c)-d k ≤ _ at hBase
  have hY := hS m (by simpa using hm)
  rw [neg_div] at hY
  have hY' : |Y-U| ≤ |s k| := hY.trans (le_abs_self _)
  have hw₀ : 0 ≤ (w k:ℝ) := by exact_mod_cast (w_pos (show 1 < k from hk)).le
  have hw₁ : (w k:ℝ) ≤ 1 := by exact_mod_cast (w_lt_one (by omega : 0 < k)).le
  have hR' : 0 ≤ r' := by dsimp [r', SubadditiveProphet.Schedule.r]; push_cast; positivity
  have hRY : r' ≤ Y := by
    dsimp [r',Y,SubadditiveProphet.Schedule.r]
    push_cast
    exact pow_le_pow_of_le_one hw₀ hw₁ hm
  have hY₁ : Y ≤ 1 := pow_le_one₀ hw₀ hw₁
  have hL : |Y-r'| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hRY)]; linarith only [hY₁,hR']
  have hDiff : A*(U-r)*x-(prefixFactor k:ℝ)*(Y-r')*x ≤ err k := by
    have hOne : |(A-(prefixFactor k:ℝ))*(Y-r')| ≤ |(prefixFactor k:ℝ)-A| := by
      rw [abs_mul,abs_sub_comm A]
      exact mul_le_of_le_one_right (abs_nonneg _) hL
    have hTwo : |A*((U-Y)+(r'-r))| ≤ A*(|s k|+|r'-r|) := by
      rw [abs_mul,abs_of_nonneg hA]
      have hh := (abs_add_le (U-Y) (r'-r)).trans (add_le_add (by simpa only [abs_sub_comm] using hY') le_rfl)
      exact mul_le_mul_of_nonneg_left hh hA
    have hMiddle : |A*(U-r)-(prefixFactor k:ℝ)*(Y-r')| ≤ err k := by
      rw [show A*(U-r)-(prefixFactor k:ℝ)*(Y-r') =
        (A-(prefixFactor k:ℝ))*(Y-r')+A*((U-Y)+(r'-r)) by ring]
      exact (abs_add_le ..).trans (add_le_add hOne hTwo)
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hX.1).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hX.2).trans hMiddle)
  have hTail := congrArg (fun n : ℚ => (n:ℝ)) (overlap_rebate_tail_eq hk hm)
  push_cast at hTail
  have hPacked := (Rat.cast_le (K := ℝ)).mpr (packed_rebate_sum_lower hk (Rat.cast_le.mp hR.le) E)
  push_cast at hPacked
  have hPacked' := div_le_div_of_nonneg_right hPacked (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  change _ ≤ ((∑ i ∈ univ \ E, Schedule.overlapBasicRebate i (prefixCount E i) : ℚ):ℝ)/k
  push_cast at hBase ⊢
  rw [hTail] at hPacked'
  change _ + (prefixFactor k:ℝ)*(Y-r')*(m:ℝ)/k ≤ _ at hPacked'
  rw [mul_div_assoc] at hPacked'
  change _ + (prefixFactor k:ℝ)*(Y-r')*x ≤ _ at hPacked'
  unfold unanimousBase
  change largeRecordBase U + A*(U-r)*x-(baseOpening-c)-(d k+err k) ≤ _
  linarith only [hBase,hDiff,hPacked']

private theorem prefix_le_overlap {ι : Type} {k q : ℕ} {J : Finset ι} {W : ι → Construction.Path k q}
    {j l : ι} (hj : j ∈ J) (hl : l ∈ J) (i : Fin k) :
    prefixCount (unanimousDates J W) i ≤ Construction.pairCoincidenceCount (W j) (W l) (Iio i) := by
  classical
  apply card_le_card
  intro d hd
  obtain ⟨hE,hd⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Iio.mpr hd,(mem_filter.mp hE).2 j hj l hl⟩

set_option maxHeartbeats 3000000 in
theorem best_basic_ge_overlap {ι : Type} {k q : ℕ} (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (hj : j ∈ J) (i : Fin k)
    (hi : i ∉ unanimousDates J W) :
    Schedule.overlapBasicRebate i (prefixCount (unanimousDates J W) i)-12/(k:ℚ) ≤
      bestBasicRebate J W j i := by
  classical
  have hRival : ∃ l ∈ J, W l i ≠ W j i := by
    by_contra! h
    apply hi
    exact mem_filter.mpr ⟨mem_univ _,fun l hl p hp => (h l hl).trans (h p hp).symm⟩
  obtain ⟨l,hl,hne⟩ := hRival
  let R : SalesRecord k q := ⟨W j,fun _ => ∅,fun _ => empty_subset _,fun _ _ _ => by simp⟩
  let B : Finset (Good k q) := univ.filter fun x => x (W j i)=i ∧ Construction.predecessors (W j) i x ∧
    Construction.misses (W l) x
  have hReal : Construction.RealizesInventoryPiece R i (.one (W l)) B := by
    intro x
    simp only [B,mem_filter,mem_univ,true_and,Construction.RivalPiece.accepts]
    rfl
  have hO : admissibleBasicPiece J W j i B := by
    refine ⟨.one (W l),⟨l,hl,rfl⟩,hne,?_⟩
    exact hReal
  have hBound : prefixCount (unanimousDates J W) i ≤ Construction.pairCoincidenceCount R.witness (W l) (Iio i) :=
    prefix_le_overlap hj hl i
  have hReb := one_rival_overlap_rebate hk hr R (W l) i hne B hReal hBound
  have hBest := offeredBasic_le_best hO
  exact hReb.trans hBest

theorem uniform_unanimous_basic_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (W : ι → Construction.Path k q),
        ∀ j ∈ J, unanimousBase (((unanimousDates J W).card:ℝ)/k)-(baseOpening-c)-e k ≤
          (averageBasicRebate J W j:ℝ) := by
  obtain ⟨e,he,hE⟩ := unanimous_average_uniform
  have ht : Tendsto (fun k : ℕ => 12/(k:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 12
  have hr : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨fun k => e k+12/(k:ℝ),by simpa using he.add ht,?_⟩
  filter_upwards [hE,eventually_ge_atTop 2,tendsto_r.eventually_lt_const hr] with k hk hk₁ hr₁ q ι J W j hj
  let E := unanimousDates J W
  have h := hk E
  have hsum : (∑ i ∈ univ \ E, (Schedule.overlapBasicRebate i (prefixCount E i)-12/(k:ℚ))) ≤
      ∑ i, bestBasicRebate J W j i := by
    apply (sum_le_sum fun i hi => best_basic_ge_overlap hk₁ (Rat.cast_le.mp hr₁.le) J W j hj i
      (mem_sdiff.mp hi).2).trans
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    exact fun i _ _ => bestBasicRebate_ge_zero J W j i
  have hok := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg k)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div] at hok
  have hCard : ((univ \ E).card:ℚ) ≤ k := by exact_mod_cast (show (univ \ E).card ≤ k by simpa using card_le_univ (univ \ E))
  have hErr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (by positivity : (0:ℚ) ≤ 12/k))
    (Nat.cast_nonneg k)
  have hErr' : (k:ℚ)*(12/(k:ℚ))/(k:ℚ) = 12/(k:ℚ) := by field_simp
  rw [hErr'] at hErr
  have hFinal := (Rat.cast_le (K := ℝ)).mpr (show
    (∑ i ∈ univ \ E, Schedule.overlapBasicRebate i (prefixCount E i))/(k:ℚ)-12/(k:ℚ) ≤ averageBasicRebate J W j by
      unfold averageBasicRebate
      linarith only [hok,hErr])
  push_cast at hFinal
  push_cast at h
  change unanimousBase ((E.card:ℝ)/k) - (baseOpening - c) - (e k + 12/(k:ℝ)) ≤ _
  linarith only [h,hFinal]

end
end SubadditiveProphet.Refined
