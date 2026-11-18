import SubadditiveProphet.Budgets.FourPremium
import SubadditiveProphet.Budgets.DateExtrema
import SubadditiveProphet.Construction.SurvivalLimit

namespace SubadditiveProphet.Budgets.FourRecords
open Finset Construction Filter Topology
noncomputable section

def empiricalProfile {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q) : Profile :=
  ⟨fourPartitionFrequency W, fourPartitionFrequency_nonneg W, fourPartitionFrequency_sum hk W⟩

/-- Exact integral of the limiting date weight on a single finite-grid cell. -/
def dateCellWeight (k a : ℕ) : ℝ := Real.exp (-(a:ℝ)/k)-Real.exp (-((a:ℝ)+1)/k)

private theorem dateCellWeight_eq (k a : ℕ) :
    dateCellWeight k a = Real.exp (-(a:ℝ)/k)*(1-Real.exp (-(1:ℝ)/k)) := by
  unfold dateCellWeight
  rw [show -((a:ℝ)+1)/k = -(a:ℝ)/k + -(1:ℝ)/k by ring,Real.exp_add]
  ring

private theorem dateCellWeight_nonneg (k a : ℕ) : 0 ≤ dateCellWeight k a := by
  rw [dateCellWeight_eq]
  exact mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))))

private theorem dateCellWeight_antitone (k : ℕ) : Antitone (fun i : Fin k => dateCellWeight k i.val) := by
  intro a b hab
  change dateCellWeight k b.val ≤ dateCellWeight k a.val
  rw [dateCellWeight_eq,dateCellWeight_eq]
  have hn : (0:ℝ) ≤ 1-Real.exp (-(1:ℝ)/k) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have hab' : (a.val:ℝ) ≤ (b.val:ℝ) := by exact_mod_cast hab
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hab') (by positivity))) hn

private theorem sum_cell_Ico (k a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, dateCellWeight k i = Real.exp (-(a:ℝ)/k)-Real.exp (-(b:ℝ)/k) := by
  induction b generalizing a with
  | zero =>
    have ha : a=0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases he : a=b+1
    · subst a
      simp
    have h : a ≤ b := by omega
    rw [sum_Ico_succ_top h,ih a h]
    simp [dateCellWeight, Nat.cast_succ]

private theorem sum_cell_late (k m : ℕ) (hm : m ≤ k) :
    ∑ i ∈ lateDates k m, dateCellWeight k i.val = Real.exp (-(m:ℝ)/k)-Real.exp (-(k:ℝ)/k) := by
  calc
    _ = ∑ i ∈ (lateDates k m).map Fin.valEmbedding, dateCellWeight k i :=
      (sum_map (s := lateDates k m) (f := dateCellWeight k) Fin.valEmbedding).symm
    _ = _ := by rw [lateDates_map_val,sum_cell_Ico k m k hm]

private theorem sum_cell_total {k : ℕ} (hk : 0 < k) : (∑ i : Fin k, dateCellWeight k i.val) = c := by
  have he : lateDates k 0 = univ := by simp [lateDates]
  have hb := sum_cell_late k 0 (Nat.zero_le k)
  rw [he] at hb
  simpa [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne',neg_div,c,r] using hb

private theorem sum_cell_subset {k : ℕ} (hk : 0 < k) (T : Finset (Fin k)) :
    r*(Real.exp ((T.card:ℝ)/k)-1) ≤ ∑ i ∈ T, dateCellWeight k i.val := by
  have hm : T.card ≤ k := by simpa using card_le_univ T
  have h := lateDates_min_sum T (fun i => dateCellWeight k i.val) (dateCellWeight_antitone k)
  rw [sum_cell_late k (k-T.card) (Nat.sub_le ..)] at h
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_sub hm, show -((k:ℝ)-(T.card:ℝ))/k = -1+(T.card:ℝ)/k by field_simp; ring,
    Real.exp_add, show -(k:ℝ)/k = -1 by field_simp] at h
  unfold r
  linarith only [h]

private def partitionDates {k q : ℕ} (W : Fin 4 → Construction.Path k q) (S : Finset (Fin 15)) : Finset (Fin k) :=
  univ.filter fun i => fourPartitionAt W i ∈ S

private theorem partition_sum {k q : ℕ} (W : Fin 4 → Construction.Path k q) (S : Finset (Fin 15)) :
    (∑ p ∈ S, ∑ i ∈ (univ.filter fun i : Fin k => fourPartitionAt W i = p), dateCellWeight k i.val) =
      ∑ i ∈ partitionDates W S, dateCellWeight k i.val := by
  classical
  simp only [partitionDates,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

def empiricalWeightedDates {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q) : WeightedDates (empiricalProfile hk W) where
  weight p := ∑ i ∈ univ.filter (fun i : Fin k => fourPartitionAt W i=p), dateCellWeight k i.val
  nonneg p := sum_nonneg (fun i _ => dateCellWeight_nonneg k i.val)
  total := by
    rw [partition_sum]
    simpa [partitionDates] using sum_cell_total hk
  subset_lower S := by
    have he : (empiricalProfile hk W).mean (indicator S) = ((partitionDates W S).card:ℝ)/k := by
      unfold empiricalProfile Profile.mean
      rw [fourPartitionFrequency_mean]
      simp only [partitionDates, indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [he,partition_sum]
    exact sum_cell_subset hk (partitionDates W S)

theorem uniform_dateCellWeight_le_finite :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ S : Finset (Fin k),
        (∑ i ∈ S, dateCellWeight k i.val) ≤ (∑ i ∈ S, (Schedule.u i : ℝ)/k)+e k := by
  obtain ⟨e,he,hs⟩ := Schedule.uniform_survival_limit 1
  refine ⟨fun k => max 0 (e k), ?_, fun _ => le_max_left .., ?_⟩
  · simpa using (tendsto_const_nhds (x := (0:ℝ))).max he
  · filter_upwards [eventually_ge_atTop 1,hs] with k hk h S
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have pointwise (i : Fin k) : dateCellWeight k i.val ≤
        (Schedule.u i:ℝ)/k+(max 0 (e k))/k := by
      have hg := (abs_le.mp (h i.val (by simp [i.isLt.le]))).1
      rw [← Rat.cast_pow] at hg
      change -e k ≤ (Schedule.u i:ℝ)-Real.exp (-(i.val:ℝ)/k) at hg
      have hfirst : dateCellWeight k i.val ≤ Real.exp (-(i.val:ℝ)/k)/k := by
        rw [dateCellWeight_eq,div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hh := Real.add_one_le_exp (-(1:ℝ)/k)
        simp only [neg_div,one_div] at hh ⊢
        linarith only [hh]
      apply hfirst.trans
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [hg,le_max_right 0 (e k)]) hk'.le
    have hc : (S.card:ℝ) ≤ k := by exact_mod_cast (show S.card≤k by simpa using card_le_univ S)
    calc
      _ ≤ ∑ i ∈ S, ((Schedule.u i:ℝ)/k+(max 0 (e k))/k) := sum_le_sum fun i _ => pointwise i
      _ = (∑ i ∈ S, (Schedule.u i:ℝ)/k) + (S.card:ℝ)*(max 0 (e k)/k) := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply add_le_add le_rfl
        calc
          _ ≤ (k:ℝ)*(max 0 (e k)/k) := mul_le_mul_of_nonneg_right hc (div_nonneg (le_max_left ..) hk'.le)
          _ = _ := by field_simp

theorem empirical_premium_from_finite {k q : ℕ} (hk : 0 < k) (W : Fin 4 → Construction.Path k q)
    {e : ℝ} (he : 0 ≤ e)
    (hDate : ∀ S : Finset (Fin k), (∑ i ∈ S, dateCellWeight k i.val) ≤
      (∑ i ∈ S, (Schedule.u i : ℝ)/k)+e) :
    let P := empiricalProfile hk W
    P.premium (empiricalWeightedDates hk W) - 60*e ≤
      r^3 * (∑ i : Fin k, ((Schedule.u i : ℝ)/k) * ∑ j, P.bestWeight (fourPartitionAt W i) j) := by
  classical
  let P := empiricalProfile hk W
  let Dates := empiricalWeightedDates hk W
  let weight (z : Fin 15) : ℝ := ∑ j, P.bestWeight z j
  have weight_nonneg (z) : 0 ≤ weight z := sum_nonneg (fun j _ => P.bestWeight_nonneg z j)
  have weight_le (z) : weight z ≤ 4 := by
    calc
      _ ≤ ∑ _j : Fin 4, (1:ℝ) := sum_le_sum (fun j _ => P.bestWeight_le_one z j)
      _ = _ := by simp [nsmul_eq_mul]
  have hs (z : Fin 15) : Dates.weight z * weight z ≤
      (∑ i ∈ univ.filter (fun i : Fin k => fourPartitionAt W i=z), (Schedule.u i:ℝ)/k)*weight z+4*e := by
    have hh := mul_le_mul_of_nonneg_right (hDate (univ.filter (fun i : Fin k => fourPartitionAt W i=z)))
      (weight_nonneg z)
    have hew := mul_le_mul_of_nonneg_left (weight_le z) he
    change Dates.weight z * weight z ≤ _ at hh
    linarith only [hh,hew,show (4:ℝ)*e=e*4 by ring]
  have hsum := sum_le_sum (s := (univ : Finset (Fin 15))) (fun z _ => hs z)
  rw [sum_add_distrib] at hsum
  have ht := show
      (∑ z : Fin 15, (∑ i ∈ univ.filter (fun i : Fin k => fourPartitionAt W i=z), (Schedule.u i:ℝ)/k)*weight z) =
        ∑ i : Fin k, ((Schedule.u i:ℝ)/k)*weight (fourPartitionAt W i) by
    simp only [sum_mul,sum_filter,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  rw [ht] at hsum
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hsum
  have hr0 : 0 ≤ r^3 := pow_nonneg (Real.exp_pos _).le _
  have hr1 : r^3 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (by linarith [r_coarse.2])
  have hb := mul_le_mul_of_nonneg_left hsum hr0
  have hbe := mul_le_of_le_one_left (show (0:ℝ) ≤ 60*e by positivity) hr1
  change r^3*(∑ z, Dates.weight z * weight z) - 60*e ≤ _
  nlinarith only [hb,hbe]

end
end SubadditiveProphet.Budgets.FourRecords
