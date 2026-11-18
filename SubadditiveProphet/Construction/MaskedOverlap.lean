import SubadditiveProphet.Construction.OverlapProfile
import SubadditiveProphet.Construction.SliceProbability

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests Filter Topology
open scoped BigOperators
noncomputable section

variable {ι : Type} {k q : ℕ}

/-- Distinct active tests, allowing each path to contribute its own set of dates. -/
def maskedLabels (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (l : Column k q) : Finset (Fin k) :=
  J.biUnion fun j => pathLabels (W j) l ∩ dates j

theorem mem_maskedLabels {J : Finset ι} {W : ι → Path k q} {dates : ι → Finset (Fin k)}
    {l : Column k q} {h : Fin k} :
    h ∈ maskedLabels J W dates l ↔ ∃ j ∈ J, W j h = l ∧ h ∈ dates j := by
  simp only [maskedLabels,mem_biUnion,mem_inter,mem_pathLabels]

theorem maskedLabels_card_le (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (l : Column k q) : (maskedLabels J W dates l).card ≤ J.card := by
  refine (card_biUnion_le_card_mul J _ 1 ?_).trans_eq (Nat.mul_one _)
  intro j _
  exact (card_le_card inter_subset_left).trans (pathLabels_card_le_one (W j) l)

/-- Number of distinct tests when different paths use different date sets. -/
def maskedTestCount (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k)) : ℕ :=
  ∑ h : Fin k, ((J.filter fun j => h ∈ dates j).image (fun j => W j h)).card

theorem sum_maskedLabels_card (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k)) :
    ∑ l, (maskedLabels J W dates l).card = maskedTestCount J W dates := by
  classical
  let C (h : Fin k) := (J.filter fun j => h ∈ dates j).image (fun j => W j h)
  have he (h : Fin k) (l : Column k q) : h ∈ maskedLabels J W dates l ↔ l ∈ C h := by
    simp only [mem_maskedLabels,C,mem_image,mem_filter]
    exact ⟨fun ⟨j,hj,he,hd⟩ => ⟨j,⟨hj,hd⟩,he⟩,
      fun ⟨j,⟨hj,hd⟩,he⟩ => ⟨j,hj,he,hd⟩⟩
  have hcol l : maskedLabels J W dates l = univ.filter (fun h : Fin k => l ∈ C h) := by
    ext h
    simpa only [mem_filter,mem_univ,true_and] using he h l
  calc
    _ = ∑ l : Column k q, ∑ h : Fin k, if l ∈ C h then 1 else 0 := by
      simp only [hcol,card_eq_sum_ones,sum_filter]
    _ = ∑ h : Fin k, ∑ l : Column k q, if l ∈ C h then 1 else 0 := sum_comm
    _ = _ := by
      unfold maskedTestCount
      apply sum_congr rfl
      intro h _
      rw [sum_ite_mem,univ_inter]
      simp [C]

theorem maskedTestCount_le (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k)) :
    maskedTestCount J W dates ≤ k*J.card := by
  calc
    _ ≤ ∑ _h : Fin k, J.card := sum_le_sum fun _ _ => card_image_le.trans (card_filter_le _ _)
    _ = _ := by simp

/-- The conjunction of all masked misses, with the current-column symbol fixed. -/
def maskedMissOnSlice (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (col : Column k q) (i : Fin k) : Finset (Good k q) := by
  classical
  exact (slice col i).filter fun x => ∀ j ∈ J, ∀ h ∈ dates j, x (W j h) ≠ h

private theorem abs_survival_pow_add_le (hk : 0 < k) (n d : ℕ) :
    |Schedule.w k ^ n - Schedule.w k ^ (n+d)| ≤ (d:ℚ)/k := by
  have hk' : (0:ℚ) < k := by exact_mod_cast hk
  have hw0 : 0 ≤ Schedule.w k := by
    unfold Schedule.w
    exact sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast hk))
  have hw1 : Schedule.w k ≤ 1 := (Schedule.w_lt_one hk).le
  have hd : 1 - Schedule.w k ^ d ≤ (d:ℚ)/k := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_succ,add_div,pow_succ]
      have hup := pow_le_one₀ hw0 hw1 (n := d)
      have h := mul_le_mul_of_nonneg_right hup (sub_nonneg.mpr hw1)
      have hbase : 1-Schedule.w k = 1/(k:ℚ) := by unfold Schedule.w; ring
      calc
        _ = (1 - Schedule.w k ^ d) + Schedule.w k ^ d * (1-Schedule.w k) := by ring
        _ ≤ ((d:ℚ)/k) + 1*(1-Schedule.w k) := add_le_add ih h
        _ = _ := by rw [hbase,one_mul]
  have hd0 : 0 ≤ 1-Schedule.w k ^ d := sub_nonneg.mpr (pow_le_one₀ hw0 hw1)
  rw [pow_add, ← mul_one_sub]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hw0 _) hd0)]
  exact (mul_le_of_le_one_left hd0 (pow_le_one₀ hw0 hw1)).trans hd

/-- Masked all-miss probability within a slice.

The forced slice hit is assumed to be absent from the active tests.
Conditioning fixes the other tests in its column at misses. Their removal
costs at most one test per path in addition to the categorical comparison. -/
theorem maskedMissOnSlice_approx (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k))
    (col : Column k q) (i : Fin k)
    (hc : ∀ j ∈ J, i ∈ dates j → W j i ≠ col) :
    |sliceMass i col (maskedMissOnSlice J W dates col i) -
      (Schedule.w k)^(maskedTestCount J W dates)| ≤
      ((J.card:ℚ)^2+J.card)/(k:ℚ) := by
  classical
  have hk := Nat.zero_lt_of_lt i.isLt
  let T := maskedLabels J W dates
  let A (l : Column k q) := if l = col then (∅ : Finset (Fin k)) else T l
  let f (z : Finset (Σ l, A l)) : ℚ := if z=∅ then 1 else 0
  let B := maskedMissOnSlice J W dates col i
  have hA (l : Column k q) : A l ⊆ T l := by
    dsimp [A]
    split_ifs <;> simp
  have hMax (l : Column k q) : (A l).card ≤ J.card :=
    (card_le_card (hA l)).trans (maskedLabels_card_le J W dates l)
  have hCount : ∑ l, (A l).card ≤ k*J.card := by
    exact (sum_le_sum fun l _ => card_le_card (hA l)).trans <|
      (sum_maskedLabels_card J W dates).trans_le (maskedTestCount_le J W dates)
  have hCard : Fintype.card (Σ l, A l) + (T col).card = maskedTestCount J W dates := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    have h (l : Column k q) : (A l).card = if l ≠ col then (T l).card else 0 := by
      by_cases hc : l = col <;> simp [A,hc]
    simp_rw [h]
    rw [← sum_filter]
    have hf : (univ : Finset (Column k q)).filter (fun l => l ≠ col) = univ.erase col := by
      ext l
      simp
    rw [hf,sum_erase_add _ _ (mem_univ col),sum_maskedLabels_card]
  have hf (z) : f z ∈ Set.Icc 0 1 := by
    dsimp only [f]
    split_ifs <;> norm_num
  have herr := (categorical_columns_expect_error hk A f hf).trans
    (columnError_le hk A hMax hCount)
  have hObs (x : Good k q) :
      sigmaHitsEquiv (fun l => observedHits (A l) (x l)) = ∅ ↔ freeze col i x ∈ B := by
    change univ.sigma (fun l => observedHits (A l) (x l)) = ∅ ↔ _
    simp only [B,maskedMissOnSlice,mem_filter,mem_slice,freeze,Function.update_self,true_and,
      eq_empty_iff_forall_notMem]
    constructor
    · intro he j hj h hh ht
      by_cases hc' : W j h = col
      · have hhi : h = i := by simpa [hc'] using ht.symm
        subst h
        exact (hc j hj hh hc')
      · have ht' : x (W j h) = h := by simpa [Function.update_of_ne hc'] using ht
        have hL : h ∈ A (W j h) := by
          dsimp [A,T]
          rw [if_neg hc']
          exact mem_maskedLabels.mpr ⟨j,hj,rfl,hh⟩
        let a : (Σ l, A l) := ⟨W j h,⟨h,hL⟩⟩
        exact he a (mem_sigma.mpr ⟨mem_univ _,(mem_observedHits _ _ _).mpr ht'.symm⟩)
    · intro h a ha
      have hac : a.1 ≠ col := by
        intro he
        have hp := a.2.property
        simp [A,he] at hp
      have hp : a.2.val ∈ T a.1 := hA _ a.2.property
      obtain ⟨j,hj,he,hd⟩ := mem_maskedLabels.mp hp
      have hbit := (mem_observedHits _ _ _).mp (mem_sigma.mp ha).2
      exact h j hj a.2.val hd (by simpa [he,Function.update_of_ne hac] using hbit.symm)
  have hC : (categoricalColumns hk A).expect f = sliceMass i col B := by
    rw [categoricalColumns,Law.expect_pushforward,uniform_columns_expect]
    have he : (fun x : Good k q => f (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) =
        (fun x : Good k q => saleIndicator B (freeze col i x)) := by
      funext x
      exact if_congr (hObs x) rfl rfl
    rw [he,expect_freeze,expect_eq_sum_div_card]
    have hsub : B ⊆ slice col i := filter_subset _ _
    simp only [saleIndicator,sliceMass,sum_ite_mem,inter_eq_right.mpr hsub,sum_const,nsmul_eq_mul,mul_one]
  have hD (hp : 0 ≤ 1/(k:ℚ)) (hp' : 1/(k:ℚ) ≤ 1) :
      (independentHits (1/(k:ℚ)) hp hp').expect f =
        (Schedule.w k) ^ Fintype.card (Σ l,A l) := by
    rw [show f = (fun t => if t=∅ then 1 else 0) from rfl,independentHits_expect_empty,Schedule.w]
  rw [hC,hD] at herr
  change |sliceMass i col B - Schedule.w k ^ maskedTestCount J W dates| ≤ _
  rw [← hCard]
  have h := (abs_sub_le (sliceMass i col B) (Schedule.w k ^ Fintype.card (Σ l,A l))
      (Schedule.w k ^ (Fintype.card (Σ l,A l)+(T col).card))).trans
    (add_le_add herr (abs_survival_pow_add_le hk _ _))
  apply h.trans
  rw [add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (maskedLabels_card_le J W dates col)) (Nat.cast_nonneg _))

/-- Uniform comparison with the continuous survival expression for any
bounded number of masked paths. -/
theorem uniform_maskedMissOnSlice_limit (D : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (J : Finset ι) (W : ι → Path k q)
        (dates : ι → Finset (Fin k)) (col : Column k q) (i : Fin k), J.card ≤ D →
        (∀ j ∈ J, i ∈ dates j → W j i ≠ col) →
        |(sliceMass i col (maskedMissOnSlice J W dates col i) : ℝ) -
          Real.exp (-(maskedTestCount J W dates : ℝ)/k)| ≤ e k := by
  obtain ⟨e,he,hE⟩ := Schedule.uniform_survival_limit D
  let err (k : ℕ) := ((D:ℝ)^2+D)/k + e k
  refine ⟨err,?_,?_⟩
  · have hinv : Tendsto (fun k : ℕ => (1:ℝ)/k) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa [err,div_eq_mul_inv] using (hinv.const_mul ((D:ℝ)^2+D)).add he
  · filter_upwards [hE] with k hsurv q J W dates col i hD hc
    have hcount := (maskedTestCount_le J W dates).trans (Nat.mul_le_mul_left k hD)
    rw [Nat.mul_comm] at hcount
    have hRat := (Rat.cast_le (K := ℝ)).mpr (maskedMissOnSlice_approx J W dates col i hc)
    push_cast at hRat
    have hbound : (J.card:ℝ) ≤ D := by exact_mod_cast hD
    have h1 : (J.card:ℝ)^2 ≤ (D:ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2
    have h2 : ((J.card:ℝ)^2+J.card)/k ≤ ((D:ℝ)^2+D)/k :=
      div_le_div_of_nonneg_right (add_le_add h1 hbound) (Nat.cast_nonneg _)
    apply (abs_sub_le _ ((Schedule.w k : ℝ)^(maskedTestCount J W dates)) _).trans
    exact add_le_add (hRat.trans h2) (hsurv _ hcount)

end
end SubadditiveProphet.Construction
