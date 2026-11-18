import SubadditiveProphet.Budgets.ThreeInventory
import SubadditiveProphet.Construction.ThreeDateMass

/-! Local finite schedule comparison for adding selected sole-hit pairs. -/
namespace SubadditiveProphet.Budgets.ThreeInventory
open Finset Construction CommonPartition Filter Topology
open scoped BigOperators
noncomputable section

variable {k q : ℕ}

def plateauHeadroom (i : Fin k) : ℚ :=
  Schedule.a i*(Schedule.r k-Schedule.a i)+Schedule.j i/(Schedule.lam i*Schedule.a i)

private theorem plateau_headroom_identity (hk : 1 < k) (i : Fin k) :
    Schedule.z i+Schedule.premium i+2*Schedule.j i+
      Schedule.lam i*Schedule.a i*plateauHeadroom i = Schedule.sliceLoss i := by
  unfold plateauHeadroom Schedule.sliceLoss Schedule.z Schedule.premium
  have hl := (Schedule.lam_pos hk i).ne'
  have ha := (Schedule.a_pos hk i).ne'
  rw [mul_add,mul_comm (Schedule.lam i*Schedule.a i) (_ / _),div_mul_cancel₀ _ (mul_ne_zero hl ha)]
  unfold Schedule.c
  ring

private theorem plateau_headroom_nonneg (hk : 1 < k) (hr : Schedule.r k ≤ 2/5)
    (hT : 3/4 ≤ Schedule.expT k) (i : Fin k) : 0 ≤ plateauHeadroom i := by
  have hl := (Schedule.lam_pos hk i).le
  have ha := (Schedule.a_pos hk i).le
  have hP : 0 < Schedule.premium i := by
    unfold Schedule.premium
    exact mul_pos (mul_pos (Schedule.lam_pos hk i) (sq_pos_of_pos (Schedule.a_pos hk i))) (Schedule.c_pos hk)
  have hj : 0 ≤ Schedule.j i := by
    have h := (Schedule.normalizedBump_bounds hk hr hT i).1
    unfold Schedule.normalizedBump at h
    simpa only [zero_mul] using (le_div_iff₀ hP).mp h
  exact add_nonneg (mul_nonneg ha (sub_nonneg.mpr (Schedule.a_le_r hk i))) (div_nonneg hj (mul_nonneg hl ha))

/-- Credit the old chord up to the large vertex. Any added volume beyond
the actual headroom is omitted, with its precise cost carried explicitly. -/
theorem added_mass_rebate (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (i : Fin k) {base added mass err : ℚ} (hbase₀ : Schedule.a i ≤ base) (hbase₁ : base ≤ Schedule.A i)
    (hadded : 0 ≤ added) (herr : 0 ≤ err) (hm : base+added-err ≤ mass) :
    Schedule.z i+Schedule.j i+Schedule.oldRebateSlope i*(base-Schedule.a i)+
      Schedule.lam i*Schedule.a i*added-Schedule.lam i*err-
      Schedule.lam i*Schedule.a i*max 0 (added-plateauHeadroom i) ≤ Schedule.rebate i mass := by
  let d := min added (plateauHeadroom i)
  have hd : 0 ≤ d := le_min hadded (plateau_headroom_nonneg hk hr hT i)
  have hS : 0 ≤ Schedule.lam i*Schedule.a i := mul_nonneg (Schedule.lam_pos hk i).le (Schedule.a_pos hk i).le
  have hcap : Schedule.z i+Schedule.premium i+2*Schedule.j i+
      Schedule.lam i*Schedule.a i*(base+d-Schedule.A i) ≤ Schedule.sliceLoss i := by
    rw [←plateau_headroom_identity hk i]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by linarith only [hbase₁,min_le_right added (plateauHeadroom i)]) hS)
  have hinc := Schedule.rebate_increment_before_plateau hk hr hT i hbase₀ hd hcap
  have hch := Schedule.rebate_ge_old_chord hk hr hT i base hbase₀
  rw [min_eq_left hbase₁] at hch
  have hmass : base+d-err ≤ mass := by linarith only [hm,min_le_left added (plateauHeadroom i)]
  have hErr := Schedule.rebate_lower_after_mass_error hk hr hT i herr hmass
  have he : d = added-max 0 (added-plateauHeadroom i) := by
    unfold d
    rcases le_total added (plateauHeadroom i) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
  rw [he] at hinc hErr
  linarith only [hinc,hch,hErr]

private theorem two_dates_piece_disjoint (R : SalesRecord k q)
    (r s : Construction.Path k q) (i : Fin k) (F : Finset (Fin k × Fin k)) :
    Disjoint (basicPiece R i (.two r s)) (threeDatesAdded R.witness r s i F) := by
  classical
  apply disjoint_left.mpr
  intro x hx hy
  have hm := ((basicPiece_realizes R i (.two r s) x).mp hx).2.2
  simp only [threeDatesAdded,mem_filter] at hy
  obtain ⟨p,_,hr,hs⟩ := hy.2.2
  rcases hm with h|h
  · exact h p.1 ((hr p.1).mpr rfl)
  · exact h p.2 ((hs p.2).mpr rfl)

theorem two_dates_piece_mass (R : SalesRecord k q)
    (r s : Construction.Path k q) (i : Fin k) (F : Finset (Fin k × Fin k)) :
    sliceMass i (R.witness i) (basicPiece R i (.twoDates r s F)) =
      sliceMass i (R.witness i) (basicPiece R i (.two r s))+
        sliceMass i (R.witness i) (threeDatesAdded R.witness r s i F) := by
  classical
  have he : basicPiece R i (.twoDates r s F) =
      basicPiece R i (.two r s) ∪ threeDatesAdded R.witness r s i F := by
    ext x
    simp only [mem_union,basicPiece,threeDatesAdded,Finset.mem_filter,mem_univ,true_and,
      RivalPiece.accepts,mem_slice]
    tauto
  rw [he]
  unfold sliceMass
  rw [card_union_of_disjoint (two_dates_piece_disjoint R r s i F),Nat.cast_add,add_div]

def selectorNominalMass (own r s : Construction.Path k q) (i : Fin k) (F : Finset (Fin k × Fin k)) : ℚ :=
  (F.card:ℚ)*(1/(k:ℚ))^2*(Schedule.w k)^(prefixTwoRivalCount own r s i-2)

theorem two_dates_effective_rebate_lower (hk : 1 < k) (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : SalesRecord k q) (r s : Construction.Path k q) (i : Fin k) (F : Finset (Fin k × Fin k))
    (hri : r i ≠ R.witness i) (hsi : s i ≠ R.witness i)
    (hclean : ∀ p ∈ F, (Function.Injective fun j : Fin 3 => (![R.witness,r,s] j) p.1) ∧
      (Function.Injective fun j : Fin 3 => (![R.witness,r,s] j) p.2))
    {base : ℚ} (hbase₀ : Schedule.a i ≤ base) (hbase₁ : base ≤ Schedule.A i)
    (hbase_mass : base-36/(k:ℚ) ≤ sliceMass i (R.witness i) (basicPiece R i (.two r s))) :
    let m := selectorNominalMass R.witness r s i F
    Schedule.z i+Schedule.j i+Schedule.oldRebateSlope i*(base-Schedule.a i)+
      Schedule.lam i*Schedule.a i*m-48/(k:ℚ)-
      Schedule.lam i*Schedule.a i*max 0 (m-plateauHeadroom i) ≤
        basicRebate R i (.twoDates r s F) := by
  let m := selectorNominalMass R.witness r s i F
  let A := basicPiece R i (.twoDates r s F)
  have hM := (abs_le.mp (threeDates_added_mass_approx R.witness r s i F hri hsi hclean)).1
  have hm : m-12/(k:ℚ) ≤ sliceMass i (R.witness i) (threeDatesAdded R.witness r s i F) := by
    change -(12/(k:ℚ)) ≤ _ - m at hM
    linarith only [hM]
  have hs : A ⊆ slice (R.witness i) i := fun x hx => mem_slice.mpr ((basicPiece_realizes R i _ x).mp hx).1
  have hTgt : base+m-48/(k:ℚ) ≤ sliceMass i (R.witness i) A := by
    change _ ≤ sliceMass i (R.witness i) (basicPiece R i (.twoDates r s F))
    rw [two_dates_piece_mass]
    have he : 36/(k:ℚ)+12/(k:ℚ)=48/(k:ℚ) := by ring
    linarith only [hm,hbase_mass,he]
  have hm₀ : 0 ≤ m := by unfold m selectorNominalMass; positivity [Schedule.w_pos hk]
  have hReb := added_mass_rebate hk hr hT i hbase₀ hbase₁ hm₀ (by positivity : (0:ℚ) ≤ 48/k) hTgt
  have hErr : Schedule.lam i*(48/(k:ℚ)) ≤ 48/(k:ℚ) :=
    mul_le_of_le_one_left (by positivity) (Schedule.lam_mem i).2
  change _ ≤ effectiveInventoryRebate i (R.witness i) A
  rw [effectiveInventoryRebate_eq_schedule hk hr hT i _ _ hs]
  linarith only [hErr,hReb]

theorem clean_date_injective (W : Fin 3 → Construction.Path k q) (i : Fin k)
    (hi : i ∉ commonDates W ∪ pairDates W) : Function.Injective (fun j => W j i) := by
  have h := hi
  simp only [mem_union,commonDates,pairDates,mem_filter,mem_univ,true_and,allSame,pairOnly] at h
  have h₁ : W 0 i ≠ W 1 i := by tauto
  have h₂ : W 0 i ≠ W 2 i := by tauto
  have h₃ : W 1 i ≠ W 2 i := by tauto
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | exact False.elim (h₁ hab)
    | exact False.elim (h₁ hab.symm)
    | exact False.elim (h₂ hab)
    | exact False.elim (h₂ hab.symm)
    | exact False.elim (h₃ hab)
    | exact False.elim (h₃ hab.symm)

theorem rotated_clean_date_injective (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k)
    (hi : i ∉ commonDates W ∪ pairDates W) :
    Function.Injective (fun l : Fin 3 => (![W j,W (rivals j).1,W (rivals j).2] l) i) := by
  let perm : Fin 3 → Fin 3 := ![j,(rivals j).1,(rivals j).2]
  have hl : Function.Injective perm := (by decide : ∀ j : Fin 3,
    Function.Injective (![j,(rivals j).1,(rivals j).2] : Fin 3 → Fin 3)) j
  have h (l : Fin 3) : (![W j,W (rivals j).1,W (rivals j).2] l) i = W (perm l) i := by
    fin_cases l <;> rfl
  simpa only [h,Function.comp_def] using (clean_date_injective W i hi).comp hl

/-- Restricting the own path to its predecessors can remove at most the
number of omitted dates. The total overlap loss bounds the prefix loss. -/
theorem prefix_test_count_bounds (W : Fin 3 → Construction.Path k q) (j : Fin 3) (i : Fin k) :
    let n := prefixTwoRivalCount (W j) (W (rivals j).1) (W (rivals j).2) i
    n ≤ i.val+2*k ∧ i.val+2*k ≤ n+2*(commonDates W).card+(pairDates W).card := by
  classical
  let P : Fin 3 → Construction.Path k q := ![W j,W (rivals j).1,W (rivals j).2]
  let D : Fin 3 → Finset (Fin k) := ![Iio i,univ,univ]
  let J : Finset (Fin 3) := univ
  let n := prefixTwoRivalCount (W j) (W (rivals j).1) (W (rivals j).2) i
  have hSum (x : Fin k) : (J.image (fun l => P l x)) = J.image (fun l => W l x) := by
    let f : Fin 3 → Fin 3 := ![j,(rivals j).1,(rivals j).2]
    have hf : Function.Surjective f := (by decide : ∀ j : Fin 3,
      Function.Surjective (![j,(rivals j).1,(rivals j).2] : Fin 3 → Fin 3)) j
    have he : (fun l => P l x) = (fun l => W l x) ∘ f := by
      funext l
      fin_cases l <;> rfl
    rw [he,← image_image,show J.image f=J by exact image_univ_of_surjective hf]
  have hslot (x : Fin k) : (J.image (fun l => W l x)).card ≤
      ((J.filter fun l => x ∈ D l).image (fun l => P l x)).card+(if x < i then 0 else 1) := by
    rw [←hSum]
    by_cases hx : x < i
    · have he : J.filter (fun l => x ∈ D l) = J := by
        ext l
        fin_cases l <;> simp [D,J,hx]
      rw [he,if_pos hx,add_zero]
    · have he : J.filter (fun l => x ∈ D l) = J.erase 0 := by
        ext l
        fin_cases l <;> simp [D,J,hx]
      rw [he,if_neg hx]
      have hsub : J.image (fun l => P l x) ⊆ insert (P 0 x) ((J.erase 0).image (fun l => P l x)) := by
        intro y hy
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
        by_cases hl' : l=0
        · subst l
          exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hl',hl⟩))
      exact (card_le_card hsub).trans (card_insert_le ..)
  have hOmit : (∑ x : Fin k, if x < i then (0:ℕ) else 1) = k-i.val := by
    have hI (x : Fin k) : (if x < i then (0:ℕ) else 1) = if x∉ Iio i then 1 else 0 := by
      by_cases hh : x < i <;> simp [hh]
    simp_rw [hI,←sum_filter]
    have he : (univ.filter fun x : Fin k => x∉Iio i) = univ \ Iio i := by ext x; simp
    rw [he]
    simp [card_sdiff_of_subset (subset_univ (Iio i)),Fin.card_Iio]
  have hLo : overlapTestCount univ W ≤ n+(k-i.val) := by
    have hs := sum_le_sum (s := (univ : Finset (Fin k))) (fun x _ => hslot x)
    rw [sum_add_distrib,hOmit] at hs
    exact hs
  have hHi : n ≤ i.val+2*k := by
    have hP := prefixTwoRivalCount_eq (W j) (W (rivals j).1) (W (rivals j).2) i
    have ht := priorTriple_le_leftPair (W j) (W (rivals j).1) (W (rivals j).2) i
    change n + _ + _ + _ = _ at hP
    omega
  have hf := all_test_count W
  have hfull : overlapTestCount univ W+2*(commonDates W).card+(pairDates W).card=3*k := by
    exact_mod_cast (show (overlapTestCount univ W:ℝ)+2*(commonDates W).card+(pairDates W).card=3*k by linarith only [hf])
  exact ⟨hHi,by have hi := i.isLt; omega⟩

theorem selectorNominalMass_lower (hk : 1 < k) (W : Fin 3 → Construction.Path k q) (j : Fin 3)
    (i : Fin k) (F : Finset (Fin k × Fin k)) :
    (Schedule.r k)^2*Schedule.u i*((F.card:ℚ)/(k:ℚ)^2) ≤
      selectorNominalMass (W j) (W (rivals j).1) (W (rivals j).2) i F := by
  let n := prefixTwoRivalCount (W j) (W (rivals j).1) (W (rivals j).2) i
  have hn : n-2 ≤ 2*k+i.val := by
    have h := (prefix_test_count_bounds W j i).1
    change n ≤ i.val+2*k at h
    omega
  have h := pow_le_pow_of_le_one (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le hn
  have he : (Schedule.w k)^(2*k+i.val) = (Schedule.r k)^2*Schedule.u i := by
    unfold Schedule.r Schedule.u
    rw [pow_add,mul_comm 2 k,pow_mul]
  rw [he] at h
  unfold selectorNominalMass
  have hC := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (F.card:ℚ)/(k:ℚ)^2)
  change _ ≤ (F.card:ℚ)*(1/(k:ℚ))^2*(Schedule.w k)^(n-2)
  have heq : (F.card:ℚ)*(1/(k:ℚ))^2=(F.card:ℚ)/(k:ℚ)^2 := by ring
  rw [heq,mul_comm ((F.card:ℚ)/(k:ℚ)^2)]
  exact hC

theorem plateau_headroom_lower (hk : 1 < k) (i : Fin k) :
    ((Schedule.r k)^2+Schedule.r k*Schedule.c k*Schedule.w k/2)*
      Schedule.u i*(1-Schedule.u i) ≤ plateauHeadroom i := by
  have hl := Schedule.lam_pos hk i
  have ha := Schedule.a_pos hk i
  have hw := Schedule.w_pos hk
  have hr : 0 < Schedule.r k := pow_pos hw _
  have hue := Schedule.lam_mul_u_mul_w i
  have he : (Schedule.lam i*Schedule.a i)*Schedule.w k = (Schedule.r k)^2 := by
    unfold Schedule.a
    linear_combination (Schedule.r k)*hue
  have hj : (Schedule.r k)^3*Schedule.c k*Schedule.u i*(1-Schedule.u i)/2 ≤ Schedule.j i := by
    unfold Schedule.j
    apply le_add_of_nonneg_right
    split_ifs
    · have hET : 0 ≤ Schedule.expT k := pow_nonneg hw.le _
      have hET' : 0 ≤ 1-Schedule.expT k := sub_nonneg.mpr (pow_le_one₀ hw.le (Schedule.w_lt_one (by omega)).le)
      have hc := (Schedule.c_pos hk).le
      unfold Schedule.boost
      positivity
    · rfl
  unfold plateauHeadroom
  have hJ : Schedule.r k*Schedule.c k*Schedule.w k/2*Schedule.u i*(1-Schedule.u i) ≤
      Schedule.j i/(Schedule.lam i*Schedule.a i) := by
    apply (le_div_iff₀ (mul_pos hl ha)).mpr
    have he' : (Schedule.r k*Schedule.c k*Schedule.w k/2*Schedule.u i*(1-Schedule.u i)) *
        (Schedule.lam i*Schedule.a i) = (Schedule.r k)^3*Schedule.c k*Schedule.u i*(1-Schedule.u i)/2 := by
      linear_combination (Schedule.r k*Schedule.c k/2*Schedule.u i*(1-Schedule.u i))*he
    rwa [he']
  have hA : Schedule.a i*(Schedule.r k-Schedule.a i) =
      (Schedule.r k)^2*Schedule.u i*(1-Schedule.u i) := by unfold Schedule.a; ring
  linarith only [hJ,hA]

private theorem missing_tests_power_upper {w z s bound : ℝ} (hw : (1/2:ℝ) ≤ w) (hw' : w ≤ 1)
    (hz : 0 ≤ z) (hs : 0 ≤ s) (hb : z ≤ bound) {n b : ℕ} (hsmall : b ≤ 3) (h : w^n ≤ z+s) :
    w^(n-b) ≤ z+8*s+bound*|(w^3)⁻¹-1| := by
  have hW : 0 < w := (by norm_num : (0:ℝ) < 1/2).trans_le hw
  have hN : n ≤ n-b+3 := by omega
  have hL := pow_le_pow_of_le_one hW.le hw' hN
  rw [pow_add] at hL
  have hUpper := (le_div_iff₀ (pow_pos hW 3)).mpr (hL.trans h)
  have h8 : (w^3)⁻¹ ≤ 8 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hw 3
    apply (inv_le_comm₀ (pow_pos hW 3) (by norm_num)).mpr
    norm_num at hp ⊢
    exact hp
  have hz' : z*((w^3)⁻¹-1) ≤ bound*|(w^3)⁻¹-1| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hz).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  rw [div_eq_mul_inv] at hUpper
  nlinarith only [hUpper,hz',mul_le_mul_of_nonneg_left h8 hs]

theorem uniform_async_rates :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (W : Fin 3 → Construction.Path k q),
        2*commonFraction W+pairOnlyFraction W ≤ 3/500 →
        ((Schedule.w k:ℝ)^(overlapTestCount univ W-3) ≤ r^3*Real.exp (3/500)+e k) ∧
        ∀ (j : Fin 3) (i : Fin k),
          (Schedule.w k:ℝ)^(prefixTwoRivalCount (W j) (W (rivals j).1) (W (rivals j).2) i-2) ≤
            r^2*Real.exp (-(i.val:ℝ)/k)*Real.exp (3/500)+e k := by
  obtain ⟨s,hs,hS⟩ := Schedule.uniform_survival_limit 3
  let δ (k : ℕ) := max 0 (s k)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (0:ℝ))).max hs
  let w (k : ℕ) : ℝ := Schedule.w k
  have hwLim : Tendsto w atTop (𝓝 1) := by
    simpa [w,Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  let E := Real.exp (3/500:ℝ)
  let e (k : ℕ) := 8*δ k+E*|((w k)^3)⁻¹-1|
  refine ⟨e,?_,?_⟩
  · have h := (((hwLim.pow 3).inv₀ (by norm_num)).sub_const (1:ℝ)).abs.const_mul E
    simpa [e] using (hδ.const_mul (8:ℝ)).add h
  · filter_upwards [hS,hwLim.eventually_const_lt (by norm_num : (1/2:ℝ)<1),eventually_ge_atTop 2]
      with k hS hw hk
    have hk' : 0 < k := by omega
    have hKr : (0:ℝ) < k := by exact_mod_cast hk'
    have hw' : w k ≤ 1 := by change (Schedule.w k:ℝ) ≤ 1; exact_mod_cast (Schedule.w_lt_one hk').le
    have hδ₀ : 0 ≤ δ k := le_max_left _ _
    have hδ₁ (n : ℕ) (hn : n≤3*k) : (w k)^n ≤ Real.exp (-(n:ℝ)/k)+δ k := by
      have hf := (abs_le.mp (hS n hn)).2
      unfold w
      linarith only [hf,le_max_right 0 (s k)]
    have hE : 0 < E := Real.exp_pos _
    have hr : 0 < r := Real.exp_pos _
    have hr₁ : r ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    refine ⟨add_nonneg (by positivity) (mul_nonneg hE.le (abs_nonneg _)),?_⟩
    intro q W hsmall
    constructor
    · have hn := all_test_count W
      have hn' : overlapTestCount univ W ≤ 3*k := by
        exact_mod_cast (show (overlapTestCount univ W:ℝ) ≤ 3*k by
          linarith only [hn,(Nat.cast_nonneg (commonDates W).card : (0:ℝ)≤_),
            (Nat.cast_nonneg (pairDates W).card : (0:ℝ)≤_)])
      have hx : Real.exp (-(overlapTestCount univ W:ℝ)/k) ≤ r^3*E := by
        unfold r E
        rw [←Real.exp_nat_mul,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hh := (div_le_iff₀ hKr).mpr (show -(overlapTestCount univ W:ℝ) ≤ (-3+3/500)*k by
          unfold commonFraction pairOnlyFraction at hsmall
          field_simp [hKr.ne'] at hsmall
          linarith only [hsmall,hn])
        simpa using hh
      simpa only [e,add_assoc] using missing_tests_power_upper hw.le hw' (by positivity : 0 ≤ r^3*E) hδ₀
        (mul_le_of_le_one_left hE.le (pow_le_one₀ hr.le hr₁)) le_rfl ((hδ₁ _ hn').trans (add_le_add hx le_rfl))
    · intro j i
      let n := prefixTwoRivalCount (W j) (W (rivals j).1) (W (rivals j).2) i
      obtain ⟨hN,hM⟩ := prefix_test_count_bounds W j i
      have hn' : n≤3*k := by have hi := i.isLt; omega
      let u := Real.exp (-(i.val:ℝ)/k)
      have hu : 0 ≤ u ∧ u ≤ 1 := by
        unfold u
        exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hKr.le)⟩
      have hx : Real.exp (-(n:ℝ)/k) ≤ r^2*u*E := by
        unfold r u E
        rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hM' : (i.val:ℝ)+2*k ≤ (n:ℝ)+2*(commonDates W).card+(pairDates W).card := by exact_mod_cast hM
        apply (div_le_iff₀ hKr).mpr
        unfold commonFraction pairOnlyFraction at hsmall
        field_simp [hKr.ne'] at hsmall ⊢
        push_cast
        linarith only [hM',hsmall]
      have hB : r^2*u*E ≤ E := mul_le_of_le_one_left hE.le
        ((mul_le_of_le_one_right (sq_nonneg r) hu.2).trans (pow_le_one₀ hr.le hr₁))
      simpa only [e,add_assoc] using missing_tests_power_upper hw.le hw' (by positivity : 0 ≤ r^2*u*E) hδ₀ hB
        (by decide : 2≤3) ((hδ₁ _ hn').trans (add_le_add hx le_rfl))

def smoothHeadroom (R w u : ℝ) : ℝ := (R^2+R*(1-R)*w/2)*u*(1-u)

private def headroomEvaluator (p : Fin 3 → ℝ) : ℝ := smoothHeadroom (p 0) (p 1) (p 2)

theorem uniform_plateau_headroom :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, ∀ i : Fin k,
      smoothHeadroom r 1 (Real.exp (-(i.val:ℝ)/k)) ≤ (plateauHeadroom i:ℝ)+e k := by
  obtain ⟨s,hs,hS⟩ := Schedule.uniform_survival_limit 1
  let δ (k : ℕ) := max 0 (s k)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [max_self] using (tendsto_const_nhds (x := (0:ℝ))).max hs
  let w (k : ℕ) : ℝ := Schedule.w k
  have hwLim : Tendsto w atTop (𝓝 1) := by
    simpa [w,Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)
  let a (k : ℕ) := |(Schedule.r k:ℝ)-r|+|w k-1|+δ k
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (((Schedule.tendsto_r.sub_const r).abs).add (hwLim.sub_const (1:ℝ)).abs).add hδ
  let K : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hf : Continuous headroomEvaluator := by unfold headroomEvaluator smoothHeadroom; fun_prop
  obtain ⟨e,he,hE⟩ := compact_modulus hK hf.continuousOn ha
  refine ⟨e,he,?_⟩
  filter_upwards [hS,hE,eventually_ge_atTop 2] with k hs hE hk i
  have hk' : 1 < k := hk
  let v : Fin 3 → ℝ := ![(Schedule.r k:ℝ),w k,(Schedule.u i:ℝ)]
  let u : Fin 3 → ℝ := ![r,1,Real.exp (-(i.val:ℝ)/k)]
  have hw₀ : 0 ≤ w k := by change 0 ≤ (Schedule.w k:ℝ); exact_mod_cast (Schedule.w_pos hk').le
  have hw₁ : w k ≤ 1 := by
    change (Schedule.w k:ℝ) ≤ 1
    exact_mod_cast (Schedule.w_lt_one (by omega : 0<k)).le
  have hwPower (m : ℕ) : (w k)^m ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hw₀ _,pow_le_one₀ hw₀ hw₁⟩
  have hv : v ∈ K := by
    intro j _
    fin_cases j
    · simpa [v,Schedule.r,w] using hwPower k
    · exact ⟨hw₀,hw₁⟩
    · simpa [v,Schedule.u,w] using hwPower i.val
  have hu : u ∈ K := by
    intro j _
    have hI (x : ℝ) (hx : x ≤ 0) : Real.exp x ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr hx⟩
    fin_cases j
    · exact hI (-1) (by norm_num)
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hI _ (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hDiffU : |(Schedule.u i:ℝ)-Real.exp (-(i.val:ℝ)/k)| ≤ δ k := by
    have hh := (hs i.val (by have hi := i.isLt; omega)).trans (le_max_right (0:ℝ) (s k))
    simpa only [Schedule.u,Rat.cast_pow] using hh
  have hvu : dist v u ≤ a k := by
    apply (dist_pi_le_iff (by unfold a; positivity)).mpr
    intro j
    fin_cases j <;>
      simp only [Real.dist_eq,v,u,Matrix.cons_val_zero',Matrix.cons_val_succ'] <;>
      unfold a <;>
      linarith only [hDiffU,(show 0≤δ k from le_max_left _ _),abs_nonneg ((Schedule.r k:ℝ)-r),abs_nonneg (w k-1)]
  have hh := (abs_le.mp (hE v hv u hu hvu)).1
  have hP := (Rat.cast_le (K := ℝ)).mpr (plateau_headroom_lower hk' i)
  have hD : headroomEvaluator v ≤ (plateauHeadroom i:ℝ) := by
    unfold headroomEvaluator smoothHeadroom
    change ((Schedule.r k:ℝ)^2+(Schedule.r k:ℝ)*(1-(Schedule.r k:ℝ))*(w k)/2)*
      (Schedule.u i:ℝ)*(1-(Schedule.u i:ℝ)) ≤ _
    simpa [Schedule.c,w] using hP
  change -e k ≤ headroomEvaluator v-smoothHeadroom r 1 (Real.exp (-(i.val:ℝ)/k)) at hh
  linarith only [hh,hD]

end
end SubadditiveProphet.Budgets.ThreeInventory
