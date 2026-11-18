import SubadditiveProphet.Budgets.TwoQuotaGrid

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Filter Topology
noncomputable section

private abbrev Grid (k b : ℕ) := Fin b × Fin (earlyBinSize k b)

private def gridPairs (k b : ℕ) [NeZero (earlyBinSize k b)] : Finset (Grid k b × Grid k b) :=
  univ.filter fun p => (p.1.2+p.2.2).val < finiteSelectorQuota k b p.1.1 p.2.1

private def pairEmbedding (k b : ℕ) : Grid k b × Grid k b ↪ Fin k × Fin k :=
  ⟨fun p => (earlyGrid k b p.1,earlyGrid k b p.2),fun _ _ h =>
    Prod.ext ((earlyGrid k b).injective (congrArg Prod.fst h))
      ((earlyGrid k b).injective (congrArg Prod.snd h))⟩

/-- The finite date-pair selector using the exact finite early vertices. -/
def twoDateSelector (k b : ℕ) [NeZero (earlyBinSize k b)] : Finset (Fin k × Fin k) :=
  (gridPairs k b).map (pairEmbedding k b)

theorem twoDateSelector_symm (k b : ℕ) [NeZero (earlyBinSize k b)] (i j : Fin k) :
    (i,j) ∈ twoDateSelector k b ↔ (j,i) ∈ twoDateSelector k b := by
  have h (i j : Fin k) : (i,j) ∈ twoDateSelector k b → (j,i) ∈ twoDateSelector k b := by
    intro hp
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_map.mp hp
    change (earlyGrid k b x,earlyGrid k b y) = (i,j) at he
    cases he
    refine Finset.mem_map.mpr ⟨(y,x),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,(residue_pair_selector_symm _
      (finiteSelectorQuota_symm k b) x y).mp (mem_filter.mp hxy).2⟩
  exact ⟨h i j,h j i⟩

theorem twoDateSelector_early (k b : ℕ) [NeZero (earlyBinSize k b)] {p : Fin k × Fin k}
    (hp : p ∈ twoDateSelector k b) : Schedule.early p.1 ∧ Schedule.early p.2 := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_map.mp hp
  exact ⟨earlyGrid_is_early k b x,earlyGrid_is_early k b y⟩

/-- All chosen dates paired with i in the finite selector. -/
def dateSelectorRow {k : ℕ} (P : Finset (Fin k × Fin k)) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => (i,j)∈P

private theorem dateSelectorRow_eq (k b : ℕ) [NeZero (earlyBinSize k b)] (x : Grid k b) :
    dateSelectorRow (twoDateSelector k b) (earlyGrid k b x) = selectorRow k b (finiteSelectorQuota k b) x := by
  ext j
  simp only [dateSelectorRow,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hP,hj⟩ := Finset.mem_map.mp h
    change (earlyGrid k b u,earlyGrid k b v) = (earlyGrid k b x,j) at hj
    have he := (earlyGrid k b).injective (congrArg Prod.fst hj)
    subst u
    exact Finset.mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hP).2⟩,congrArg Prod.snd hj⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨(x,v),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩

/-- Off-grid rows are empty, and on-grid rows obey the exact stage
vertex fraction. -/
theorem dateSelectorRow_bound {k b : ℕ} (hk : 1 < k) [NeZero (earlyBinSize k b)]
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (hQ : ∀ g h, finiteSelectorQuota k b g h ≤ earlyBinSize k b)
    (hRow : ∀ g, quotaRowMass k b g ≤ (finiteBinP k b g:ℝ)) (i : Fin k) :
    ((dateSelectorRow (twoDateSelector k b) i).card:ℝ)/k≤(Schedule.vertexFraction i:ℝ) := by
  classical
  by_cases h : ∃ x : Grid k b, earlyGrid k b x=i
  · obtain ⟨x,rfl⟩ := h
    rw [dateSelectorRow_eq k b x]
    exact selectorRow_mass_le_vertex hk hQ hRow x
  · have he : dateSelectorRow (twoDateSelector k b) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨⟨u,v⟩,_,huv⟩ := Finset.mem_map.mp (mem_filter.mp hj).2
      exact h ⟨u,congrArg Prod.fst huv⟩
    rw [he,card_empty,Nat.cast_zero,zero_div]
    obtain ⟨hn,hN⟩ := Schedule.normalizedBump_bounds hk hr hT i
    have hc := Schedule.c_pos hk
    exact (Schedule.vertexFraction_bounds hk i hn (hN.trans (by linarith))).1

private theorem sum_selector_first (k b : ℕ) [NeZero (earlyBinSize k b)]
    (g : Fin k → ℝ) :
    (∑ d ∈ twoDateSelector k b, g d.1) =
      ∑ x : Grid k b, ((selectorRow k b (finiteSelectorQuota k b) x).card:ℝ)*g (earlyGrid k b x) := by
  unfold twoDateSelector gridPairs
  rw [sum_map,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ y : Grid k b, if (x.2+y.2).val<finiteSelectorQuota k b x.1 y.1 then
    g (earlyGrid k b x) else 0) = _
  unfold selectorRow
  rw [card_map,←sum_filter,sum_const,nsmul_eq_mul]

/-- Exact normalized selector area, as a product of bin width and the
sum of the row masses. -/
theorem area_twoDateSelector (k b : ℕ) [NeZero (earlyBinSize k b)]
    (hQ : ∀ g h, finiteSelectorQuota k b g h ≤ earlyBinSize k b) :
    ((twoDateSelector k b).card:ℝ)/(k:ℝ)^2 =
      finiteBinWidth k b * ∑ g, quotaRowMass k b g := by
  have h := sum_selector_first k b (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simp only [selectorRow_card k b (finiteSelectorQuota k b) hQ,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [h]
  unfold finiteBinWidth quotaRowMass
  push_cast
  rw [←mul_sum,←sum_div]
  ring

/-- A finite selector's un-erased gain with the true finite stage values. -/
def finiteSelectorGain (k b : ℕ) [NeZero (earlyBinSize k b)] : ℝ :=
  r^2 * (∑ p ∈ twoDateSelector k b, (((Schedule.A p.1:ℚ):ℝ)+((Schedule.A p.2:ℚ):ℝ)-1))/(k:ℝ)^2

private def rightBinKernel (k b : ℕ) (g : Fin b) : ℝ :=
  2*((1+(Schedule.c k:ℝ))*(Schedule.r k:ℝ)*(Schedule.w k:ℝ)^((g.val+1)*earlyBinSize k b))-1

private theorem rightBinKernel_limit {b : ℕ} (hb : 0 < b) (g : Fin b) :
    Tendsto (fun k => rightBinKernel k b g) atTop (𝓝 (twoRowKernel (((g.val+1:ℕ):ℝ)*(T/(b:ℝ))))) := by
  have hc : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)
  have hGoto := bin_survival_tendsto hb (g.val+1) g.isLt
  have h := (((hc.const_add (1:ℝ)).mul Schedule.tendsto_r).mul hGoto).const_mul (2:ℝ)
  simpa [rightBinKernel,twoRowKernel,mul_assoc] using h.sub_const 1

private theorem rightBinKernel_lower {k b : ℕ} (hk : 1 < k) (x : Grid k b) :
    rightBinKernel k b x.1 ≤ 2*(Schedule.A (earlyGrid k b x):ℝ)-1 := by
  have h := Schedule.w_pos hk
  have h' : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0<k)).le
  have hn : (earlyGrid k b x).val ≤ (x.1.val+1)*earlyBinSize k b := by
    change x.2.val+earlyBinSize k b*x.1.val ≤ _
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm x.1.val]
    omega
  have hu := pow_le_pow_of_le_one h.le h' hn
  have hu' : ((Schedule.w k:ℝ)^((x.1.val+1)*earlyBinSize k b)) ≤ (Schedule.u (earlyGrid k b x):ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at h
    simpa only [Schedule.u,Rat.cast_pow] using h
  have hc : (0:ℝ) ≤ Schedule.c k := by exact_mod_cast (Schedule.c_pos hk).le
  have hr : (0:ℝ) ≤ Schedule.r k := by
    exact_mod_cast (show (0:ℚ)≤Schedule.r k from pow_nonneg (Schedule.w_pos hk).le _)
  have h := mul_le_mul_of_nonneg_left hu' (mul_nonneg (by linarith : 0≤1+(Schedule.c k:ℝ)) hr)
  unfold rightBinKernel Schedule.A Schedule.a
  push_cast
  linarith only [h,show (1+(Schedule.c k:ℝ))*((Schedule.r k:ℝ)*(Schedule.u (earlyGrid k b x):ℝ)) =
    (1+(Schedule.c k:ℝ))*(Schedule.r k:ℝ)*(Schedule.u (earlyGrid k b x):ℝ) by ring]

theorem finiteSelectorGain_lower {k b : ℕ} (hk : 1 < k) [NeZero (earlyBinSize k b)]
    (hQ : ∀ g h, finiteSelectorQuota k b g h ≤ earlyBinSize k b) :
    r^2*finiteBinWidth k b*(∑ g, quotaRowMass k b g*rightBinKernel k b g) ≤ finiteSelectorGain k b := by
  let F := twoDateSelector k b
  let A (i : Fin k) := (Schedule.A i:ℝ)
  have hF : F.map (Equiv.prodComm (Fin k) (Fin k)).toEmbedding = F := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hh,h⟩ := Finset.mem_map.mp h
      change (v,u)=(i,j) at h
      cases h
      exact (twoDateSelector_symm k b _ _).mp hh
    · intro h
      exact Finset.mem_map.mpr ⟨(j,i),(twoDateSelector_symm k b _ _).mp h,rfl⟩
  have hSwap : (∑ p∈F, A p.2) = ∑ p∈F, A p.1 := by
    conv_lhs => rw [← hF,sum_map]
    rfl
  have hKernel : (∑ p∈F, (A p.1+A p.2-1)) = ∑ p∈F, (2*A p.1-1) := by
    simp only [sum_sub_distrib,sum_add_distrib,hSwap]
    rw [← Finset.mul_sum]
    rw [mul_comm 2]
    ring
  have hL :
      (∑ g : Fin b, ((earlyBinSize k b:ℝ)*∑ h,(finiteSelectorQuota k b g h:ℝ))*rightBinKernel k b g) ≤
        ∑ p∈F, (2*A p.1-1) := by
    rw [sum_selector_first k b (fun i => 2*A i-1)]
    simp only [selectorRow_card k b (finiteSelectorQuota k b) hQ,Fintype.sum_prod_type,Nat.cast_sum]
    apply sum_le_sum
    intro g _
    rw [mul_assoc]
    have hconst (z : ℝ) : (∑ _ : Fin (earlyBinSize k b), z) = (earlyBinSize k b:ℝ)*z := by simp
    rw [← hconst]
    apply sum_le_sum
    intro u _
    exact mul_le_mul_of_nonneg_left (rightBinKernel_lower hk (g,u)) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hm : (0:ℝ) ≤ (k:ℝ)^2 := sq_nonneg _
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL hm) (sq_nonneg r)
  unfold finiteSelectorGain finiteBinWidth quotaRowMass
  change _ ≤ r^2*(∑ p∈F, (A p.1+A p.2-1))/(k:ℝ)^2
  rw [hKernel]
  rw [mul_div_assoc]
  refine le_trans (le_of_eq ?_) hh
  rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro g _
  ring

/-- The explicit lower gain of the finite date selector converges to the
certified lower rectangle gain. -/
theorem finiteSelectorLower_limit {b : ℕ} (hb : 0 < b)
    (hStep : rowLength T^2 < lowerRectangles b T rowLength (fun _ => 1)) :
    Tendsto (fun k => r^2*finiteBinWidth k b*(∑ g, quotaRowMass k b g*rightBinKernel k b g))
      atTop (𝓝 (r^2*lowerRectangles b T rowLength twoRowKernel)) := by
  have hSum := tendsto_finsetSum (univ : Finset (Fin b)) (fun g _ =>
    (quotaRowMass_limit hb hStep g).mul (rightBinKernel_limit hb g))
  have h := ((earlyBinSize_tendsto hb).const_mul (r^2)).mul hSum
  unfold lowerRectangles
  simp only [← Fin.sum_univ_eq_sum_range]
  unfold T at *
  simpa [mul_assoc, finiteBinWidth] using h


private theorem dateSelectorRow_endBound {k b : ℕ} (hk : 1 < k) [NeZero (earlyBinSize k b)]
    (hQ : ∀ g h, finiteSelectorQuota k b g h ≤ earlyBinSize k b)
    (hRow : ∀ g, quotaRowMass k b g ≤ (finiteBinP k b g:ℝ)) (i : Fin k) :
    ((dateSelectorRow (twoDateSelector k b) i).card:ℝ)/k≤(finiteEarlyP k (Schedule.expT k):ℝ) := by
  classical
  by_cases h : ∃ x : Grid k b, earlyGrid k b x=i
  · obtain ⟨x,rfl⟩ := h
    rw [dateSelectorRow_eq k b x,selectorRow_card k b (finiteSelectorQuota k b) hQ]
    push_cast
    exact (hRow x.1).trans (by exact_mod_cast finiteBinP_upper hk x.1)
  · have he : dateSelectorRow (twoDateSelector k b) i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨⟨u,v⟩,_,huv⟩ := Finset.mem_map.mp (mem_filter.mp hj).2
      exact h ⟨u,congrArg Prod.fst huv⟩
    rw [he,card_empty,Nat.cast_zero,zero_div]
    have hp : 0 < Schedule.expT k := pow_pos (Schedule.w_pos hk) _
    have hp' : Schedule.expT k ≤ 1 :=
      pow_le_one₀ (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le
    exact_mod_cast finiteEarlyP_nonneg hk hp hp'

/-- A selector with a fixed positive margin over the needed gain, an
eventual row upper bound, and a uniform area error. -/
theorem exists_finite_two_selector :
    ∃ margin : ℝ, 0 < margin ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, ∃ F : Finset (Fin k × Fin k),
        (∀ i j, (i,j)∈F ↔ (j,i)∈F) ∧
        (∀ x∈F, Schedule.early x.1 ∧ Schedule.early x.2) ∧
        (∀ i : Fin k, ((dateSelectorRow F i).card:ℝ)/k≤(Schedule.vertexFraction i:ℝ)) ∧
        (∀ i : Fin k, ((dateSelectorRow F i).card:ℝ)/k≤rowLength T+e k) ∧
        ((F.card:ℝ)/(k:ℝ)^2 ≤ earlyArea+e k) ∧
        b₂+margin ≤ r^2 * (∑ p∈F, ((Schedule.A p.1:ℝ)+(Schedule.A p.2:ℝ)-1))/(k:ℝ)^2 := by
  obtain ⟨b,hb,hStep,hGain⟩ := exists_two_selector_bins
  let L := r^2*lowerRectangles b T rowLength twoRowKernel
  let margin := (L-b₂)/2
  have hm : 0 < margin := by unfold margin L; linarith
  have hMargin : b₂+margin < L := by unfold margin; linarith
  have hEnd := finiteEarlyP_tendsto Schedule.tendsto_expT
  have hArea := finiteStepArea_limit hb
  let stepArea := lowerRectangles b T rowLength (fun _ => 1)
  let e (k : ℕ) := |finiteStepArea k b-stepArea|+|(finiteEarlyP k (Schedule.expT k):ℝ)-rowLength T|
  have he : Tendsto e atTop (𝓝 0) := by
    have hArea' : Tendsto (fun k => |finiteStepArea k b-stepArea|) atTop (𝓝 0) := by
      convert (hArea.sub_const stepArea).abs using 1
      simp [stepArea]
    have hEnd' : Tendsto (fun k => |(finiteEarlyP k (Schedule.expT k):ℝ)-rowLength T|) atTop (𝓝 0) := by
      convert (hEnd.sub_const (rowLength T)).abs using 1
      simp
    simpa [e] using hArea'.add hEnd'
  have hZero (k : ℕ) : 0 ≤ e k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ht : 0 < T := by norm_num [T]
  have hStepBound : stepArea ≤ earlyArea := by
    have h := (lowerRectangles_bounds (kernel := fun _ => (1:ℝ))
      ht hb rowLength_continuous continuous_const
      (fun s hs => rowLength_nonneg hs.1) (fun _ _ => by norm_num)
      (fun s hs t _ h => rowLength_mono hs.1 h) antitoneOn_const).1
    simpa [stepArea,earlyArea] using h
  refine ⟨margin,hm,e,he,hZero,?_⟩
  filter_upwards [eventual_quota_control hb hStep,
    (finiteSelectorLower_limit hb hStep).eventually_const_lt hMargin,
    Schedule.eventually_slice_parameters] with k hQ hLower hk
  obtain ⟨hk₁,hr,hT⟩ := hk
  obtain ⟨hm₀,hQ,hRows⟩ := hQ
  letI : NeZero (earlyBinSize k b) := ⟨hm₀.ne'⟩
  let F := twoDateSelector k b
  refine ⟨F,twoDateSelector_symm k b,fun _ h => twoDateSelector_early k b h,
    fun i => dateSelectorRow_bound hk₁ hr hT hQ (fun g => (hRows g).1) i,
    ?_,?_,?_⟩
  · intro i
    have h := dateSelectorRow_endBound hk₁ hQ (fun g => (hRows g).1) i
    have h' := le_abs_self ((finiteEarlyP k (Schedule.expT k):ℝ)-rowLength T)
    have hPos : 0 ≤ |finiteStepArea k b-stepArea| := abs_nonneg _
    dsimp [e]
    linarith only [h,h',hPos]
  · change ((twoDateSelector k b).card:ℝ)/(k:ℝ)^2 ≤ _
    rw [area_twoDateSelector k b hQ]
    have hW : 0 ≤ finiteBinWidth k b := by dsimp [finiteBinWidth]; positivity
    have hSum := sum_le_sum (s := (univ : Finset (Fin b))) (fun g _ => (hRows g).1)
    have h := mul_le_mul_of_nonneg_left hSum hW
    change finiteBinWidth k b*(∑ g,quotaRowMass k b g) ≤ finiteStepArea k b at h
    have hArea := le_abs_self (finiteStepArea k b-stepArea)
    dsimp [e]
    linarith only [h,hArea,hStepBound,abs_nonneg ((finiteEarlyP k (Schedule.expT k):ℝ)-rowLength T)]
  · exact hLower.le.trans (finiteSelectorGain_lower hk₁ hQ)

end
end SubadditiveProphet.Budgets.TwoRecords
