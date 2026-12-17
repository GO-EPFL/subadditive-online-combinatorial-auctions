import SubadditiveProphet.Refined.ThreeCoverMass
import SubadditiveProphet.Construction.SurvivalLimit
import SubadditiveProphet.Refined.FourSmoothRebate

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition Construction

variable {k q : ℕ}

noncomputable def overlapLength (own rival : Construction.Path k q) (D : Finset (Fin k)) : ℝ :=
  (pairCoincidenceCount own rival D:ℝ)/k

noncomputable def commonLength (own r s : Construction.Path k q) (D : Finset (Fin k)) : ℝ :=
  (tripleCoincidenceCount own r s D:ℝ)/k

noncomputable def nominalTwoMass (own r s : Construction.Path k q) (i : Fin k) : ℝ :=
  let a := SubadditiveProphet.r*Real.exp (-((i.val:ℝ)/k))
  let l₁ := overlapLength own r (Iio i)
  let l₂ := overlapLength own s (Iio i)
  let σ := overlapLength r s univ
  let xs := commonLength own r s (Iio i)
  a*(Real.exp l₁+Real.exp l₂-SubadditiveProphet.r*Real.exp (σ+l₁+l₂-xs))

private theorem oneCount_bound (own r : Construction.Path k q) (i : Fin k) :
    prefixOneRivalCount own r i ≤ 3*k := by
  rw [prefixOneRivalCount_eq]
  have hi := i.isLt
  omega

private theorem twoCount_bound (own r s : Construction.Path k q) (i : Fin k) :
    prefixTwoRivalCount own r s i ≤ 3*k := by
  have h := prefixTwoRivalCount_eq own r s i
  have hb := priorTriple_le_leftPair own r s i
  have hi := i.isLt
  omega

private theorem real_oneCount (hk : 0 < k) (own r : Construction.Path k q) (i : Fin k) :
    Real.exp (-(prefixOneRivalCount own r i:ℝ)/k) =
      SubadditiveProphet.r*Real.exp (-((i.val:ℝ)/k))*Real.exp (overlapLength own r (Iio i)) := by
  have hb : pairCoincidenceCount own r (Iio i) ≤ k+i.val := by
    have h := card_filter_le (Iio i) (fun a => own a = r a)
    have h' : pairCoincidenceCount own r (Iio i) ≤ i.val := by simpa [pairCoincidenceCount] using h
    omega
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold SubadditiveProphet.r overlapLength
  rw [← Real.exp_add, ← Real.exp_add, prefixOneRivalCount_eq, Nat.cast_sub hb, Nat.cast_add]
  congr 1
  field_simp [hkR]
  ring

private theorem real_twoCount (hk : 0 < k) (own r s : Construction.Path k q) (i : Fin k) :
    Real.exp (-(prefixTwoRivalCount own r s i:ℝ)/k) =
      SubadditiveProphet.r*Real.exp (-((i.val:ℝ)/k))*SubadditiveProphet.r*
        Real.exp (overlapLength r s univ+overlapLength own r (Iio i)+
          overlapLength own s (Iio i)-commonLength own r s (Iio i)) := by
  have hc : (prefixTwoRivalCount own r s i:ℝ)+pairCoincidenceCount own r (Iio i)+
      pairCoincidenceCount own s (Iio i)+pairCoincidenceCount r s univ =
      (i.val:ℝ)+2*k+tripleCoincidenceCount own r s (Iio i) := by
    exact_mod_cast prefixTwoRivalCount_eq own r s i
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold SubadditiveProphet.r overlapLength commonLength
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hkR]
  linarith only [hc]

theorem nominalTwoMass_eq_exponents (hk : 0 < k) (own r s : Construction.Path k q) (i : Fin k) :
    nominalTwoMass own r s i =
      Real.exp (-(prefixOneRivalCount own r i:ℝ)/k)+
      Real.exp (-(prefixOneRivalCount own s i:ℝ)/k)-
      Real.exp (-(prefixTwoRivalCount own r s i:ℝ)/k) := by
  rw [real_oneCount hk,real_oneCount hk,real_twoCount hk]
  unfold nominalTwoMass
  ring

/-- The actual offered two-rival piece obeys the continuum expression
with an error uniform in the records and dates. -/
theorem uniform_offered_two_mass :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (r s : Construction.Path k q) (i : Fin k),
        r i ≠ R.witness i → s i ≠ R.witness i →
          |(sliceMass i (R.witness i) (offeredPiece R i (.two r s)):ℝ)-nominalTwoMass R.witness r s i|≤e k := by
  obtain ⟨η,hη,hSurv⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 3
  let e (k : ℕ) := 3*max 0 (η k)+36/(k:ℝ)
  refine ⟨e,?_,?_⟩
  · have h₁ := (((tendsto_const_nhds (x := (0:ℝ))).max hη).const_mul (3:ℝ))
    have h₂ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (36:ℝ)
    simpa [e,div_eq_mul_inv,mul_assoc] using h₁.add h₂
  · filter_upwards [hSurv,eventually_ge_atTop 1] with k hη' hk
    have he₀ : 0 ≤ max 0 (η k) := le_max_left _ _
    refine ⟨by unfold e; positivity,?_⟩
    intro q R r s i hr hs
    have h₁ := (hη' _ (oneCount_bound R.witness r i)).trans (le_max_right 0 (η k))
    have h₂ := (hη' _ (oneCount_bound R.witness s i)).trans (le_max_right 0 (η k))
    have h₃ := (hη' _ (twoCount_bound R.witness r s i)).trans (le_max_right 0 (η k))
    rw [nominalTwoMass_eq_exponents hk]
    have hm := (Rat.cast_le (K:=ℝ)).mpr (offered_two_mass_approx R r s i hr hs)
    push_cast at hm
    have hA := abs_le.mp hm
    have hB := abs_le.mp h₁
    have hC := abs_le.mp h₂
    have hD := abs_le.mp h₃
    simp only [neg_div] at hA hB hC hD ⊢
    unfold e
    apply abs_le.mpr
    simp only [div_eq_mul_inv] at *
    exact ⟨by linarith only [hA.1,hB.1,hC.1,hD.2],
      by linarith only [hA.2,hB.2,hC.2,hD.1]⟩


private theorem exp_lipschitz_nonpos {x y : ℝ} (hy : y ≤ 0) (hxy : x ≤ y) :
    |Real.exp y-Real.exp x| ≤ y-x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
  have hExp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [← Real.exp_add,show y+(x-y)=x by ring] at hExp
  have hProd := mul_le_of_le_one_left (sub_nonneg.mpr hxy) (Real.exp_le_one_iff.mpr hy)
  nlinarith only [hExp,hProd]

/-- Removing the one to three selected Bernoulli hits from the exponent
costs only a uniform mesh error. -/
theorem uniform_survival_with_removed_tests :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ n ≤ 3*k, ∀ d ≤ 3,
        |(SubadditiveProphet.Schedule.w k:ℝ)^(n-d)-Real.exp (-(n:ℝ)/k)| ≤ e k := by
  obtain ⟨η,hη,hS⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 3
  let e (k : ℕ) := max 0 (η k)+3/(k:ℝ)
  refine ⟨e,?_,?_⟩
  · have h₁ := (tendsto_const_nhds (x := (0:ℝ))).max hη
    have h₂ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3:ℝ)
    simpa [e,div_eq_mul_inv,mul_assoc] using h₁.add h₂
  · filter_upwards [hS,eventually_ge_atTop 1] with k hS' hk
    have hkR : (0:ℝ)<k := by exact_mod_cast hk
    refine ⟨by unfold e; positivity,?_⟩
    intro n hn d hd
    have h := (hS' (n-d) (by omega)).trans (le_max_right 0 (η k))
    have hle : -(n:ℝ)/k ≤ -((n-d:ℕ):ℝ)/k := by
      exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast Nat.sub_le n d)) hkR.le
    have hExp := exp_lipschitz_nonpos
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hkR.le) hle
    have hCount : (n:ℝ)-((n-d:ℕ):ℝ) ≤ d := by
      have hc : n ≤ (n-d)+d := by omega
      have hc' : (n:ℝ) ≤ ((n-d:ℕ):ℝ)+(d:ℝ) := by exact_mod_cast hc
      linarith only [hc']
    have hRound : -((n-d:ℕ):ℝ)/k-(-(n:ℝ)/k) ≤ (3:ℝ)/k := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith only [hCount,show (d:ℝ)≤3 by exact_mod_cast hd]) hkR.le
    exact (abs_sub_le _ (Real.exp (-((n-d:ℕ):ℝ)/k)) _).trans (add_le_add h (hExp.trans hRound))


/-- Transfers any stage's mass lower bound to its actual refined menu
rebate using the continuum breakpoint and survival factor. -/
theorem uniform_offer_rebate_comparison :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (i : Fin k) (p : Refined.RivalPiece k q)
        (target err : ℝ), 0 ≤ err →
        target-err ≤ (sliceMass i (R.witness i) (offeredPiece R i p):ℝ) →
        let s : ℝ := i.val/(k:ℝ)
        let b := fourDateFactor (decide (Schedule.early i))*(r*Real.exp (-s))
        let ρ := r*Real.exp s
        ρ*cappedRebate b target-e k-err ≤ (effectiveRebate i (R.witness i) (offeredPiece R i p):ℝ) := by
  obtain ⟨e,he,hE⟩ := smoothRebate_uniform
  refine ⟨fun k => max 0 (e k),by simpa using (tendsto_const_nhds (x := (0:ℝ))).max he,?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  refine ⟨le_max_left _ _,?_⟩
  intro q R i p target err hErr hMass
  let s : ℝ := i.val/(k:ℝ)
  let V := fourDateFactor (decide (Schedule.early i))
  let b := V*(r*Real.exp (-s))
  let ρ := r*Real.exp s
  let m : ℝ := sliceMass i (R.witness i) (offeredPiece R i p)
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hs : s ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨by unfold s; positivity,(div_le_one hkR).mpr (by exact_mod_cast i.isLt.le)⟩
  have hρ : ρ ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold ρ r; positivity,?_⟩
    unfold ρ r
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hs.2])
  have hV : V ∈ Set.Icc (0:ℝ) (21/16) := by
    unfold V fourDateFactor
    split_ifs <;> norm_num [earlyFactor,window]
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r ≤ 3/8 := by linarith only [r_coarse.2]
  have hb : b ∈ Set.Icc (0:ℝ) 1 := by
    have ha := mul_le_of_le_one_right hr0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
    have h := mul_le_mul hV.2 (ha.trans hr1) (by positivity : 0 ≤ r*Real.exp (-s))
      (by norm_num : (0:ℝ) ≤ 21/16)
    exact ⟨mul_nonneg hV.1 (mul_nonneg hr0 (Real.exp_pos _).le),by unfold b; linarith only [h]⟩
  have hSlice : offeredPiece R i p ⊆ slice (R.witness i) i :=
    fun x hx => mem_slice.mpr ((mem_offeredPiece R i p x).mp hx).1
  have hDen : (0:ℝ)<(slice (R.witness i) i).card := by
    exact_mod_cast card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩
  have hm01 : m ∈ Set.Icc (0:ℝ) 1 := by
    unfold m sliceMass
    push_cast
    exact ⟨by positivity,(div_le_one hDen).mpr (by exact_mod_cast card_le_card hSlice)⟩
  have hLower := (hE' i).1 m hm01
  change ρ*cappedRebate b m-e k ≤ _ at hLower
  rw [effective_rebate_cast]
  have hM : target ≤ m+err := by linarith only [hMass]
  have hMon := TwoBaseline.cappedRebate_mono hb.1 hb.2 hM
  have hLip := TwoBaseline.cappedRebate_lipschitz hb.1 hb.2 (le_add_of_nonneg_right (a := m) hErr)
  have hSlope : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
  have hPay := mul_le_of_le_one_left hErr hSlope
  have hScaled := mul_le_mul_of_nonneg_left (hMon.trans hLip) hρ.1
  change ρ*cappedRebate b target-max 0 (e k)-err ≤ _
  nlinarith only [hScaled,mul_le_mul_of_nonneg_left hPay hρ.1,hLower,
    le_max_right 0 (e k),mul_le_of_le_one_left hErr hρ.2]


/-- At a clean date the selected two-date offer retains the ordinary
two-rival mass and earns the sole-hit section mass. -/
theorem uniform_offered_twoDates_mass_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (r₁ r₂ : Construction.Path k q) (i : Fin k)
        (F : Finset (Fin k × Fin k)),
        r₁ i ≠ R.witness i → r₂ i ≠ R.witness i →
        (∀ p ∈ F, (Function.Injective fun j : Fin 3 => (![R.witness,r₁,r₂] j) p.1) ∧
          (Function.Injective fun j : Fin 3 => (![R.witness,r₁,r₂] j) p.2)) →
        nominalTwoMass R.witness r₁ r₂ i+
          ((F.card:ℝ)/(k:ℝ)^2)*(r^2*Real.exp (-((i.val:ℝ)/k)))-e k ≤
          (sliceMass i (R.witness i) (offeredPiece R i (.twoDates r₁ r₂ F)):ℝ) := by
  obtain ⟨e,he,hE⟩ := uniform_survival_with_removed_tests
  let δ (k : ℕ) := 4*e k+48/(k:ℝ)
  refine ⟨δ,?_,?_⟩
  · have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (48:ℝ)
    simpa [δ,div_eq_mul_inv] using (he.const_mul (4:ℝ)).add h
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨by unfold δ; positivity [hE'.1],?_⟩
  intro q R r₁ r₂ i F hr₁ hr₂ hClean
  let own := R.witness
  let n₁ := prefixOneRivalCount own r₁ i
  let n₂ := prefixOneRivalCount own r₂ i
  let n := prefixTwoRivalCount own r₁ r₂ i
  let wK : ℝ := SubadditiveProphet.Schedule.w k
  let D : ℝ := (F.card:ℝ)/(k:ℝ)^2
  let A : ℝ := r^2*Real.exp (-((i.val:ℝ)/k))
  let m : ℝ := sliceMass i (R.witness i) (offeredPiece R i (.twoDates r₁ r₂ F))
  have hD : 0 ≤ D ∧ D ≤ 1 := by
    have hF := card_le_univ F
    rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at hF
    exact ⟨by unfold D; positivity,(div_le_one (sq_pos_of_pos hkR)).mpr (by exact_mod_cast hF)⟩
  have h₁ := abs_le.mp (hE'.2 n₁ (oneCount_bound own r₁ i) 0 (by decide))
  have h₂ := abs_le.mp (hE'.2 n₂ (oneCount_bound own r₂ i) 0 (by decide))
  have h₃ := abs_le.mp (hE'.2 n (twoCount_bound own r₁ r₂ i) 0 (by decide))
  have hBase : nominalTwoMass own r₁ r₂ i-3*e k ≤ wK^n₁+wK^n₂-wK^n := by
    rw [nominalTwoMass_eq_exponents hk]
    simp only [Nat.sub_zero] at h₁ h₂ h₃
    dsimp only [wK,n₁,n₂,n] at h₁ h₂ h₃ ⊢
    linarith only [h₁.1,h₂.1,h₃.2]
  have hN : n ≤ 2*k+i.val := by
    have hC := prefixTwoRivalCount_eq own r₁ r₂ i
    have hO := priorTriple_le_leftPair own r₁ r₂ i
    dsimp only [n]
    omega
  have hA : A ≤ Real.exp (-(n:ℝ)/k) := by
    unfold A r
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hN' : (n:ℝ) ≤ 2*k+i.val := by exact_mod_cast hN
    rw [le_div_iff₀ hkR]
    field_simp [hkR.ne']
    norm_num only [Nat.cast_ofNat]
    linarith only [hN']
  have hE := (abs_le.mp (hE'.2 n (twoCount_bound own r₁ r₂ i) 2 (by decide))).1
  have hAdded : D*A-e k ≤ D*wK^(n-2) := by
    have h' : A-e k ≤ wK^(n-2) := by
      change -e k ≤ wK^(n-2)-_ at hE
      linarith only [hA,hE]
    have hm' := mul_le_mul_of_nonneg_left h' hD.1
    have hPay := mul_le_of_le_one_left hE'.1 hD.2
    nlinarith only [hm',hPay]
  have hMass := (Rat.cast_le (K:=ℝ)).mpr (offered_twoDates_mass_approx R r₁ r₂ i F hr₁ hr₂ hClean)
  push_cast at hMass
  have hDM : (F.card:ℝ)*(1/(k:ℝ))^2 = D := by unfold D; ring
  rw [hDM] at hMass
  have hM := (abs_le.mp hMass).1
  change -(48/(k:ℝ)) ≤ m-(wK^n₁+wK^n₂-wK^n+D*wK^(n-2)) at hM
  change nominalTwoMass own r₁ r₂ i+D*A-δ k ≤ m
  unfold δ
  linarith only [hBase,hAdded,hM]


/-- The shared extension's miss tests merge at least the old unanimous
dates, even though the current shared hit is fixed. -/
theorem shared_extension_test_count (own shared other : Construction.Path k q) (i : Fin k)
    (E : Finset (Fin k)) (hi : i ∉ E) (he : ∀ d ∈ E, shared d = other d) :
    maskedTestCount univ ![own,shared,other] (sharedPairDates i)+E.card ≤ 2*k+i.val := by
  classical
  have hI : Iio i ∩ (univ.erase i) = Iio i :=
    inter_eq_left.mpr (fun _ h => mem_erase.mpr ⟨(mem_Iio.mp h).ne,mem_univ _⟩)
  have hC := maskedTestCount_three own shared other (Iio i) (univ.erase i) univ
  simp only [hI,inter_univ,Fin.card_Iio,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hC
  have hTriple := priorTriple_le_leftPair own shared other i
  have hPair : E.card ≤ pairCoincidenceCount shared other (univ.erase i) := by
    apply card_le_card
    intro d hd
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,he d hd⟩
    rintro rfl
    exact hi hd
  unfold sharedPairDates
  omega

/-- The mixed-date offer earns the mass of the ordinary singleton miss
as well as the shared extension. The extra mass receives the unanimous
overlap factor. -/
theorem uniform_offered_mixed_pair_mass_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (shared other : Construction.Path k q)
        (i : Fin k) (E F : Finset (Fin k)),
        other i ≠ R.witness i → i ∉ E → (∀ d ∈ E, shared d = other d) →
        (∀ d ∈ F, Function.Injective fun j : Fin 3 => (![R.witness,shared,other] j) d) →
        let a := r*Real.exp (-((i.val:ℝ)/k))
        a*Real.exp (overlapLength R.witness other (Iio i)) +
          ((F.card:ℝ)/k)*(a*r*Real.exp ((E.card:ℝ)/k))-e k ≤
          (sliceMass i (R.witness i) (offeredPiece R i (.sharedAndOneDate shared other F)):ℝ) := by
  obtain ⟨e,he,hE⟩ := uniform_survival_with_removed_tests
  let δ (k : ℕ) := 2*e k+24/(k:ℝ)
  refine ⟨δ,?_,?_⟩
  · have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (24:ℝ)
    simpa [δ,div_eq_mul_inv] using (he.const_mul (2:ℝ)).add h
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨by unfold δ; positivity [hE'.1],?_⟩
  intro q R shared other i E F ho hi hEs hClean
  let own := R.witness
  let n₁ := prefixOneRivalCount own other i
  let n := maskedTestCount univ ![own,shared,other] (sharedPairDates i)
  let wK : ℝ := SubadditiveProphet.Schedule.w k
  let D : ℝ := (F.card:ℝ)/k
  let a := r*Real.exp (-((i.val:ℝ)/k))
  let A : ℝ := a*r*Real.exp ((E.card:ℝ)/k)
  let m : ℝ := sliceMass i (R.witness i) (offeredPiece R i (.sharedAndOneDate shared other F))
  have hD : 0 ≤ D ∧ D ≤ 1 := by
    have hF := card_le_univ F
    rw [Fintype.card_fin] at hF
    exact ⟨by unfold D; positivity,(div_le_one hkR).mpr (by exact_mod_cast hF)⟩
  have hCount := shared_extension_test_count own shared other i E hi hEs
  have hN : n ≤ 3*k := by
    have hi' := i.isLt
    dsimp only [n]
    omega
  have hE₁ := (abs_le.mp (hE'.2 n₁ (oneCount_bound own other i) 0 (by decide))).1
  have hE₂ := (abs_le.mp (hE'.2 n hN 1 (by decide))).1
  rw [Nat.sub_zero,real_oneCount hk] at hE₁
  have hA : A ≤ Real.exp (-(n:ℝ)/k) := by
    unfold A a r
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hCount' : (n:ℝ)+E.card ≤ 2*k+i.val := by exact_mod_cast hCount
    rw [le_div_iff₀ hkR]
    field_simp [hkR.ne']
    linarith only [hCount']
  have hAdded : D*A-e k ≤ D*wK^(n-1) := by
    have h' : A-e k ≤ wK^(n-1) := by
      change -e k ≤ wK^(n-1)-_ at hE₂
      linarith only [hA,hE₂]
    have hm' := mul_le_mul_of_nonneg_left h' hD.1
    have hPay := mul_le_of_le_one_left hE'.1 hD.2
    nlinarith only [hm',hPay]
  have hMass := (Rat.cast_le (K:=ℝ)).mpr (offered_sharedAndOne_mass_approx R shared other i F ho hClean)
  push_cast at hMass
  rw [mul_one_div] at hMass
  have hM := (abs_le.mp hMass).1
  change -(24/(k:ℝ)) ≤ m-(wK^n₁+D*wK^(n-1)) at hM
  change -e k ≤ wK^n₁-a*Real.exp (overlapLength own other (Iio i)) at hE₁
  change a*Real.exp (overlapLength own other (Iio i))+D*A-δ k ≤ m
  unfold δ
  linarith only [hE₁,hAdded,hM]


theorem uniform_offered_one_mass :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (r₁ : Construction.Path k q) (i : Fin k),
        r₁ i ≠ R.witness i →
        |(sliceMass i (R.witness i) (offeredPiece R i (.one r₁)):ℝ)-
          r*Real.exp (-((i.val:ℝ)/k))*Real.exp (overlapLength R.witness r₁ (Iio i))|≤e k := by
  obtain ⟨e,he,hE⟩ := uniform_survival_with_removed_tests
  let δ (k : ℕ) := 12/(k:ℝ)+e k
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (12:ℝ)
  refine ⟨δ,by simpa [δ,div_eq_mul_inv] using h.add he,?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  refine ⟨by unfold δ; positivity [hE'.1],?_⟩
  intro q R r₁ i hr₁
  have hExp := hE'.2 _ (oneCount_bound R.witness r₁ i) 0 (by decide)
  rw [Nat.sub_zero,real_oneCount hk] at hExp
  have hMass := (Rat.cast_le (K:=ℝ)).mpr (offered_one_mass_approx R r₁ i hr₁)
  push_cast at hMass
  exact (abs_sub_le _ _ _).trans (add_le_add hMass hExp)

noncomputable def nominalSharedMass (own r₁ r₂ : Construction.Path k q) (i : Fin k) : ℝ :=
  let l₁ := overlapLength own r₁ (Iio i)
  let l₂ := overlapLength own r₂ (Iio i)
  let σ := overlapLength r₁ r₂ univ
  let xs := commonLength own r₁ r₂ (Iio i)
  r^2*Real.exp (-((i.val:ℝ)/k))*Real.exp (σ+l₁+l₂-xs)

/-- An actual synchronous offer, with either one or two shared rivals,
has the shared-column continuum mass. Repeating one rival is allowed and
gives the unanimous pair's two one-rival pieces. -/
theorem uniform_offered_shared_mass :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
      0 ≤ e k ∧ ∀ (q : ℕ) (R : SalesRecord k q) (r₁ r₂ : Construction.Path k q) (i : Fin k),
        r₁ i = r₂ i →
        |(sliceMass i (R.witness i) (offeredPiece R i (.sameColumn r₁ r₂)):ℝ)-
          nominalSharedMass R.witness r₁ r₂ i|≤e k := by
  obtain ⟨e,he,hE⟩ := uniform_survival_with_removed_tests
  let δ (k : ℕ) := 12/(k:ℝ)+e k
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (12:ℝ)
  refine ⟨δ,by simpa [δ,div_eq_mul_inv] using h.add he,?_⟩
  filter_upwards [hE,eventually_ge_atTop 1] with k hE' hk
  refine ⟨by unfold δ; positivity [hE'.1],?_⟩
  intro q R r₁ r₂ i hr
  have hCount := synchronousRivalsCount_eq R.witness r₁ r₂ i hr
  have hExp := hE'.2 _ (twoCount_bound R.witness r₁ r₂ i) 1 (by decide)
  rw [← hCount,Nat.add_sub_cancel, hCount,real_twoCount hk] at hExp
  have hNom : r*Real.exp (-((i.val:ℝ)/k))*r*
      Real.exp (overlapLength r₁ r₂ univ+overlapLength R.witness r₁ (Iio i)+
          overlapLength R.witness r₂ (Iio i)-commonLength R.witness r₁ r₂ (Iio i)) =
      nominalSharedMass R.witness r₁ r₂ i := by unfold nominalSharedMass; ring
  rw [hNom] at hExp
  have hMass := (Rat.cast_le (K:=ℝ)).mpr (offered_shared_mass_approx R r₁ r₂ i)
  push_cast at hMass
  exact (abs_sub_le _ _ _).trans (add_le_add hMass hExp)

end SubadditiveProphet.Refined.ThreeRecords
