import SubadditiveProphet.Refined.FourSmoothRebate
import SubadditiveProphet.Refined.FourPairMass
import SubadditiveProphet.Refined.BasicBudget

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology
open Construction (sliceMass pairCoincidenceCount RealizesInventoryPiece)

noncomputable section

private theorem rebate_le_best_with_error {ι : Type} {k q : ℕ}
    {J : Finset ι} {W : ι → Construction.Path k q} {j : ι} {i : Fin k}
    {B : Finset (Good k q)} (hB : admissibleBasicPiece J W j i B)
    {R b m e u : ℝ} (hR : R ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hApprox : ∀ v ∈ Set.Icc (0:ℝ) 1, R*cappedRebate b v-e ≤
      (SubadditiveProphet.Schedule.lam i:ℝ)*cappedRebate (Schedule.breakpoint i:ℝ) v)
    (hu : 0 ≤ u) (hMass : m-u ≤ (sliceMass i (W j i) B:ℝ)) :
    R*cappedRebate b m-e-u ≤ (bestBasicRebate J W j i:ℝ) := by
  let m' : ℝ := sliceMass i (W j i) B
  let b' : ℝ := Schedule.breakpoint i
  have hSlice : B ⊆ slice (W j i) i := by
    obtain ⟨p,_,_,hP⟩ := hB
    exact fun x hx => mem_slice.mpr ((hP x).mp hx).1
  have hm' : m' ∈ Set.Icc 0 1 := by
    unfold m' sliceMass
    push_cast
    have hD : 0 < ((slice (W j i) i).card:ℝ) := Nat.cast_pos.mpr
      (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
    exact ⟨by positivity,(div_le_one hD).mpr (Nat.cast_le.mpr (card_le_card hSlice))⟩
  have hRebate : (effectiveRebate i (W j i) B:ℝ) =
      (SubadditiveProphet.Schedule.lam i:ℝ)*cappedRebate b' m' := by
    have hNorm : (Schedule.normalizedRebate i (sliceMass i (W j i) B):ℝ) = cappedRebate b' m' := by
      unfold Schedule.normalizedRebate Schedule.plateau cappedRebate b' m'
      push_cast
      rfl
    change ((SubadditiveProphet.Schedule.lam i *
      min (Schedule.normalizedRebate i (sliceMass i (W j i) B)) (sliceMass i (W j i) B) : ℚ):ℝ) = _
    rw [Rat.cast_mul,Rat.cast_min,hNorm]
    have hmax : cappedRebate b' m' ≤ m' :=
      (cappedRebate_le_tangent b' m').trans
        (mul_le_of_le_one_left hm'.1 (by nlinarith only [sq_nonneg (1-b')]))
    rw [min_eq_left hmax]
  have hBound := hApprox m' hm'
  have hM : m ≤ m'+u := by linarith only [hMass]
  have hMono := TwoBaseline.cappedRebate_mono hb.1 hb.2 hM
  have hLip := TwoBaseline.cappedRebate_lipschitz hb.1 hb.2 (le_add_of_nonneg_right hu : m' ≤ m'+u)
  have hF : cappedRebate b m ≤ cappedRebate b m'+u := by
    have h := mul_le_of_le_one_left hu (show b*(2-b) ≤ 1 by nlinarith only [sq_nonneg (1-b)])
    linarith only [hMono,hLip,h]
  have h := mul_le_mul_of_nonneg_left hF hR.1
  have hBest := (Rat.cast_le (K := ℝ)).mpr (offeredBasic_le_best hB)
  rw [hRebate] at hBest
  linarith only [h,hBound,hBest,mul_le_of_le_one_left hu hR.2]

/-- Two admissible rivals earn the baseline and the pair premium. If there
is a third rival at a matching date, the same offered union also earns the
certified rate for that bin. -/
theorem uniform_four_slot_rebate_lower :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, 12/(k:ℝ) ≤ err k ∧
      ∀ (q : ℕ) (ι : Type) (J : Finset ι) (W : ι → Construction.Path k q)
        (j l m : ι) (i : Fin k) (d : ℕ), l ∈ J → m ∈ J →
        W l i ≠ W j i → W m i ≠ W j i → d ≤ i.val →
        d ≤ Construction.tripleCoincidenceCount (W j) (W l) (W m) (Iio i) →
        let early : Bool := decide (Schedule.early i)
        let s : ℝ := i.val/(k:ℝ)
        let σ : ℝ := (pairCoincidenceCount (W l) (W m) univ : ℝ)/k
        let payoff := (Schedule.overlapBasicRebate i d:ℝ)+
          r^3*fourPremiumFactor early*Real.exp (-s)*(1-r*Real.exp σ)
        (payoff-err k ≤ (bestBasicRebate J W j i:ℝ)) ∧
        ∀ (n : ι) (z : ℝ) (bin : Fin 16), n ∈ J → W n i ≠ W j i →
          (d:ℝ)/k ≤ z →
          (pairCoincidenceCount (W l) (W j) univ:ℝ)/k ≤ z →
          (pairCoincidenceCount (W m) (W j) univ:ℝ)/k ≤ z →
          (pairCoincidenceCount (W l) (W n) univ:ℝ)/k ≤ z →
          (pairCoincidenceCount (W m) (W n) univ:ℝ)/k ≤ z →
          (if early then s ≤ window else window ≤ s) →
          (bin.val < 5 ↔ early = true) →
          (bin.val:ℝ)/16 ≤ s → s ≤ (bin.val+1:ℝ)/16 →
          payoff+r^3*thirdRate z bin-err k ≤ (bestBasicRebate J W j i:ℝ) := by
  classical
  obtain ⟨e,hE,hE'⟩ := smoothRebate_uniform
  obtain ⟨e₂,hE₂,hE₂'⟩ := uniform_fourPair_lower
  obtain ⟨e₃,hE₃,hE₃'⟩ := uniform_thirdRivalIncrement_lower
  have hE₀ : Tendsto (fun k : ℕ => 12/(k:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 12
  let err (k : ℕ) := 2*|e k|+|e₂ k|+|e₃ k|+12/(k:ℝ)
  refine ⟨err,by simpa only [err,abs_zero,mul_zero,add_zero] using
    (((hE.abs.const_mul 2).add hE₂.abs).add hE₃.abs).add hE₀,?_⟩
  filter_upwards [hE',hE₂',hE₃',eventually_ge_atTop 2] with k hE hP hT hk
  refine ⟨?_,?_⟩
  · unfold err
    linarith only [abs_nonneg (e k),abs_nonneg (e₂ k),abs_nonneg (e₃ k)]
  intro q ι J W j l m i d hl hm hlj hmj hd htr
  dsimp only
  let early : Bool := decide (Schedule.early i)
  let s : ℝ := i.val/(k:ℝ)
  let a := r*Real.exp (-s)
  let b := fourDateFactor early*a
  let R := r*Real.exp s
  let σ : ℝ := (pairCoincidenceCount (W l) (W m) univ : ℝ)/k
  let L := (d:ℝ)/k
  let c₀ := R*(b*(2-b)*a)+unanimousSlope*r^3*Real.exp (-s)*L
  let prem := r^3*fourPremiumFactor early*Real.exp (-s)*(1-r*Real.exp σ)
  let payoff := (Schedule.overlapBasicRebate i d:ℝ)+prem
  let F : SalesRecord k q := ⟨W j,fun _ => ∅,fun _ => empty_subset _,fun _ _ _ => by simp⟩
  let piece (p : RivalPiece k q) : Finset (Good k q) :=
    univ.filter (fun x => x (W j i) = i ∧ Construction.predecessors (W j) i x ∧ p.accepts i x)
  let B₂ := piece (.two (W l) (W m))
  have hReal (p : RivalPiece k q) (x : Good k q) :
      x ∈ piece p ↔ x (W j i) = i ∧ Construction.predecessors (W j) i x ∧ p.accepts i x := by
    simp only [piece,mem_filter,mem_univ,true_and]
  have hReal₂ : RealizesInventoryPiece F i (.two (W l) (W m)) B₂ :=
    fun x => hReal _ x
  have hB₂ : admissibleBasicPiece J W j i B₂ :=
    ⟨.two (W l) (W m),⟨⟨l,hl,rfl⟩,⟨m,hm,rfl⟩⟩,⟨hlj,hmj⟩,hReal _⟩
  have hM₂ : fourPairMass s σ L-e₂ k ≤ (sliceMass i (W j i) B₂:ℝ) := by
    simpa only [fourPairMass,s,σ,L,unanimousSlope,neg_div] using
      hP q F (W l) (W m) i B₂ d hlj hmj hReal₂ htr
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; positivity,(div_le_one hkR).mpr (by exact_mod_cast i.isLt.le)⟩
  have hR : R ∈ Set.Icc 0 1 := by
    refine ⟨mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le,?_⟩
    unfold R r
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hs.2])
  have hb : b ∈ Set.Icc 0 1 := by
    have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have ha' : a ≤ r := mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1))
    have hv : fourDateFactor early ∈ Set.Icc 0 2 := by
      cases early <;> norm_num [Set.mem_Icc,fourDateFactor,earlyFactor,window]
    exact ⟨mul_nonneg hv.1 ha,(mul_le_mul hv.2 ha' ha (by norm_num)).trans (by linarith only [r_coarse.2])⟩
  have hσ : σ ≤ 1 := by
    unfold σ
    exact (div_le_one hkR).mpr (by exact_mod_cast (show pairCoincidenceCount (W l) (W m) univ ≤ k from
      (card_filter_le ..).trans_eq (by simp)))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLs : L ≤ s := div_le_div_of_nonneg_right (by exact_mod_cast hd) hkR.le
  have hLσ : L ≤ σ := by
    apply div_le_div_of_nonneg_right _ hkR.le
    apply Nat.cast_le.mpr
    apply htr.trans
    apply card_le_card
    intro x hx
    have he := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,he.1.symm.trans he.2⟩
  have hCompare : (Schedule.overlapBasicRebate i d:ℝ) ≤ c₀+e k := (hE i).2 d hd
  have hPay : c₀+prem ≤ R*cappedRebate b (fourPairMass s σ L) := by
    exact fourPair_nominal_rebate_lower early hs.1 hσ hL hLs hLσ
  have hUniform : ∀ v ∈ Set.Icc (0:ℝ) 1,
      R*cappedRebate b v-e k ≤ (SubadditiveProphet.Schedule.lam i:ℝ)*cappedRebate (Schedule.breakpoint i:ℝ) v :=
    (hE i).1
  have hkErr : 0 ≤ 12/(k:ℝ) := by positivity
  refine ⟨?_,?_⟩
  · have hMass : fourPairMass s σ L-|e₂ k| ≤ (sliceMass i (W j i) B₂:ℝ) := by
      linarith only [hM₂,le_abs_self (e₂ k)]
    have h := rebate_le_best_with_error hB₂ hR hb hUniform (abs_nonneg (e₂ k)) hMass
    change payoff-err k ≤ _
    unfold payoff err
    linarith only [h,hPay,hCompare,le_abs_self (e k),abs_nonneg (e₃ k),hkErr]
  · intro n z bin hn hnj hLz h₁ h₂ h₃ h₄ hDate hBin ha' hb''
    let B₃ := piece (.three (W l) (W m) (W n))
    have hB₃ : admissibleBasicPiece J W j i B₃ :=
      ⟨.three (W l) (W m) (W n),⟨⟨l,hl,rfl⟩,⟨m,hm,rfl⟩,⟨n,hn,rfl⟩⟩,⟨hlj,hmj,hnj⟩,hReal _⟩
    have hSplit := congrArg (fun x : ℚ => (x:ℝ)) (triple_mass_eq_pair_add_increment
      (W j) (W l) (W m) (W n) i (hReal _) (hReal _))
    push_cast at hSplit
    have hExtra := hT q (W j) (W l) (W m) (W n) i z hlj hmj hnj h₁ h₂ h₃ h₄
    rw [neg_div] at hExtra
    change a*thirdMass z-e₃ k ≤ _ at hExtra
    have hMass : fourPairMass s σ L+a*thirdMass z-(|e₂ k|+|e₃ k|) ≤ (sliceMass i (W j i) B₃:ℝ) := by
      linarith only [hM₂,hExtra,hSplit,le_abs_self (e₂ k),le_abs_self (e₃ k)]
    have hh := rebate_le_best_with_error hB₃ hR hb hUniform
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) hMass
    have hExtraPay := fourThird_nominal_rebate_lower early bin hs.1 hL hLs hLσ hLz hDate hBin ha' hb''
    change payoff+r^3*thirdRate z bin-err k ≤ _
    unfold payoff err
    change R*cappedRebate b (fourPairMass s σ L)+r^3*thirdRate z bin ≤
      R*cappedRebate b (fourPairMass s σ L+a*thirdMass z) at hExtraPay
    linarith only [hCompare,hPay,hExtraPay,hh,le_abs_self (e k),hkErr]

end
end SubadditiveProphet.Refined
