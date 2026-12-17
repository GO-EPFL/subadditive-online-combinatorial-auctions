import SubadditiveProphet.Refined.TwoBinReplay

namespace SubadditiveProphet.Refined.TwoBaseline

open Finset Budgets.Interval

noncomputable section

private theorem bins_ofFn (n : ℕ) : (List.range n).map (makeBin n) = List.ofFn (fun i : Fin n => makeBin n i.val) := by
  apply List.ext_getElem
  · simp
  intro i _ _
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]

def referenceX₀ {n m : ℕ} (i : Fin (n*m)) : ℝ :=
  basicRebate (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ))

def referenceX {n m : ℕ} (i : Fin (n*m)) : ℝ :=
  breakpointRebate (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ))

def referenceLoss {n m : ℕ} (e x f : ℝ) (q : Fin (n*m) → ℝ) (i : Fin (n*m)) : ℝ :=
  2 * (referenceX i - if (makeBin n (stageBin i).val).early then e*referenceX₀ i else 0) -
    2*discreteTail q i - max (-2*q i*x) (2*referenceX₀ i-f)

private theorem bin_geometry_at_stage {n m : ℕ} {i : Fin (n*m)} (hm : 0 < m)
    (hGeo : ∀ i < n, binGeometryValid n i = true) :
    let B := makeBin n (stageBin i).val
    (B.X0lo : ℝ) ≤ referenceX₀ i ∧ referenceX₀ i ≤ (B.X0hi : ℝ) ∧ referenceX i ≤ (B.Xhi : ℝ) ∧
    0 ≤ B.slopeLo ∧ (B.slopeLo : ℝ) ≤ incrementSlope B.early ((i.val:ℝ)/(n*m:ℝ)) ∧
    0 ≤ B.roomLo ∧ (B.roomLo : ℝ) ≤ incrementRoom B.early ((i.val:ℝ)/(n*m:ℝ)) := by
  let p := finProdFinEquiv.symm i
  have hp : binStage p.1 p.2 = i := finProdFinEquiv.apply_symm_apply i
  rw [← hp]
  have h := stage_predecessor_in_bin hm p.1 p.2
  simpa only [stageBin_binStage,referenceX₀,referenceX] using
    makeBin_bounds (hGeo _ p.1.isLt) h.1 h.2

private theorem referenceX₀_nonneg {n m : ℕ} (i : Fin (n*m)) : 0 ≤ referenceX₀ i := by
  let s := (i.val:ℝ)/(n*m:ℝ)
  let b := (makeBin n (stageBin i).val).early
  have hr : 0 ≤ r ∧ r ≤ 3/8 := ⟨(Real.exp_pos _).le,by linarith only [r_coarse.2]⟩
  have ha : 0 ≤ baseMass s ∧ baseMass s ≤ 3/8 := by
    have hS : 0 ≤ s := by unfold s; positivity
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS)
    exact ⟨mul_nonneg hr.1 (Real.exp_pos _).le,(mul_le_of_le_one_right hr.1 h).trans hr.2⟩
  have hf : 0 ≤ dateFactor b ∧ dateFactor b ≤ 21/16 := by cases b <;> norm_num [dateFactor,earlyFactor,window]
  have hB0 : 0 ≤ breakpointMass b s := mul_nonneg hf.1 ha.1
  have hB1 : breakpointMass b s ≤ 2 :=
    (mul_le_mul hf.2 ha.2 ha.1 (by norm_num : (0:ℝ) ≤ 21/16)).trans (by norm_num)
  change 0 ≤ r^2 * breakpointMass b s * (2-breakpointMass b s)
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hB0) (sub_nonneg.mpr hB1)

private theorem f_bound {R : Rectangle} {e z : ℝ} (he : R.x.Contains e) (hz : R.y.Contains z) :
     r^2*Real.exp (e+z) ≤ ((upperGrid (rInterval.hi^2 * (Box.dyadicExpPoint (R.x.hi + R.y.hi)).hi)):ℝ) := by
  have hr : r^2 ≤ (rInterval.hi:ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le rInterval_sound.2 _
  have hx : e+z ≤ ((R.x.hi+R.y.hi:ℚ):ℝ) := by push_cast; exact add_le_add he.2 hz.2
  have hE := (Real.exp_le_exp.mpr hx).trans (Box.dyadicExpPoint_contains _).2
  have h := (Rat.cast_le (K := ℝ)).mpr (le_upperGrid (rInterval.hi^2 * (Box.dyadicExpPoint (R.x.hi + R.y.hi)).hi))
  push_cast at h
  exact (mul_le_mul hr hE (Real.exp_pos _).le (sq_nonneg _)).trans h

private theorem early_ref_integral {n m : ℕ} (hm : 0 < m)
    (hGeo : ∀ i < n, binGeometryValid n i = true) :
    (∑ i : Fin (n*m) with (makeBin n (stageBin i).val).early = true, referenceX₀ i)/(n*m:ℝ) ≤
      ((upperGrid (((((List.ofFn fun j : Fin n => makeBin n j.val).filter Bin.early).map Bin.X0hi).sum) / n)):ℝ) := by
  classical
  let B (j : Fin n) := makeBin n j.val
  let s := (univ : Finset (Fin n)).filter (fun j => (B j).early = true)
  have hDates : (univ : Finset (Fin (n*m))).filter (fun i => stageBin i ∈ s) =
      (univ : Finset (Fin (n*m))).filter (fun i => (makeBin n (stageBin i).val).early = true) := by
    ext i
    simp [s,B]
  have h := binned_sum_upper (univ : Finset (Fin (n*m))) s referenceX₀ (fun j => ((B j).X0hi:ℝ))
    (fun i _ _ => (bin_geometry_at_stage hm hGeo (i := i)).2.1)
  rw [hDates] at h
  apply h.trans
  have hW (j : Fin n) : binWeight (univ : Finset (Fin (n*m))) j = 1/(n:ℝ) := by
    unfold binWeight
    simp only [mem_univ,filter_true,card_univ,Fintype.card_fin]
    have hM : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hN' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
    field_simp
  simp_rw [hW,one_div,← div_eq_mul_inv,← sum_div,← Rat.cast_sum]
  have hL : (((List.ofFn B).filter Bin.early).map Bin.X0hi).sum = ∑ j ∈ s, (B j).X0hi := by
    let J := List.ofFn (fun i : Fin n => i)
    have hJ : J.toFinset = univ := by ext i; simp [J]
    have hJ₀ : J.Nodup := List.nodup_ofFn.mpr Function.injective_id
    have h1 : List.ofFn B = J.map B := by rw [List.map_ofFn]; rfl
    rw [h1,List.filter_map,List.map_map, list_filter_sum_eq J hJ₀, hJ]
    rfl
  calc
    _ = (((∑ j ∈ s, (B j).X0hi)/(n:ℚ):ℚ):ℝ) := by push_cast; rfl
    _ ≤ _ := (Rat.cast_le (K := ℝ)).mpr (by rw [← hL]; exact le_upperGrid _)


/-- Finite coincidence mass in one of the two date windows. -/
def phaseMass {n m : ℕ} (E : Finset (Fin (n*m))) (b : Bool) : ℝ :=
  (((E.filter (fun i => (makeBin n (stageBin i).val).early = b)).card:ℕ):ℝ)/(n*m:ℝ)

/-- Transfer the exact checked box to a finite coincidence set on the aligned
index grid, before identifying its phase with the market's date rule. -/
theorem aligned_checker_margin {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (E : Finset (Fin (n*m))) (R : Rectangle) (te tz : ℚ)
    (hGeo : ∀ i < n, binGeometryValid n i = true) (hcheck : passesWith n ((List.range n).map (makeBin n)) R te tz = true)
    (he : R.x.Contains (phaseMass E true)) (hz : R.y.Contains (phaseMass E false))
    (helo : 0 ≤ R.x.lo) (hzlo : 0 ≤ R.y.lo) (hehi : R.x.hi ≤ 5/16) :
    let e := phaseMass E true
    let z := phaseMass E false
    let x := e+z
    let f := r^2*Real.exp x
    let qStage (i : Fin (n*m)) : ℝ := binRate (R.x.hi + R.y.hi) (makeBin n (stageBin i).val)
    let L := referenceLoss e x f qStage
    (∀ i, 0 ≤ qStage i ∧ qStage i ≤ incrementSlope (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ)) ∧
      qStage i*x ≤ incrementRoom (makeBin n (stageBin i).val).early ((i.val:ℝ)/(n*m:ℝ))) ∧
    (if x ≤ 1/16 then x/500 else complementaryCredit) ≤
      excess e z ((∑ i : Fin (n*m) with (makeBin n (stageBin i).val).early = true, referenceX₀ i)/(n*m:ℝ))
        ((∑ i ∈ E with (makeBin n (stageBin i).val).early = true, L i)/(n*m:ℝ))
        ((∑ i ∈ E with (makeBin n (stageBin i).val).early = false, L i)/(n*m:ℝ)) := by
  dsimp only
  let e := phaseMass E true
  let z := phaseMass E false
  let x := e+z
  let f := r^2*Real.exp x
  let xHi := R.x.hi+R.y.hi
  let fHi := upperGrid (rInterval.hi^2*(Box.dyadicExpPoint xHi).hi)
  let B (j : Fin n) := makeBin n j.val
  let qStage (i : Fin (n*m)) : ℝ := binRate xHi (B (stageBin i))
  let L := referenceLoss e x f qStage
  rw [bins_ofFn] at hcheck
  have hR : x ≤ (xHi:ℝ) := by unfold x xHi; push_cast; exact add_le_add he.2 hz.2
  have hR₀ : 0 ≤ xHi := add_nonneg (helo.trans (by exact_mod_cast he.1.trans he.2)) (hzlo.trans (by exact_mod_cast hz.1.trans hz.2))
  have hF : f ≤ (fHi:ℝ) := f_bound he hz
  have hRate (j : Fin n) : 0 ≤ binRate xHi (B j) ∧ binRate xHi (B j) ≤ (B j).slopeLo ∧
      binRate xHi (B j)*xHi ≤ (B j).roomLo := by
    let i := binStage j ⟨0,hm⟩
    have h := bin_geometry_at_stage hm hGeo (i := i)
    rw [show stageBin i = j from stageBin_binStage j ⟨0,hm⟩] at h
    exact binRate_feasible hR₀ le_rfl h.2.2.2.1 h.2.2.2.2.2.1
  have hRate' (i : Fin (n*m)) : 0 ≤ qStage i ∧
      qStage i ≤ incrementSlope (B (stageBin i)).early ((i.val:ℝ)/(n*m:ℝ)) ∧
      qStage i*x ≤ incrementRoom (B (stageBin i)).early ((i.val:ℝ)/(n*m:ℝ)) := by
    have h := bin_geometry_at_stage hm hGeo (i := i)
    have hq := hRate (stageBin i)
    have hq0 : 0 ≤ qStage i := by unfold qStage; exact_mod_cast hq.1
    have hqS : qStage i ≤ ((B (stageBin i)).slopeLo:ℝ) := by unfold qStage; exact_mod_cast hq.2.1
    refine ⟨hq0,hqS.trans h.2.2.2.2.1,?_⟩
    refine (mul_le_mul_of_nonneg_left hR hq0).trans ?_
    have hq' := (Rat.cast_le (K := ℝ)).mpr hq.2.2
    push_cast at hq'
    exact hq'.trans h.2.2.2.2.2.2
  refine ⟨hRate',?_⟩
  have hL (i : Fin (n*m)) : L i ≤ (checkerLoss R.x.lo xHi fHi B (stageBin i):ℝ) := by
    let p := finProdFinEquiv.symm i
    have hp : binStage p.1 p.2 = i := finProdFinEquiv.apply_symm_apply i
    have ht := checker_tail_le hm R.x.lo xHi fHi B (fun j => (hRate j).1) p.1 p.2
    rw [hp] at ht
    have hp' : stageBin i = p.1 := by rw [← hp,stageBin_binStage]
    rw [← hp'] at ht
    have h := bin_geometry_at_stage hm hGeo (i := i)
    apply binLossHi_sound h.2.2.1 h.1 he.1 helo (referenceX₀_nonneg i) (hRate (stageBin i)).1 hR hF ht
  have Hₑ := average_checkerLoss_sound hm E (e := R.x.lo) (x := xHi) (f := fHi) (t := te) B true helo
    he.1 (fun i _ _ => hL i) hn
  have H_z := average_checkerLoss_sound hm E (e := R.x.lo) (x := xHi) (f := fHi) (t := tz) B false hzlo
    hz.1 (fun i _ _ => hL i) hn
  have hfₑ : (fun a : Bool × ℚ => a.1 == true) = Prod.fst := by
    funext a
    cases a.1 <;> rfl
  have hf_z : (fun a : Bool × ℚ => a.1 == false) = (fun a => !a.1) := by
    funext a
    cases a.1 <;> rfl
  rw [hfₑ] at Hₑ
  rw [hf_z] at H_z
  have hc := boxLossCoeffs_sound helo hzlo hehi he hz (early_ref_integral hm hGeo) Hₑ H_z
  exact passesWith_sound hcheck he hz hc

end

end SubadditiveProphet.Refined.TwoBaseline
