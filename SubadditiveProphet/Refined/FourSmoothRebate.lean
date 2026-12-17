import SubadditiveProphet.Refined.FourLocalRebate
import SubadditiveProphet.Refined.UnanimousRebate

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology

noncomputable section

private theorem cappedRebate_change_breakpoint {a b m : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) :
    cappedRebate a m ≤ cappedRebate b m+12*|a-b| := by
  let e := |a-b|
  have he : 0 ≤ e := abs_nonneg _
  have hab : a-b ≤ e := le_abs_self _
  have hba : b-a ≤ e := by unfold e; rw [abs_sub_comm]; exact le_abs_self _
  have hsum : 0 ≤ a+b ∧ a+b ≤ 2 := ⟨add_nonneg ha.1 hb.1,by linarith only [ha.2,hb.2]⟩
  have hq : 0 ≤ a^2+a*b+b^2 ∧ a^2+a*b+b^2 ≤ 3 := by
    refine ⟨add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg ha.1 hb.1)) (sq_nonneg _),?_⟩
    have h₁ := mul_le_of_le_one_left ha.1 ha.2
    have h₂ := mul_le_of_le_one_left hb.1 hb.2
    have h₃ := mul_le_of_le_one_left hb.1 ha.2
    nlinarith only [h₁,h₂,h₃,ha.2,hb.2]
  have h₂ : a^2-b^2 ≤ 2*e := by
    calc
      _ = (a-b)*(a+b) := by ring
      _ ≤ e*(a+b) := mul_le_mul_of_nonneg_right hab hsum.1
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hsum.2 he]
  have h₂' : b^2-a^2 ≤ 2*e := by
    calc
      _ = (b-a)*(a+b) := by ring
      _ ≤ e*(a+b) := mul_le_mul_of_nonneg_right hba hsum.1
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hsum.2 he]
  have h₃' : b^3-a^3 ≤ 3*e := by
    calc
      _ = (b-a)*(a^2+a*b+b^2) := by ring
      _ ≤ e*(a^2+a*b+b^2) := mul_le_mul_of_nonneg_right hba hq.1
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hq.2 he]
  have hMass : (a-b)*m ≤ e :=
    (mul_le_mul_of_nonneg_right hab hm.1).trans (mul_le_of_le_one_right he hm.2)
  have hT := (mul_le_mul_of_nonneg_right (show a*(2-a)-b*(2-b) ≤ 4*e by
    nlinarith only [hab,h₂']) hm.1).trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) he) hm.2)
  change cappedRebate a m ≤ cappedRebate b m+12*e
  conv_rhs => unfold cappedRebate
  rw [← min_add_add_right,← min_add_add_right]
  refine le_min ?_ (le_min ?_ ?_)
  · nlinarith only [cappedRebate_le_tangent a m,hT,he]
  · nlinarith only [cappedRebate_le_middle a m,h₂,h₃',hMass,he]
  · nlinarith only [cappedRebate_le_plateau a m,h₂,h₃']

theorem smoothRebate_uniform :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (i : Fin k),
        let early := decide (Schedule.early i)
        let s : ℝ := i.val/(k:ℝ)
        let b := fourDateFactor early*(r*Real.exp (-s))
        let R := r*Real.exp s
        (∀ m ∈ Set.Icc (0:ℝ) 1, R*cappedRebate b m-e k ≤
          ((SubadditiveProphet.Schedule.lam i:ℝ) * cappedRebate (Schedule.breakpoint i:ℝ) m)) ∧
        ∀ n : ℕ, n ≤ i.val →
          (Schedule.overlapBasicRebate i n:ℝ) ≤
          R*(b*(2-b)*(r*Real.exp (-s))) + unanimousSlope*r^3*Real.exp (-s)*((n:ℝ)/k)+e k := by
  obtain ⟨δ,hδ,hD⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 1
  let d (k : ℕ) := |(SubadditiveProphet.Schedule.r k:ℝ)-r|+|δ k|
  let e (k : ℕ) := 24*d k+2*((d k+1/(k:ℝ))/r)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d,sub_self,abs_zero,zero_add] using
      (SubadditiveProphet.Schedule.tendsto_r.sub_const r).abs.add hδ.abs
  have hr : 0 < r := Real.exp_pos _
  have ht : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e,mul_zero,zero_add,zero_div] using
      (hd.const_mul 24).add (((hd.add ht).div_const r).const_mul 2)
  have hRlt : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨e,he,?_⟩
  filter_upwards [hD,eventually_ge_atTop 2,SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hRlt]
    with k hD hk hRk i
  dsimp only
  let early : Bool := decide (Schedule.early i)
  let s : ℝ := i.val/(k:ℝ)
  let b := fourDateFactor early*(r*Real.exp (-s))
  let R := r*Real.exp s
  let u := Real.exp (-s)
  let u' : ℝ := SubadditiveProphet.Schedule.u i
  let lam : ℝ := SubadditiveProphet.Schedule.lam i
  let rk : ℝ := SubadditiveProphet.Schedule.r k
  let b' : ℝ := Schedule.breakpoint i
  let w : ℝ := SubadditiveProphet.Schedule.w k
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; positivity,(div_le_one hkR).mpr (by exact_mod_cast i.isLt.le)⟩
  have hu : u ∈ Set.Icc r 1 := ⟨Real.exp_le_exp.mpr (by linarith only [hs.2]),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩
  have hu' : u' ∈ Set.Icc 0 1 := by
    have hh : (0:ℚ) ≤ SubadditiveProphet.Schedule.u i := pow_nonneg
      (SubadditiveProphet.Schedule.w_pos (show 1 < k by omega)).le _
    dsimp [u']
    exact ⟨by exact_mod_cast hh,by exact_mod_cast SubadditiveProphet.Schedule.u_le_one (show 1 < k by omega) i⟩
  have hR : R ∈ Set.Icc 0 1 := by
    refine ⟨mul_nonneg hr.le (Real.exp_pos _).le,?_⟩
    unfold R r
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith only [hs.2])
  have hl := SubadditiveProphet.Schedule.lam_mem i
  have hlam : lam ∈ Set.Icc 0 1 := by
    dsimp [lam]
    exact ⟨by exact_mod_cast hl.1,by exact_mod_cast hl.2⟩
  have hb' : b' ∈ Set.Icc 0 1 := by
    have h := Schedule.breakpoint_bounds (show 1 < k by omega) (Rat.cast_le.mp hRk.le) i
    dsimp [b']
    exact ⟨by exact_mod_cast h.1,by exact_mod_cast (h.2.trans (by norm_num : (1/2:ℚ) ≤ 1))⟩
  have hv : fourDateFactor early ∈ Set.Icc 1 2 := by
    cases early <;> norm_num [Set.mem_Icc,fourDateFactor,earlyFactor,window]
  have hb : b ∈ Set.Icc 0 1 := by
    refine ⟨mul_nonneg (zero_le_one.trans hv.1) (mul_nonneg hr.le (Real.exp_pos _).le),?_⟩
    have h := mul_le_mul hv.2 (mul_le_of_le_one_right hr.le hu.2)
      (mul_nonneg hr.le (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 2)
    exact h.trans (by linarith only [r_coarse.2])
  have hU : |u'-u| ≤ |δ k| := by
    have h := (hD i.val (by simp [i.isLt.le])).trans (le_abs_self _)
    simpa only [u',u,s,SubadditiveProphet.Schedule.u,Rat.cast_pow,neg_div] using h
  have hB : b' = fourDateFactor early*(rk*u') := by
    dsimp [b',rk,u',early,Schedule.breakpoint,fourDateFactor,SubadditiveProphet.Schedule.a]
    split_ifs <;> simp only [decide_eq_true_eq] at * <;> push_cast <;> simp_all [earlyFactor,window]
    all_goals ring
  have hru : |rk*u'-r*u| ≤ d k := by
    rw [show rk*u'-r*u = (rk-r)*u'+r*(u'-u) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hu'.1,abs_of_nonneg hr.le]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu'.2)
      ((mul_le_mul_of_nonneg_left hU hr.le).trans (mul_le_of_le_one_left (abs_nonneg _)
        (by linarith only [r_coarse.2])))
  have hMass : |b-b'| ≤ 2*d k := by
    unfold b
    rw [hB,← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans hv.1),abs_sub_comm]
    exact mul_le_mul hv.2 hru (abs_nonneg _) (by norm_num)
  have hRw : R*u = r := by
    unfold R u
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have hlamw : lam*u'*w = rk := by
    dsimp [lam,u',w,rk]
    exact_mod_cast SubadditiveProphet.Schedule.lam_mul_u_mul_w i
  have hW : 1-w = 1/(k:ℝ) := by
    unfold w SubadditiveProphet.Schedule.w
    push_cast
    ring
  have hLam : |lam-R| ≤ (d k+1/(k:ℝ))/r := by
    have hL : |lam-R| * u ≤ d k+1/(k:ℝ) := by
      rw [← abs_of_nonneg (hu.1.trans' hr.le),← abs_mul]
      have hEq : (lam-R)*u = (rk-r)+lam*((u-u')+u'*(1-w)) := by
        linear_combination hlamw - hRw
      rw [hEq]
      have hW' : 0 ≤ 1-w := by rw [hW]; positivity
      have hE : |(u-u')+u'*(1-w)| ≤ |δ k|+1/(k:ℝ) := by
        have h := abs_add_le (u-u') (u'*(1-w))
        rw [abs_of_nonneg (mul_nonneg hu'.1 hW'),abs_sub_comm u u'] at h
        have hh := mul_le_of_le_one_left hW' hu'.2
        linarith only [h,hh,hU,hW]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg hlam.1]
      have h := (mul_le_mul_of_nonneg_left hE hlam.1).trans
        (mul_le_of_le_one_left (by positivity : 0 ≤ |δ k|+1/(k:ℝ)) hlam.2)
      unfold d
      linarith only [h]
    apply (le_div_iff₀ hr).mpr
    exact (mul_le_mul_of_nonneg_left hu.1 (abs_nonneg _)).trans hL
  have hd₀ : 0 ≤ d k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hE₀ : 0 ≤ (d k+1/(k:ℝ))/r := by positivity
  constructor
  · intro m hm
    have hBnd := cappedRebate_change_breakpoint hb hb' hm
    have hF := cappedRebate_le_tangent b' m
    have hF' : 0 ≤ cappedRebate b' m ∧ cappedRebate b' m ≤ 1 := by
      have hC : 0 ≤ 1-b' := sub_nonneg.mpr hb'.2
      have hT₀ : 0 ≤ b'*(2-b') := mul_nonneg hb'.1 (by linarith only [hb'.2])
      unfold cappedRebate
      constructor
      · exact le_min (mul_nonneg hT₀ hm.1) (le_min (add_nonneg (mul_nonneg (sq_nonneg _) hC)
          (mul_nonneg hb'.1 hm.1)) (mul_nonneg (sq_nonneg _) (by linarith only [hb'.2])))
      · exact hF.trans ((mul_le_of_le_one_right hT₀ hm.2).trans (by nlinarith only [sq_nonneg (1-b')]))
    have h₁ := mul_le_mul_of_nonneg_left (hBnd.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hMass (by norm_num : (0:ℝ) ≤ 12)) _)) hR.1
    have h₂ : (R-lam)*cappedRebate b' m ≤ (d k+1/(k:ℝ))/r := by
      have hL : R-lam ≤ |lam-R| := by rw [abs_sub_comm]; exact le_abs_self _
      exact ((mul_le_mul_of_nonneg_right hL hF'.1).trans
        (mul_le_of_le_one_right (abs_nonneg _) hF'.2)).trans hLam
    have h₃ : R*(12*(2*d k)) ≤ 12*(2*d k) :=
      mul_le_of_le_one_left (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hd₀)) hR.2
    change R*cappedRebate b m-e k ≤ lam*cappedRebate b' m
    unfold e
    nlinarith only [h₁,h₂,hE₀,h₃]
  · intro n hn
    let a := r*u
    let a' := rk*u'
    let l := (n:ℝ)/k
    let L := (d k+1/(k:ℝ))/r
    have hA : a ∈ Set.Icc 0 1 := ⟨mul_nonneg hr.le (Real.exp_pos _).le,
      (mul_le_of_le_one_right hr.le hu.2).trans (by linarith only [r_coarse.2])⟩
    have hK : rk ∈ Set.Icc 0 1 := by
      have hk₀ : (0:ℚ) ≤ SubadditiveProphet.Schedule.r k := pow_nonneg
        (SubadditiveProphet.Schedule.w_pos (show 1 < k by omega)).le _
      dsimp [rk]
      exact ⟨by exact_mod_cast hk₀,by norm_num at hRk; linarith only [hRk]⟩
    have hA' : a' ∈ Set.Icc 0 1 := ⟨mul_nonneg hK.1 hu'.1,
      (mul_le_of_le_one_right hK.1 hu'.2).trans hK.2⟩
    have hL : l ∈ Set.Icc 0 1 := ⟨by dsimp [l]; positivity,
      (div_le_one hkR).mpr (by exact_mod_cast hn.trans i.isLt.le)⟩
    have hT : b*(2-b) ∈ Set.Icc 0 1 := ⟨mul_nonneg hb.1 (by linarith only [hb.2]),
      by nlinarith only [sq_nonneg (1-b)]⟩
    have hT' : b'*(2-b') ∈ Set.Icc 0 1 := ⟨mul_nonneg hb'.1 (by linarith only [hb'.2]),
      by nlinarith only [sq_nonneg (1-b')]⟩
    have hdiff : b'*(2-b') - b*(2-b) ≤ 4*d k := by
      rw [show b'*(2-b')-b*(2-b) = (b'-b)*(2-b-b') by ring]
      have hbDiff := (le_abs_self (b'-b)).trans (by simpa only [abs_sub_comm] using hMass)
      have h₁ := mul_le_mul_of_nonneg_right hbDiff (show 0 ≤ 2-b-b' by linarith only [hb.2,hb'.2])
      have h₂ := mul_le_mul_of_nonneg_left (show 2-b-b' ≤ 2 by linarith only [hb.1,hb'.1])
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd₀)
      linarith only [h₁,h₂]
    have hlam' : lam-R ≤ L := (le_abs_self _).trans hLam
    have hA'' : a'-a ≤ d k := (le_abs_self _).trans hru
    have hBase : lam*(b'*(2-b'))*a'-R*(b*(2-b))*a ≤ L+5*d k := by
      have h₁ := (mul_le_mul_of_nonneg_right hlam' (mul_nonneg hT'.1 hA'.1)).trans
        (mul_le_of_le_one_right hE₀ ((mul_le_of_le_one_right hT'.1 hA'.2).trans hT'.2))
      have h₂ := (mul_le_mul_of_nonneg_right hdiff (mul_nonneg hR.1 hA'.1)).trans
        (mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd₀)
          ((mul_le_of_le_one_right hR.1 hA'.2).trans hR.2))
      have h₃ := (mul_le_mul_of_nonneg_right hA'' (mul_nonneg hR.1 hT.1)).trans
        (mul_le_of_le_one_right hd₀ ((mul_le_of_le_one_right hR.1 hT.2).trans hR.2))
      linarith only [h₁,h₂,h₃,show lam*(b'*(2-b'))*a'-R*(b*(2-b))*a =
        (lam-R)*(b'*(2-b')*a')+(b'*(2-b')-b*(2-b))*(R*a')+(a'-a)*(R*(b*(2-b))) by ring]
    have hSqr : (a')^2-a^2 ≤ 2*d k := by
      rw [show (a')^2-a^2 = (a'-a)*(a'+a) by ring]
      have h₁ := mul_le_mul_of_nonneg_right hA'' (add_nonneg hA'.1 hA.1)
      have h₂ := mul_le_mul_of_nonneg_left (show a'+a ≤ 2 by linarith only [hA'.2,hA.2]) hd₀
      linarith only [h₁,h₂]
    have hGain : lam*(a')^2-R*a^2 ≤ L+2*d k := by
      have h₁ := (mul_le_mul_of_nonneg_right hlam' (sq_nonneg a')).trans
        (mul_le_of_le_one_right hE₀ (pow_le_one₀ hA'.1 hA'.2))
      have h₂ := (mul_le_mul_of_nonneg_right hSqr hR.1).trans
        (mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd₀) hR.2)
      linarith only [h₁,h₂,show lam*(a')^2-R*a^2 = (lam-R)*(a')^2+((a')^2-a^2)*R by ring]
    have hγ : unanimousSlope*l ∈ Set.Icc 0 1 := ⟨mul_nonneg (by norm_num [unanimousSlope]) hL.1,
      (mul_le_of_le_one_right (by norm_num [unanimousSlope] : 0 ≤ unanimousSlope) hL.2).trans
        (by norm_num [unanimousSlope])⟩
    have hG := (mul_le_mul_of_nonneg_right hGain hγ.1).trans (mul_le_of_le_one_right
      (add_nonneg hE₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd₀)) hγ.2)
    have hRa : R*a^2 = r^3*u := by
      unfold a
      linear_combination (r^2*u)*hRw
    have hfin : (Schedule.overlapBasicRebate i n:ℝ) =
        lam*(b'*(2-b'))*a'+(lam*(a')^2)*(unanimousSlope*l) := by
      unfold Schedule.overlapBasicRebate Schedule.firstBasicRebate SubadditiveProphet.Schedule.a
      push_cast
      change lam*(b'*(2-b')*(rk*u'))+(13/20)*lam*(rk*u')^2*(n:ℝ)/k = _
      unfold a' l unanimousSlope
      ring
    rw [hfin]
    change _ ≤ R*(b*(2-b)*a)+unanimousSlope*r^3*u*l+e k
    rw [show unanimousSlope*r^3*u*l=(r^3*u)*(unanimousSlope*l) by ring,← hRa]
    unfold e
    nlinarith only [hBase,hG,hd₀]

end
end SubadditiveProphet.Refined
