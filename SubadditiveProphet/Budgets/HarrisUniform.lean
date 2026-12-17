import SubadditiveProphet.Budgets.FiniteHarris
import SubadditiveProphet.Budgets.ManyRecords
import SubadditiveProphet.Construction.SurvivalLimit

/-! Uniform passage from the finite Harris branch to the limiting hit budget. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

def hitCoefficient (t u r₀ : ℝ) : ℝ := (u-r₀)/(u+(t-1)*r₀)

private theorem hitCoefficient_mem {t u r₀ : ℝ} (ht : 1 ≤ t) (hu : 0 < u)
    (hr : 0 ≤ r₀) (hru : r₀ ≤ u) : hitCoefficient t u r₀ ∈ Set.Icc 0 1 := by
  have hd := add_pos_of_pos_of_nonneg hu (mul_nonneg (sub_nonneg.mpr ht) hr)
  refine ⟨div_nonneg (sub_nonneg.mpr hru) hd.le,(div_le_one hd).2 ?_⟩
  linarith only [hr,mul_nonneg (sub_nonneg.mpr ht) hr]

private theorem hitCoefficient_difference {t N u u' r₀ r₀' : ℝ} (ht : 1 ≤ t) (htN : t ≤ N)
    (hu : r₀ ≤ u) (hu' : r₀' ≤ u') (hu₁ : u ≤ 1)
    (hr : 1/4 ≤ r₀) (hr' : 1/4 ≤ r₀') :
    |hitCoefficient t u' r₀'-hitCoefficient t u r₀| ≤
      16*N*(|u'-u|+|r₀'-r₀|) := by
  let d := u+(t-1)*r₀
  let d' := u'+(t-1)*r₀'
  have hrn : 0 ≤ r₀ := by linarith only [hr]
  have hrn' : 0 ≤ r₀' := by linarith only [hr']
  have hd : 1/4 ≤ d := by
    unfold d
    linarith only [hr,hu,mul_nonneg (sub_nonneg.mpr ht) hrn]
  have hd' : 1/4 ≤ d' := by
    unfold d'
    linarith only [hr',hu',mul_nonneg (sub_nonneg.mpr ht) hrn']
  have hd₀ : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hd'₀ : 0 < d' := lt_of_lt_of_le (by norm_num) hd'
  have hlo : 1/16 ≤ d'*d := by
    have h := mul_le_mul hd' hd (by norm_num : (0:ℝ)≤1/4) hd'₀.le
    simpa only [show (1/4:ℝ)*(1/4)=1/16 by norm_num] using h
  have he : hitCoefficient t u' r₀'-hitCoefficient t u r₀ =
      (t*(r₀*u'-r₀'*u))/(d'*d) := by
    unfold hitCoefficient
    rw [div_sub_div _ _ hd'₀.ne' hd₀.ne']
    congr 1
    unfold d d'
    ring
  have hnum : |r₀*u'-r₀'*u| ≤ |u'-u|+|r₀'-r₀| := by
    have h₁ : |r₀*(u'-u)| ≤ |u'-u| := by
      rw [abs_mul,abs_of_nonneg hrn]
      exact mul_le_of_le_one_left (abs_nonneg _) (hu.trans hu₁)
    have h₂ : |(r₀-r₀')*u| ≤ |r₀'-r₀| := by
      rw [abs_mul,abs_of_nonneg (hrn.trans hu),abs_sub_comm r₀ r₀']
      exact mul_le_of_le_one_right (abs_nonneg _) hu₁
    rw [show r₀*u'-r₀'*u = r₀*(u'-u)+(r₀-r₀')*u by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hN₀ : 0 ≤ N := ht₀.trans htN
  rw [he,abs_div,abs_mul,abs_of_nonneg ht₀,abs_of_pos (mul_pos hd'₀ hd₀)]
  apply (div_le_iff₀ (mul_pos hd'₀ hd₀)).2
  have h := mul_le_mul htN hnum (abs_nonneg _) hN₀
  have h' := mul_le_mul_of_nonneg_left hlo
    (show 0 ≤ 16*N*(|u'-u|+|r₀'-r₀|) by positivity)
  calc
    _ ≤ N*(|u'-u|+|r₀'-r₀|) := h
    _ = 16*N*(|u'-u|+|r₀'-r₀|)*(1/16) := by ring
    _ ≤ _ := h'

/-- Approximation uniform over all bounded families and every lower bound on
their actual near-unanimous hit mass. -/
theorem uniform_harris_hit_of_near_target (N : ℕ) (target : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι)
        (W : ι → Construction.Path k q),
        J.Nonempty → J.card ≤ N → ∀ η : ℝ, 0 ≤ η →
        target-η ≤ (inventoryMass (nearJointHitGoods J W) : ℝ) →
        (let u := Real.exp (-((unanimousDates J W).card:ℝ)/(k:ℝ))
        1-u+hitCoefficient (J.card:ℝ) u r*(target-1+u))-η-e k ≤
          (inventoryMass (jointHitGoods J W) : ℝ) := by
  obtain ⟨s,hs,HS⟩ := Schedule.uniform_survival_limit 1
  let aux (k : ℕ) := |s k|+|(Schedule.r k:ℝ)-r|
  let e (k : ℕ) : ℝ := (2+16*(N:ℝ)*(1+|target|))*aux k+2*(N:ℝ)^2/k
  have ha : Tendsto aux atTop (𝓝 0) := by
    simpa [aux] using hs.abs.add ((Schedule.tendsto_r.sub (tendsto_const_nhds (x := r))).abs)
  have he' : Tendsto (fun k : ℕ => (2*(N:ℝ)^2)/k) atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv] using h.const_mul (2*(N:ℝ)^2)
  refine ⟨e,?_,?_⟩
  · simpa [e] using (ha.const_mul (2+16*(N:ℝ)*(1+|target|))).add he'
  · have hr₄ : (1/4:ℝ) < r := by linarith only [r_coarse.1]
    have HR := Schedule.tendsto_r.eventually_const_lt hr₄
    filter_upwards [HS,HR,eventually_ge_atTop 2] with k KS KR hk q ι J W hJ hN η hη hNear
    let d := (unanimousDates J W).card
    let x : ℝ := (d:ℝ)/k
    let u := Real.exp (-x)
    let u' := (Schedule.w k:ℝ)^d
    let r' : ℝ := Schedule.r k
    let t : ℝ := J.card
    let tv : ℝ := t^2/k
    let b := hitCoefficient t u r
    let b' := hitCoefficient t u' r'
    have hd : d ≤ k := by simpa using card_le_univ (unanimousDates J W)
    have hk₁ : 1 < k := hk
    have hx : 0 ≤ x := by unfold x; positivity
    have hx' : x ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hd)
    have hu : r ≤ u := Real.exp_le_exp.2 (by linarith only [hx'])
    have hu₁ : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hx])
    have hw : 0 < (Schedule.w k:ℝ) := by exact_mod_cast Schedule.w_pos hk₁
    have hw₁ : (Schedule.w k:ℝ) ≤ 1 := by exact_mod_cast (Schedule.w_lt_one (by omega)).le
    have hu' : r' ≤ u' := by
      change (Schedule.r k:ℝ) ≤ (Schedule.w k:ℝ)^d
      rw [Schedule.r,Rat.cast_pow]
      exact pow_le_pow_of_le_one hw.le hw₁ hd
    have hu'₀ : 0 < u' := pow_pos hw _
    have hr' : (1/4:ℝ) ≤ r' := KR.le
    have hr'₀ : 0 ≤ r' := by linarith only [hr']
    have ht : 1 ≤ t := by
      change (1:ℝ) ≤ (J.card:ℝ)
      exact_mod_cast card_pos.mpr hJ
    have htN : t ≤ N := by
      change (J.card:ℝ) ≤ (N:ℝ)
      exact_mod_cast hN
    have ht₀ : 0 ≤ t := by linarith only [ht]
    have hN₀ : (0:ℝ) ≤ N := Nat.cast_nonneg _
    have htv : tv ≤ (N:ℝ)^2/k :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ht₀ htN _) (Nat.cast_nonneg _)
    have htv₀ : 0 ≤ tv := by unfold tv; positivity
    have hb' := hitCoefficient_mem ht hu'₀ hr'₀ hu'
    have hU := KS d (by rw [one_mul]; exact hd)
    rw [neg_div] at hU
    have hU' : |u'-u| ≤ |s k| := hU.trans (le_abs_self _)
    have hB := hitCoefficient_difference ht htN hu hu' hu₁ hr₄.le hr'
    have hB' : |b'-b| ≤ 16*(N:ℝ)*aux k := hB.trans <|
      mul_le_mul_of_nonneg_left (add_le_add hU' le_rfl) (by positivity)
    have hK : |target-1+u| ≤ 1+|target| := by
      have ht' := abs_add_le target (u-1)
      have hU₀ : 0 ≤ u := (Real.exp_pos _).le
      rw [abs_of_nonpos (sub_nonpos.2 hu₁)] at ht'
      rw [show target-1+u = target+(u-1) by ring]
      linarith only [ht',hU₀]
    have h₁ : u'-u ≤ |s k| := (le_abs_self _).trans hU'
    have h₂ : (b-b')*(target-1+u) ≤ 16*(N:ℝ)*aux k*(1+|target|) := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_sub_comm b b']
      exact mul_le_mul hB' hK (abs_nonneg _) (by unfold aux; positivity)
    have h₃ : b'*(u-u') ≤ |s k| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_of_nonneg hb'.1,abs_sub_comm u u']
      exact (mul_le_of_le_one_left (abs_nonneg _) hb'.2).trans hU'
    have hechange : (1-u+b*(target-1+u))-(1-u'+b'*(target-1+u')) =
        u'-u+(b-b')*(target-1+u)+b'*(u-u') := by ring
    have hLoss : b'*(η+tv) ≤ η+tv := mul_le_of_le_one_left (add_nonneg hη htv₀) hb'.2
    have hHit := actual_harris_of_near hk₁ J hJ W (target-η) hNear
    change 1-u'+b'*(target-η-tv-1+u')-tv ≤ _ at hHit
    rw [neg_div]
    change 1-u+b*(target-1+u)-η-e k ≤ _
    have hAux : |s k| ≤ aux k := le_add_of_nonneg_right (abs_nonneg _)
    let δ := (2+16*(N:ℝ)*(1+|target|))*aux k
    have hShift : (1-u+b*(target-1+u))-(1-u'+b'*(target-1+u')) ≤ δ := by
      rw [hechange]
      calc
        _ ≤ |s k| + 16*(N:ℝ)*aux k*(1+|target|) + |s k| := add_le_add (add_le_add h₁ h₂) h₃
        _ ≤ aux k + 16*(N:ℝ)*aux k*(1+|target|) + aux k := add_le_add (add_le_add hAux le_rfl) hAux
        _ = _ := by unfold δ; ring
    have hLower : 1-u'+b'*(target-1+u')-η-2*tv ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
      rw [show b'*(target-η-tv-1+u') = b'*(target-1+u')-b'*(η+tv) by ring] at hHit
      linarith only [hHit,hLoss]
    change 1-u+b*(target-1+u)-η-(δ+2*(N:ℝ)^2/k) ≤ _
    have htvd : 2*tv ≤ 2*(N:ℝ)^2/k := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left htv (by norm_num : (0:ℝ) ≤ 2)
    calc
      _ ≤ 1-u'+b'*(target-1+u')-η-2*tv := by linarith only [hShift,htvd]
      _ ≤ _ := hLower


theorem uniform_harris_hit_of_near (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι)
        (W : ι → Construction.Path k q),
        J.Nonempty → J.card ≤ N → ∀ η : ℝ, 0 ≤ η →
        G-η ≤ (inventoryMass (nearJointHitGoods J W) : ℝ) →
        harrisHitBound (J.card:ℝ) (Real.exp (-((unanimousDates J W).card:ℝ)/(k:ℝ)))-η-e k ≤
          (inventoryMass (jointHitGoods J W) : ℝ) :=
  uniform_harris_hit_of_near_target N G

end
end SubadditiveProphet.Budgets
