import SubadditiveProphet.Budgets.TwoRecords
import SubadditiveProphet.Budgets.BaseUniform
import SubadditiveProphet.Construction.PrefixRebate
import SubadditiveProphet.Construction.OverlapEvents

namespace SubadditiveProphet.Budgets.TwoRecords
open Finset Filter Topology Construction CommonPartition
noncomputable section

def premiumReference {k : ℕ} (i : Fin k) : ℝ := r^3*c*(Schedule.u i:ℝ)

def finitePremiumTail {k : ℕ} (i : Fin k) : ℝ :=
  r^3*c*((Schedule.w k:ℝ)*(Schedule.u i:ℝ)-(Schedule.r k:ℝ))

private def zFactor (k : ℕ) : ℝ := (Schedule.r k:ℝ)^3/(Schedule.w k:ℝ)
private def smoothFactor (k : ℕ) : ℝ := (Schedule.r k:ℝ)^3*(Schedule.c k:ℝ)/2
private def premiumFactor (k : ℕ) : ℝ := zFactor k*(Schedule.c k:ℝ)

private theorem two_w_limit : Tendsto (fun k => (Schedule.w k:ℝ)) atTop (𝓝 1) := by
  simpa [Schedule.w] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1:ℝ)

private theorem two_c_limit : Tendsto (fun k => (Schedule.c k:ℝ)) atTop (𝓝 c) := by
  simpa [Schedule.c,c] using Schedule.tendsto_r.const_sub (1:ℝ)

private theorem two_boost_limit : Tendsto (fun k => (Schedule.boost k:ℝ)) atTop (𝓝 boost) := by
  have h := (((Schedule.tendsto_r.pow 3).const_mul (7/25:ℝ)).mul two_c_limit).mul
    (Schedule.tendsto_expT.mul (Schedule.tendsto_expT.const_sub (1:ℝ)))
  convert h using 1
  · funext k
    simp [Schedule.boost]
    ring
  · unfold boost
    ring

private theorem r_mem : r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, by linarith [r_coarse.2]⟩

private theorem c_mem : c ∈ Set.Icc (0:ℝ) 1 := by
  unfold c
  exact ⟨sub_nonneg.mpr r_mem.2,sub_le_self _ r_mem.1⟩

private theorem boost_nonnegative : 0 ≤ boost := by
  have h0 : 0 ≤ earlyExp := (Real.exp_pos _).le
  have h1 : earlyExp ≤ 1 := earlyExp_coarse.2.le.trans (by norm_num)
  unfold boost
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 7/25) (pow_nonneg r_mem.1 3)) c_mem.1) h0) (sub_nonneg.mpr h1)

private theorem stage_factor_identity {k : ℕ} (hk : 1 < k) (i : Fin k) :
    (Schedule.lam i:ℝ)*(Schedule.a i:ℝ)^2 = zFactor k*(Schedule.u i:ℝ) := by
  have hw : (0:ℝ) < (Schedule.w k:ℝ) := by exact_mod_cast Schedule.w_pos hk
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Schedule.lam_mul_u_mul_w i)
  push_cast at h
  simp only [zFactor, Schedule.a,Rat.cast_mul]
  field_simp [hw.ne']
  linear_combination ((Schedule.r k:ℝ)^2)*(Schedule.u i:ℝ)*h

private theorem premium_reference_cap {k : ℕ} (hk : 1 < k) (i : Fin k) :
    premiumReference i ≤ r^2/2 := by
  have hu : (Schedule.u i:ℝ) ≤ 1 := by exact_mod_cast Schedule.u_le_one hk i
  have h : r ≤ 1/2 := by linarith [r_coarse.2]
  unfold premiumReference
  calc
    _ ≤ r^3*c := mul_le_of_le_one_right (mul_nonneg (pow_nonneg r_mem.1 _) c_mem.1) hu
    _ ≤ r^3 := mul_le_of_le_one_right (pow_nonneg r_mem.1 _) c_mem.2
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left h (sq_nonneg r)
      linarith only [he,show r^2*r=r^3 by ring]

/-- The reference tail is the actual finite suffix average of the reference
premium, with no Riemann-sum error. -/
private theorem finite_premium_tail_eq {k : ℕ} (i : Fin k) :
    (∑ t ∈ univ.filter (fun t : Fin k => i < t), premiumReference t)/(k:ℝ) =
      finitePremiumTail i := by
  have he : univ.filter (fun t : Fin k => i < t) = lateDates k (i.val+1) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,mem_lateDates,Fin.lt_def]
    omega
  have h := congrArg (fun x : ℚ => (x:ℝ)) (late_survival_average (m := i.val+1) i.isLt)
  push_cast at h
  rw [he]
  unfold premiumReference finitePremiumTail
  rw [← mul_sum,mul_div_assoc,h,pow_succ]
  unfold Schedule.u
  push_cast
  ring

/-- Per-stage finite-grid convergence with the sign needed for the
ordinary two-record overlap bound. The tail remains a finite sum. -/
theorem two_stage_uniform :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ (∀ k, 0 ≤ err k) ∧
      ∀ᶠ k : ℕ in atTop, ∀ i : Fin k,
        ((Schedule.z i+Schedule.j i : ℚ):ℝ) ≤ r^2/2+finitePremiumTail i-4/1000+err k ∧
        premiumReference i-err k ≤ (Schedule.premium i:ℝ) := by
  let e₁ (k : ℕ) := 2*|zFactor k-r^3|+r^3*|(Schedule.r k:ℝ)-r|
  let e₂ (k : ℕ) := |smoothFactor k-r^3*c/2|+|(Schedule.boost k:ℝ)-boost|
  let e₃ (k : ℕ) := r^3*c*((1:ℝ)/k+|(Schedule.r k:ℝ)-r|)
  let e₄ (k : ℕ) := |premiumFactor k-r^3*c|
  let err (k : ℕ) := e₁ k+e₂ k+e₃ k+e₄ k
  have hZ : Tendsto zFactor atTop (𝓝 (r^3)) := by
    unfold zFactor
    simpa [Pi.div_def] using (Schedule.tendsto_r.pow 3).div two_w_limit one_ne_zero
  have hK : Tendsto smoothFactor atTop (𝓝 (r^3*c/2)) :=
    (((Schedule.tendsto_r.pow 3).mul two_c_limit).div_const (2:ℝ))
  have hD : Tendsto premiumFactor atTop (𝓝 (r^3*c)) := hZ.mul two_c_limit
  have hrE : Tendsto (fun k => |(Schedule.r k:ℝ)-r|) atTop (𝓝 0) := by
    simpa using (Schedule.tendsto_r.sub_const r).abs
  have hZe : Tendsto (fun k => |zFactor k-r^3|) atTop (𝓝 0) := by
    convert (hZ.sub_const (r^3)).abs using 1
    simp
  have hKe : Tendsto (fun k => |smoothFactor k-r^3*c/2|) atTop (𝓝 0) := by
    convert (hK.sub_const (r^3*c/2)).abs using 1
    simp
  have he₁ : Tendsto e₁ atTop (𝓝 0) := by
    simpa [e₁] using (hZe.const_mul (2:ℝ)).add (hrE.const_mul (r^3))
  have he₂ : Tendsto e₂ atTop (𝓝 0) := by
    simpa [e₂] using hKe.add ((two_boost_limit.sub_const boost).abs)
  have he₃ : Tendsto e₃ atTop (𝓝 0) := by
    simpa [e₃] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add hrE).const_mul (r^3*c)
  have he₄ : Tendsto e₄ atTop (𝓝 0) := by
    convert (hD.sub_const (r^3*c)).abs using 1
    simp
  have hrc : 0 ≤ r^3*c := mul_nonneg (pow_nonneg r_mem.1 _) c_mem.1
  refine ⟨err,by simpa [err] using ((he₁.add he₂).add he₃).add he₄,fun k => ?_,?_⟩
  · dsimp [err,e₁,e₂,e₃,e₄]
    positivity [r_mem.1,c_mem.1]
  · filter_upwards [eventually_ge_atTop 2] with k hk i
    have hk₁ : 1 < k := hk
    have hk0 : 0 < k := by omega
    let u := (Schedule.u i:ℝ)
    let rk := (Schedule.r k:ℝ)
    let w := (Schedule.w k:ℝ)
    have hu0 : 0 ≤ u := by dsimp [u]; exact_mod_cast (show 0≤Schedule.u i from pow_nonneg (Schedule.w_pos hk₁).le _)
    have hu1 : u ≤ 1 := by dsimp [u]; exact_mod_cast Schedule.u_le_one hk₁ i
    have hrk0 : 0 ≤ rk := by dsimp [rk]; exact_mod_cast (show 0≤Schedule.r k from pow_nonneg (Schedule.w_pos hk₁).le _)
    have hrk1 : rk ≤ 1 := by dsimp [rk]; exact_mod_cast (show Schedule.r k≤1 from
      pow_le_one₀ (Schedule.w_pos hk₁).le (Schedule.w_lt_one hk0).le)
    have hwu : 0 ≤ u*(2-rk*u) ∧ u*(2-rk*u) ≤ 2 := by
      have hp := mul_nonneg hrk0 hu0
      have hq := mul_le_of_le_one_right hrk0 hu1
      refine ⟨mul_nonneg hu0 (by linarith),?_⟩
      have h := mul_le_mul_of_nonneg_left (show 2-rk*u≤(2:ℝ) by linarith) hu0
      linarith
    have hzu : (Schedule.z i:ℝ) = zFactor k*u*(2-rk*u) := by
      unfold Schedule.z
      push_cast
      rw [stage_factor_identity hk₁]
      simp [u,rk,Schedule.a]
    have hz₁ := (mul_le_mul_of_nonneg_right (le_abs_self (zFactor k-r^3)) hwu.1).trans
      (mul_le_mul_of_nonneg_left hwu.2 (abs_nonneg _))
    have hz₂ := (mul_le_mul_of_nonneg_right (le_abs_self (r-rk)) (sq_nonneg u)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1))
    rw [abs_sub_comm] at hz₂
    have hz : (Schedule.z i:ℝ) ≤ r^3*u*(2-r*u)+e₁ k := by
      dsimp [e₁,rk]
      rw [hzu]
      have h := mul_le_mul_of_nonneg_left hz₂ (pow_nonneg r_mem.1 3)
      nlinarith only [hz₁,h]
    have hjU : 0 ≤ u*(1-u) ∧ u*(1-u) ≤ 1 := ⟨mul_nonneg hu0 (sub_nonneg.mpr hu1),
      (mul_le_of_le_one_right hu0 (by linarith)).trans hu1⟩
    have hj₁ := (mul_le_mul_of_nonneg_right (le_abs_self (smoothFactor k-r^3*c/2)) hjU.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hjU.2)
    have hj₂ : (if Schedule.early i then (Schedule.boost k:ℝ) else 0) ≤
        boost+|(Schedule.boost k:ℝ)-boost| := by
      split_ifs
      · linarith only [le_abs_self ((Schedule.boost k:ℝ)-boost)]
      · exact add_nonneg boost_nonnegative (abs_nonneg _)
    have hj : (Schedule.j i:ℝ) ≤ r^3*c/2*u*(1-u)+boost+e₂ k := by
      have he : (Schedule.j i:ℝ) = smoothFactor k*u*(1-u) +
          if Schedule.early i then (Schedule.boost k:ℝ) else 0 := by
        unfold Schedule.j smoothFactor
        dsimp [u]
        split_ifs <;> push_cast <;> ring
      unfold e₂
      rw [he]
      nlinarith only [hj₁,hj₂]
    have ht : r^3*c*(u-r) ≤ finitePremiumTail i+e₃ k := by
      have hW : 1-w = 1/(k:ℝ) := by simp [w,Schedule.w]
      have hUp : u*(1-w) ≤ 1/(k:ℝ) := by
        rw [hW]
        exact mul_le_of_le_one_left (by positivity) hu1
      have hTail : u-r-(w*u-rk) ≤ 1/(k:ℝ)+|rk-r| := by
        linarith only [hUp,le_abs_self (rk-r),show (u-r)-(w*u-rk)=u*(1-w)+(rk-r) by ring]
      have hh := mul_le_mul_of_nonneg_left hTail hrc
      dsimp [finitePremiumTail,e₃,u,w,rk] at hh ⊢
      linarith only [hh]
    have hPrimitive := twoRecord_date_slack (u := u) hu1
    constructor
    · push_cast
      have he4 : 0 ≤ e₄ k := abs_nonneg _
      dsimp [err]
      linarith only [hz,hj,ht,hPrimitive,he4]
    · have hd : (Schedule.premium i:ℝ) = premiumFactor k*u := by
        simp only [Schedule.premium,Rat.cast_mul,Rat.cast_pow,stage_factor_identity hk₁,premiumFactor,u]
        ring
      have h := (mul_le_mul_of_nonneg_right (le_abs_self (r^3*c-premiumFactor k)) hu0).trans
        (mul_le_of_le_one_right (abs_nonneg _) hu1)
      rw [abs_sub_comm] at h
      have h0 : 0 ≤ e₁ k+e₂ k+e₃ k := by dsimp [e₁,e₂,e₃]; positivity [r_mem.1,c_mem.1]
      dsimp [err,premiumReference,e₄]
      rw [hd]
      nlinarith only [h,h0]


/-- The stages where the two records use the same test. -/
def twoCoincidenceDates {k q : ℕ} (W : Fin 2 → Construction.Path k q) : Finset (Fin k) :=
  univ.filter fun i => W 0 i = W 1 i

def twoCoverCost {k q : ℕ} (R : Fin 2 → RegularRecord k q) : ℚ :=
  ∑ j : Fin 2, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q)

def otherRecord (j : Fin 2) : Fin 2 := if j=0 then 1 else 0

theorem otherRecord_agrees {k q : ℕ} (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    W (otherRecord j) i = W j i ↔ i ∈ twoCoincidenceDates W := by
  fin_cases j <;> simp [otherRecord,twoCoincidenceDates,eq_comm]

theorem twoPrior_eq {k q : ℕ} (W : Fin 2 → Construction.Path k q) (j : Fin 2) (i : Fin k) :
    priorCoincidenceFraction (W j) (W (otherRecord j)) i =
      (((twoCoincidenceDates W).filter fun h => h < i).card:ℚ)/k := by
  have hset : (Iio i).filter (fun h => W j h = W (otherRecord j) h) =
      (twoCoincidenceDates W).filter (fun h => h < i) := by
    ext h
    simp only [mem_filter,mem_Iio]
    have hh : W j h = W (otherRecord j) h ↔ h ∈ twoCoincidenceDates W :=
      eq_comm.trans (otherRecord_agrees W j h)
    rw [hh,and_comm]
  rw [priorCoincidenceFraction,pairCoincidenceCount,hset]

theorem twoTotal_count {k q : ℕ} (W : Fin 2 → Construction.Path k q) :
    overlapTestCount (univ : Finset (Fin 2)) W + (twoCoincidenceDates W).card = 2*k := by
  classical
  have hdate (i : Fin k) : ((univ : Finset (Fin 2)).image (fun j => W j i)).card +
      (if W 0 i=W 1 i then 1 else 0) = 2 := by
    rw [Finset.univ_fin2,image_insert,image_singleton]
    by_cases h : W 0 i=W 1 i <;> simp [h]
  have h := sum_congr (rfl : (univ : Finset (Fin k)) = univ) (fun i _ => hdate i)
  rw [sum_add_distrib,← sum_filter,sum_const] at h
  simpa [overlapTestCount,twoCoincidenceDates,nsmul_eq_mul,mul_comm] using h

private theorem twoTotal_frequency {k q : ℕ} (hk : 0 < k) (W : Fin 2 → Construction.Path k q) :
    overlapFrequency (univ : Finset (Fin 2)) W = ((twoCoincidenceDates W).card:ℝ)/k := by
  have h : (overlapTestCount (univ : Finset (Fin 2)) W:ℝ)+((twoCoincidenceDates W).card:ℝ) =
      2*(k:ℝ) := by
    exact_mod_cast twoTotal_count W
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [overlapFrequency,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  field_simp
  linarith only [h]

private theorem singleMiss_exp {k q : ℕ} (hk : 0 < k) (W : Fin 2 → Construction.Path k q) (a : Fin 2) :
    exponentialMiss {a} W = r := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [exponentialMiss,overlapFrequency,overlapTestCount,hn]

private theorem twoJointHit_expression {k q : ℕ} (hk : 0 < k) (W : Fin 2 → Construction.Path k q) :
    exponentialJointHit (univ : Finset (Fin 2)) W =
      c^2+r^2*(Real.exp (((twoCoincidenceDates W).card:ℝ)/k)-1) := by
  have hP : (univ : Finset (Fin 2)).powerset = {∅,{0},{1},univ} := by decide
  have hp0 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)),{1},univ} : Finset (Finset (Fin 2))) := by decide
  have hp1 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)),univ} : Finset (Finset (Fin 2))) := by decide
  have hp2 : ({1} : Finset (Fin 2)) ∉ ({(univ : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by decide
  have he : exponentialMiss ∅ W = 1 := by simp [exponentialMiss,overlapFrequency,overlapTestCount]
  unfold exponentialJointHit
  rw [hP,sum_insert hp0,sum_insert hp1,sum_insert hp2,sum_singleton,he,singleMiss_exp hk,singleMiss_exp hk]
  simp [exponentialMiss,twoTotal_frequency hk,c]
  ring

private theorem uniform_twoHit :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
        let W := fun j => (R j).val.witness
        let x := ((twoCoincidenceDates W).card:ℝ)/k
        c^2+r^2*(Real.exp x-1)-e k ≤
          (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) := by
  obtain ⟨e,he,hAll⟩ := uniform_jointHit_and_near_limit (ι := Fin 2) 2
  refine ⟨e,he,?_⟩
  filter_upwards [hAll,eventually_ge_atTop 1] with k h hk q R
  let W := fun j : Fin 2 => (R j).val.witness
  have hn : (univ : Finset (Fin 2)).Nonempty := ⟨0,mem_univ _⟩
  have h2 : (univ : Finset (Fin 2)).card ≤ 2 := by simp
  have hB := (abs_le.mp (h q univ W hn h2).1).1
  rw [twoJointHit_expression hk W,jointHitGoods_eq_allHitGoods] at hB
  dsimp only
  linarith only [hB]

def lostAverage {k : ℕ} (E : Finset (Fin k)) : ℝ :=
  (∑ i ∈ E, ((Schedule.z i+Schedule.j i:ℚ):ℝ))/(k:ℝ)

private def tailAverage {k : ℕ} (E : Finset (Fin k)) : ℝ :=
  (∑ i ∈ E, finitePremiumTail i)/(k:ℝ)

def prefixPremiumAverage {k : ℕ} (E : Finset (Fin k)) : ℝ :=
  (∑ i ∈ univ \ E, premiumReference i * (((E.filter (fun j => j < i)).card:ℝ)/k))/(k:ℝ)

private theorem tail_premium_average {k : ℕ} (hk : 1 < k) (E : Finset (Fin k)) :
    tailAverage E-r^2*(((E.card:ℝ)/k)^2)/4 ≤ prefixPremiumAverage E := by
  classical
  have hkq : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have h := finite_prefix_premium_lower E premiumReference
    (div_nonneg (sq_nonneg _) (by norm_num)) (fun i _ => premium_reference_cap hk i)
  have hp := div_le_div_of_nonneg_right h (sq_nonneg (k:ℝ))
  have ht :
      tailAverage E = (∑ j ∈ E, ∑ i ∈ univ.filter (fun i => j < i), premiumReference i)/(k:ℝ)^2 := by
    unfold tailAverage
    simp_rw [← finite_premium_tail_eq]
    rw [← sum_div,div_div,← pow_two]
  have he : prefixPremiumAverage E =
      (∑ i ∈ univ \ E, premiumReference i*((E.filter (fun j => j < i)).card:ℝ))/(k:ℝ)^2 := by
    unfold prefixPremiumAverage
    simp_rw [← mul_div_assoc]
    rw [← sum_div,div_div,← pow_two]
  rw [ht,he,div_pow]
  rw [sub_div] at hp
  have heq : r^2*((E.card:ℝ)^2/(k:ℝ)^2)/4 = (r^2/2*(E.card:ℝ)^2/2)/(k:ℝ)^2 := by ring
  rwa [heq]

private theorem lost_average_le {k : ℕ} (hk : 0 < k) (E : Finset (Fin k)) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i : Fin k, ((Schedule.z i+Schedule.j i : ℚ):ℝ) ≤ r^2/2+finitePremiumTail i-4/1000+e) :
    lostAverage E ≤ (r^2/2)*((E.card:ℝ)/k) + tailAverage E - (4/1000)*((E.card:ℝ)/k)+e := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hsum := sum_le_sum (s := E) (fun i _ => h i)
  have hs := div_le_div_of_nonneg_right hsum hk'.le
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib] at hs
  simp only [sum_const,nsmul_eq_mul,add_div,sub_div] at hs
  have hcard : (E.card:ℝ) ≤ k := by
    exact_mod_cast (show E.card≤k by simpa using card_le_univ E)
  have hE : (E.card:ℝ)/k ≤ 1 := (div_le_one hk').mpr hcard
  have hB := mul_le_of_le_one_left he hE
  unfold lostAverage tailAverage
  simp only [mul_div_assoc,mul_comm (E.card:ℝ) (r^2/2),
    mul_comm (E.card:ℝ) (4/1000:ℝ), mul_comm (E.card:ℝ) e] at hs
  linarith only [hs,hB]


def twoPaths {k q : ℕ} (R : Fin 2 → RegularRecord k q) (j : Fin 2) : Construction.Path k q := (R j).val.witness

private def basicChoices {k q : ℕ} (R : Fin 2 → RegularRecord k q) (j : Fin 2)
    (i : Fin k) : Option (RivalPiece k q) :=
  if i ∈ twoCoincidenceDates (twoPaths R) then none else some (.one (twoPaths R (otherRecord j)))

private def ordinaryPieces {k q : ℕ} (R : Fin 2 → RegularRecord k q)
    (j : Fin 2) : InventoryPieces (R j).val :=
  InventoryPieces.ofRivals (R j).val (basicChoices R j) (by
    intro i p h
    unfold basicChoices at h
    split_ifs at h with hdate
    have he := Option.some.inj h
    rw [← he]
    exact fun hEq => hdate ((otherRecord_agrees (twoPaths R) j i).mp hEq))

private theorem ordinary_piece_empty {k q : ℕ} (R : Fin 2 → RegularRecord k q)
    (j : Fin 2) (i : Fin k) (h : i ∈ twoCoincidenceDates (twoPaths R)) :
    (ordinaryPieces R j).piece i = ∅ := by
  classical
  simp [ordinaryPieces,InventoryPieces.ofRivals,basicChoices,h]

private theorem ordinary_piece_realizes {k q : ℕ} (R : Fin 2 → RegularRecord k q)
    (j : Fin 2) (i : Fin k) (h : i ∉ twoCoincidenceDates (twoPaths R)) :
    RealizesInventoryPiece (R j).val i (.one (twoPaths R (otherRecord j))) ((ordinaryPieces R j).piece i) := by
  classical
  intro x
  simp [ordinaryPieces,InventoryPieces.ofRivals,basicChoices,h]

private theorem ordinary_no_return {k q : ℕ} (R : Fin 2 → RegularRecord k q) :
    allHitReturned (univ : Finset (Fin 2)) (fun j => (R j).val) (ordinaryPieces R) = ∅ := by
  apply allHitReturned_empty_of_missed_rival
  intro j _ i x hx
  have hOut : i ∉ twoCoincidenceDates (twoPaths R) := by
    intro h
    rw [ordinary_piece_empty R j i h] at hx
    exact notMem_empty _ hx
  have h := (ordinary_piece_realizes R j i hOut x).mp hx
  exact ⟨otherRecord j,mem_univ _,h.2.2⟩

def totalBaseAverage (k : ℕ) : ℝ :=
  (∑ i : Fin k, ((Schedule.z i+Schedule.j i:ℚ):ℝ))/(k:ℝ)

private theorem uniform_totalBase :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ k, 0 ≤ e k) ∧
      ∀ᶠ k : ℕ in atTop, Z+H-e k ≤ totalBaseAverage k := by
  obtain ⟨e,he,hZ⟩ := lateBaseAverage_uniform
  let err (k : ℕ) := max 0 (e k)+|(bumpAverage k:ℝ)-H|
  refine ⟨err,by simpa [err] using ((tendsto_const_nhds (x := (0:ℝ))).max he).add ((bumpAverage_limit.sub_const H).abs),
    fun k => add_nonneg (le_max_left ..) (abs_nonneg _),?_⟩
  filter_upwards [hZ,eventually_ge_atTop 2] with k hkZ hk
  have hk₁ : 1 < k := hk
  have hb := congrArg (fun x:ℚ=>(x:ℝ)) (bump_average_eq hk₁)
  have hz := congrArg (fun x:ℚ=>(x:ℝ)) (late_z_average hk₁ (Nat.zero_le k))
  push_cast at hb hz
  have hL : lateDates k 0 = univ := by ext i; simp
  rw [hL] at hz
  have hEq : totalBaseAverage k = (lateBaseAverage k 0:ℝ)+(bumpAverage k:ℝ) := by
    unfold totalBaseAverage
    push_cast
    rw [sum_add_distrib,add_div,hz,hb]
  have h0 := (abs_le.mp (hkZ 0 (Nat.zero_le _))).1
  have hv : 2*r^3*(Real.exp (-(0:ℝ)/k)-r)-r^4*(Real.exp (-(0:ℝ)/k)^2-r^2)/2 = Z := by
    simp [Z,c]
  simp only [Nat.cast_zero] at h0
  rw [hv] at h0
  rw [hEq]
  unfold err
  linarith only [h0,le_max_right 0 (e k),(abs_le.mp (le_rfl : |(bumpAverage k:ℝ)-H| ≤ _)).1]

private theorem ordinary_rebate_average {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 2 → RegularRecord k q) (j : Fin 2) {e : ℝ} (he : 0 ≤ e)
    (hStage : ∀ i : Fin k, premiumReference i-e ≤ (Schedule.premium i:ℝ)) :
    let E := twoCoincidenceDates (twoPaths R)
    totalBaseAverage k-lostAverage E+prefixPremiumAverage E-e-12/(k:ℝ) ≤
      ∑ i, (effectiveInventoryRebate i ((R j).val.witness i) ((ordinaryPieces R j).piece i):ℝ)/(k:ℝ) := by
  classical
  dsimp only
  let E := twoCoincidenceDates (twoPaths R)
  let l (i : Fin k) := (((E.filter fun h => h < i).card:ℝ))/(k:ℝ)
  let v (i : Fin k) := (effectiveInventoryRebate i ((R j).val.witness i) ((ordinaryPieces R j).piece i):ℝ)
  let base (i : Fin k) := ((Schedule.z i+Schedule.j i:ℚ):ℝ)
  let d := e+12/(k:ℝ)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hl0 (i : Fin k) : 0 ≤ l i := by dsimp [l]; positivity
  have hl1 (i : Fin k) : l i ≤ 1 := by
    apply (div_le_one hk').mpr
    exact_mod_cast (show (E.filter (fun h => h < i)).card ≤ k by
      simpa using card_le_univ (E.filter (fun h => h < i)))
  have hV (i : Fin k) (hi : i ∈ univ \ E) : base i+premiumReference i*l i-d ≤ v i := by
    have hin := (mem_sdiff.mp hi).2
    have hcol : twoPaths R (otherRecord j) i ≠ (R j).val.witness i :=
      fun h => hin ((otherRecord_agrees (twoPaths R) j i).mp h)
    have h := oneRival_prefix_rebate_lower hk hr hT (R j).val (twoPaths R (otherRecord j)) i hcol
      ((ordinaryPieces R j).piece i) (ordinary_piece_realizes R j i hin)
    change _ + Schedule.premium i*priorCoincidenceFraction (twoPaths R j) (twoPaths R (otherRecord j)) i - _ ≤ _ at h
    rw [twoPrior_eq] at h
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    have hP := mul_le_mul_of_nonneg_right (hStage i) (hl0 i)
    have hE := mul_le_of_le_one_right he (hl1 i)
    have hLam : (Schedule.lam i:ℝ) ≤ 1 := by exact_mod_cast (Schedule.lam_mem i).2
    have hL := mul_le_of_le_one_left (show (0:ℝ)≤12/(k:ℝ) by positivity) hLam
    change (Schedule.z i:ℝ)+(Schedule.j i:ℝ)+(Schedule.premium i:ℝ)*l i-
        (Schedule.lam i:ℝ)*(12/(k:ℝ)) ≤ v i at h'
    dsimp [d,base]
    push_cast
    linarith only [h',hP,hE,hL]
  have hsum := sum_le_sum (s := (univ : Finset (Fin k)) \ E) hV
  have hsum' := div_le_div_of_nonneg_right hsum hk'.le
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,add_div,sub_div] at hsum'
  have hCard : (((univ : Finset (Fin k)) \ E).card:ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (show ((univ : Finset (Fin k)) \ E).card≤k by
      simpa using card_le_univ ((univ : Finset (Fin k)) \ E))
  have hErr : (((univ : Finset (Fin k)) \ E).card:ℝ)*d/(k:ℝ) ≤ d := by
    rw [mul_comm,mul_div_assoc]
    exact mul_le_of_le_one_right (by dsimp [d]; positivity) ((div_le_one hk').mpr hCard)
  have hBase : (∑ i ∈ univ \ E, base i)/(k:ℝ) = totalBaseAverage k-lostAverage E := by
    dsimp [totalBaseAverage,lostAverage,base]
    rw [← sub_div]
    have h := sum_sdiff (f := base) (subset_univ E)
    dsimp [base] at h
    apply congrArg (fun t : ℝ => t/(k:ℝ))
    linarith only [h]
  have hPref : (∑ i∈ univ \ E, premiumReference i*l i)/(k:ℝ) = prefixPremiumAverage E := rfl
  have hV' : (∑ i ∈ univ \ E, v i)/(k:ℝ) = ∑ i, v i/(k:ℝ) := by
    rw [← sum_div]
    have he' : ∑ i ∈ E, v i = 0 := by
      apply sum_eq_zero
      intro i hi
      have h := ordinary_piece_empty R j i hi
      simp [v,h,effectiveInventoryRebate_empty hk]
    have h := sum_sdiff (f := v) (subset_univ E)
    rw [he',add_zero] at h
    rw [h]
  rw [hBase,hPref,hV'] at hsum'
  change totalBaseAverage k-lostAverage E+prefixPremiumAverage E-e-12/(k:ℝ) ≤ ∑ i, v i/(k:ℝ)
  dsimp [d] at hErr
  linarith only [hsum',hErr]

private theorem ordinary_cover_lower {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : Fin 2 → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j : Fin 2 => (R j).val.leftover))
    {e : ℝ} (he : 0 ≤ e) (hStage : ∀ i : Fin k, premiumReference i-e ≤ (Schedule.premium i:ℝ)) :
    let E := twoCoincidenceDates (twoPaths R)
    2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
      (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ)+
      2*(totalBaseAverage k-lostAverage E+prefixPremiumAverage E-e-12/(k:ℝ)) -
      2*(18/(k:ℝ)+2/(k:ℝ)^2) ≤ (twoCoverCost R:ℝ) := by
  dsimp only
  have h := full_inventory_price_ge_rival_budget hk (univ : Finset (Fin 2)) R (ordinaryPieces R)
    hcover (fun j _ i => InventoryPieces.ofRivals_spec _ _ _ _)
  rw [ordinary_no_return] at h
  simp only [inventoryMass,card_empty,Nat.cast_zero,zero_div,sub_zero] at h
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [← (show (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ) =
      ((allHitGoods univ (fun j => (R j).val)).card:ℝ)/Fintype.card (Good k q)
      from by simp [inventoryMass,Rat.cast_div])] at h'
  have hb := sum_le_sum (s := (univ : Finset (Fin 2)))
    fun j _ => ordinary_rebate_average hk hr hT R j he hStage
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hb h'
  unfold twoCoverCost
  push_cast
  linarith only [hb,h']

/-- The ordinary two-record pieces give the full two-record target when
the overlap is at least one fiftieth. All finite-grid errors are uniform in
the record choices and the number of columns. -/
theorem eventual_two_large_cover_budget :
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j : Fin 2 => (R j).val.leftover) →
      (1/50:ℝ) ≤ ((twoCoincidenceDates (twoPaths R)).card:ℝ)/k →
      G+3*b₂ ≤ (twoCoverCost R:ℝ) := by
  obtain ⟨s,hs,hs0,hStage⟩ := two_stage_uniform
  obtain ⟨a,ha,_,hA⟩ := uniform_totalBase
  obtain ⟨h,hh,hHit⟩ := uniform_twoHit
  let err (k : ℕ) : ℝ := 2*|(Schedule.opening k:ℝ)-opening| + 2*|(Schedule.c k:ℝ)-c| +
    h k + 2*a k + 4*s k + 2*(30/(k:ℝ)+2/(k:ℝ)^2)
  have hInv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hAux : Tendsto (fun k : ℕ => 2*(30/(k:ℝ)+2/(k:ℝ)^2)) atTop (𝓝 0) := by
    have hg := ((hInv.const_mul (30:ℝ)).add ((hInv.pow 2).const_mul (2:ℝ))).const_mul (2:ℝ)
    simpa [div_eq_mul_inv,inv_pow] using hg
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using ((((((Schedule.tendsto_opening.sub_const opening).abs.const_mul (2:ℝ)).add
      ((two_c_limit.sub_const c).abs.const_mul (2:ℝ))).add hh).add (ha.const_mul (2:ℝ))).add
      (hs.const_mul (4:ℝ))).add hAux
  have margin : 0 < (8/1000:ℝ)*(1/50)-b₂ := by norm_num [b₂]
  filter_upwards [hStage,hA,hHit,Schedule.eventually_slice_parameters,herr.eventually_lt_const margin]
    with k heStage heA heHit hk hsmall q R hcover hLarge
  obtain ⟨hk₁,hr,hT⟩ := hk
  have hk' : 0 < k := by omega
  let E := twoCoincidenceDates (twoPaths R)
  let x := (E.card:ℝ)/k
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hLost := lost_average_le hk' E (hs0 k) (fun i => (heStage i).1)
  have hPrem := tail_premium_average hk₁ E
  have hslack := ordinary_overlap_slack (x := x) (lost := lostAverage E - s k) hx
    (by linarith only [hLost]) hPrem
  have hOrd := ordinary_cover_lower hk₁ hr hT R hcover (hs0 k)
    (fun i => (heStage i).2)
  have hprob := heHit q R
  have hIdentity : 2*(opening-c)+c^2+2*(Z+H) = G+2*b₂ := by
    unfold opening U G
    ring
  have hGap := mul_le_mul_of_nonneg_left hLarge (show (0:ℝ)≤8/1000 by norm_num)
  have hOpen := (abs_le.mp (le_rfl : |(Schedule.opening k:ℝ)-opening| ≤ _)).1
  have hC := (abs_le.mp (le_rfl : |(Schedule.c k:ℝ)-c| ≤ _)).2
  change c^2+r^2*(Real.exp x-1)-h k ≤ _ at hprob
  change (8/1000:ℝ)*(1/50) ≤ (8/1000:ℝ)*x at hGap
  unfold ordinaryDeduction at hslack
  change 2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
      (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ)+
      2*(totalBaseAverage k-lostAverage E+prefixPremiumAverage E-s k-12/(k:ℝ)) -
      2*(18/(k:ℝ)+2/(k:ℝ)^2) ≤ (twoCoverCost R:ℝ) at hOrd
  dsimp [err] at hsmall
  simp only [div_eq_mul_inv] at hOrd hsmall ⊢
  linarith only [hslack,hOrd,hprob,hIdentity,hGap,hOpen,hC,heA,hsmall]

/-- Ordinary opening, full common-hit mass, and the reference rebate sums
already contribute the overlap surplus, uniformly in the witness paths. -/
theorem ordinary_reference_uniform :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (R : Fin 2 → RegularRecord k q),
        let E := twoCoincidenceDates (twoPaths R)
        let x := (E.card:ℝ)/k
        G+2*b₂+(8/1000:ℝ)*x-err k ≤ 2*((Schedule.opening k:ℝ)-(Schedule.c k:ℝ))+
          (inventoryMass (allHitGoods univ (fun j => (R j).val)):ℝ)+
          2*(totalBaseAverage k-lostAverage E+prefixPremiumAverage E) := by
  obtain ⟨s,hs,hs0,hStage⟩ := two_stage_uniform
  obtain ⟨a,ha,_,hA⟩ := uniform_totalBase
  obtain ⟨h,hh,hHit⟩ := uniform_twoHit
  let err (k : ℕ) : ℝ := 2*|(Schedule.opening k:ℝ)-opening| + 2*|(Schedule.c k:ℝ)-c| +
    h k + 2*a k + 2*s k
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (((((Schedule.tendsto_opening.sub_const opening).abs.const_mul (2:ℝ)).add
      ((two_c_limit.sub_const c).abs.const_mul (2:ℝ))).add hh).add (ha.const_mul (2:ℝ))).add
      (hs.const_mul (2:ℝ))
  refine ⟨err,herr,?_⟩
  filter_upwards [hStage,hA,hHit,eventually_ge_atTop 2] with k hStage hBase hHit hk q R
  have hk' : 0 < k := by omega
  let E := twoCoincidenceDates (twoPaths R)
  let x := (E.card:ℝ)/k
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hLost := lost_average_le hk' E (hs0 k) (fun i => (hStage i).1)
  have hPrem := tail_premium_average hk E
  have hslack := ordinary_overlap_slack (x := x) (lost := lostAverage E - s k) hx
    (by linarith only [hLost]) hPrem
  have hprob := hHit q R
  change c^2+r^2*(Real.exp x-1)-h k ≤ _ at hprob
  have hIdentity : 2*(opening-c)+c^2+2*(Z+H) = G+2*b₂ := by
    unfold opening U G
    ring
  have hOpen := (abs_le.mp (le_rfl : |(Schedule.opening k:ℝ)-opening| ≤ _)).1
  have hC := (abs_le.mp (le_rfl : |(Schedule.c k:ℝ)-c| ≤ _)).2
  unfold ordinaryDeduction at hslack
  change G+2*b₂+(8/1000:ℝ)*x-err k ≤ _
  dsimp [err]
  linarith only [hslack,hprob,hIdentity,hOpen,hC,hBase]

end
end SubadditiveProphet.Budgets.TwoRecords
