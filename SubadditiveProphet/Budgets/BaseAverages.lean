import SubadditiveProphet.Budgets.DateExtrema
import SubadditiveProphet.Construction.SliceSum

/-! Finite base rebate averages on a suffix and after deleting arbitrary dates. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology
noncomputable section

private theorem survival_card_tail (k m : ℕ) (w : ℚ) :
    ∑ i ∈ lateDates k m, w^(i.val) = ∑ i ∈ Finset.Ico m k, w^i := by
  rw [← lateDates_map_val k m,Finset.sum_map]
  rfl

theorem late_survival_average {k m : ℕ} (hm : m ≤ k) :
    (∑ i ∈ lateDates k m, Schedule.u i)/(k:ℚ) =
      (Schedule.w k)^m-Schedule.r k := by
  have h := geom_sum_Ico_mul_neg (Schedule.w k) hm
  rw [show 1-Schedule.w k = (1:ℚ)/k by unfold Schedule.w; ring] at h
  simpa only [Schedule.u,Schedule.r,survival_card_tail,div_eq_mul_inv,one_mul] using h

private theorem late_survival_sq_average {k m : ℕ} (hk : 1 < k) (hm : m ≤ k) :
    (∑ i ∈ lateDates k m, (Schedule.u i)^2)/(k:ℚ) =
      (((Schedule.w k)^m)^2-(Schedule.r k)^2)/(1+Schedule.w k) := by
  let w := Schedule.w k
  have wh : 0 < 1+w := by linarith [Schedule.w_pos hk]
  have h := geom_sum_Ico_mul_neg (w^2) hm
  rw [show 1-w^2 = (1/(k:ℚ))*(1+w) by dsimp [w]; unfold Schedule.w; ring] at h
  have hpow (j : ℕ) : ((w^j)^2)=(w^2)^j := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hs : (∑ i ∈ lateDates k m, (Schedule.u i)^2) =
      ∑ i ∈ Finset.Ico m k, (w^2)^i := by
    simp only [Schedule.u,← show w=Schedule.w k from rfl,hpow,survival_card_tail]
  apply (eq_div_iff wh.ne').2
  rw [← hpow m,← hpow k] at h
  rw [hs]
  change _ = (w^m)^2-(w^k)^2
  linear_combination h

private theorem z_in_survival {k : ℕ} (hk : 1 < k) (i : Fin k) :
    Schedule.z i = (Schedule.r k)^3/(Schedule.w k)*((2:ℚ)*Schedule.u i-
      Schedule.r k*(Schedule.u i)^2) := by
  have h := Schedule.lam_mul_u_mul_w i
  unfold Schedule.z Schedule.a
  field_simp [(Schedule.w_pos hk).ne']
  linear_combination (Schedule.r k)^2 * Schedule.u i *
    (2-Schedule.r k*Schedule.u i) * h

theorem z_antitone {k : ℕ} (hk : 1 < k) : Antitone (fun i : Fin k => Schedule.z i) := by
  intro i j hij
  let w := Schedule.w k
  let r := Schedule.r k
  have hr : 0 ≤ r := pow_nonneg (Schedule.w_pos hk).le _
  have hr' : r ≤ 1 := pow_le_one₀ (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le
  have hu : Schedule.u j ≤ Schedule.u i :=
    pow_le_pow_of_le_one (Schedule.w_pos hk).le (Schedule.w_lt_one (by omega)).le hij
  have hui : 0 ≤ Schedule.u i := pow_nonneg (Schedule.w_pos hk).le _
  have huj : 0 ≤ Schedule.u j := pow_nonneg (Schedule.w_pos hk).le _
  have hf : 0 ≤ 2-r*(Schedule.u i+Schedule.u j) := by
    have h := mul_le_mul hr' (show Schedule.u i+Schedule.u j ≤ 2 by
      linarith [Schedule.u_le_one hk i,Schedule.u_le_one hk j]) (add_nonneg hui huj) (by norm_num)
    linarith
  simp only [z_in_survival hk]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg hr _) (Schedule.w_pos hk).le)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) hf]

/-- Exact suffix average of the base rebate, given the count of omitted dates. -/
def lateBaseAverage (k m : ℕ) : ℚ :=
  let w := Schedule.w k
  let r := Schedule.r k
  let y := w^m
  r^3/w*(2*(y-r)-r*(y^2-r^2)/(1+w))

theorem late_z_average {k m : ℕ} (hk : 1 < k) (hm : m ≤ k) :
    (∑ i ∈ lateDates k m, Schedule.z i)/(k:ℚ) = lateBaseAverage k m := by
  have ha := late_survival_average hm
  have hb := late_survival_sq_average hk hm
  have he : ∑ i ∈ lateDates k m, Schedule.z i =
      (Schedule.r k)^3/Schedule.w k*
        (2*(∑ i ∈ lateDates k m, Schedule.u i)-
          Schedule.r k*(∑ i ∈ lateDates k m, (Schedule.u i)^2)) := by
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [z_in_survival hk]; ring
  unfold lateBaseAverage
  rw [he]
  calc
    _ = (Schedule.r k)^3/Schedule.w k*(2*((∑ i ∈ lateDates k m, Schedule.u i)/k)-
        Schedule.r k*((∑ i ∈ lateDates k m, (Schedule.u i)^2)/k)) := by ring
    _ = _ := by rw [ha,hb]; ring

def bumpAverage (k : ℕ) : ℚ :=
  let r := Schedule.r k
  let c := Schedule.c k
  r^3*c/2*(c-(1-r^2)/(1+Schedule.w k))+
    Schedule.boost k*((91*k/500:ℕ):ℚ)/k

theorem bump_average_eq {k : ℕ} (hk : 1 < k) :
    (∑ i : Fin k, Schedule.j i)/(k:ℚ) = bumpAverage k := by
  have hb : (∑ i : Fin k, if Schedule.early i then Schedule.boost k else 0) =
      ((91*k/500:ℕ):ℚ)*Schedule.boost k := by
    rw [← sum_filter,sum_const,Schedule.early_count,nsmul_eq_mul]
  have hj (i : Fin k) : Schedule.j i =
      (Schedule.r k)^3*Schedule.c k/2*(Schedule.u i-(Schedule.u i)^2)+
      if Schedule.early i then Schedule.boost k else 0 := by
    unfold Schedule.j
    ring
  unfold bumpAverage
  simp_rw [hj,sum_add_distrib, ← mul_sum,sum_sub_distrib,hb]
  calc
    _ = (Schedule.r k)^3*Schedule.c k/2*(((∑ i : Fin k, Schedule.u i)/k)-
        ((∑ i : Fin k, (Schedule.u i)^2)/k))+Schedule.boost k*((91*k/500:ℕ):ℚ)/k := by ring
    _ = _ := by rw [Schedule.average_u,Schedule.average_u_sq _ hk]

def finiteJMax (k : ℕ) : ℚ := (Schedule.r k)^3*Schedule.c k/8

theorem finite_jMax_dom {k : ℕ} (hk : 1 < k) (hT : 5/6 ≤ Schedule.expT k) (i : Fin k) :
    Schedule.j i ≤ finiteJMax k := by
  have hg : 0 ≤ (Schedule.r k)^3*Schedule.c k :=
    mul_nonneg (pow_nonneg (pow_nonneg (Schedule.w_pos hk).le _) _) (Schedule.c_pos hk).le
  unfold Schedule.j finiteJMax
  split_ifs with he
  · have hu := (Schedule.expT_le_u_of_early hk i he)
    have hsmall {a : ℚ} (ha : 5/6 ≤ a) : a*(1-a) ≤ 5/36 := by
      nlinarith only [mul_nonneg (show 0 ≤ a-5/6 by linarith) (show 0 ≤ a-1/6 by linarith)]
    have hprod1 := mul_le_mul_of_nonneg_left (hsmall (hT.trans hu)) hg
    have hprod2 := mul_le_mul_of_nonneg_left (hsmall hT) hg
    unfold Schedule.boost
    nlinarith only [hprod1,hprod2,hg]
  · have h := mul_le_mul_of_nonneg_left (show Schedule.u i*(1-Schedule.u i) ≤ 1/4 by
      nlinarith only [sq_nonneg (Schedule.u i-1/2)]) hg
    nlinarith only [h]

/-- Deleting any (m) dates loses at most their maximum bump amounts and
the base rebates of the first (m) dates. -/
theorem nonunanimous_average_ge {k : ℕ} (hk : 1 < k) (hT : 5/6 ≤ Schedule.expT k)
    (E : Finset (Fin k)) :
    lateBaseAverage k E.card+bumpAverage k-finiteJMax k*(E.card:ℚ)/k ≤
      (∑ i ∈ univ \ E, (Schedule.z i+Schedule.j i))/(k:ℚ) := by
  have hE : E.card ≤ k := by simpa using card_le_univ E
  have hk' : 0 < (k:ℚ) := by positivity
  have hc : (univ \ E).card = k-E.card := by
    rw [card_sdiff_of_subset (subset_univ E),card_univ,Fintype.card_fin]
  have h := lateDates_min_sum (univ \ E) (fun i => (Schedule.z i : ℝ))
    (fun _ _ hij => Rat.cast_le.2 (z_antitone hk hij))
  rw [hc,show k-(k-E.card)=E.card by omega] at h
  have hz : (∑ i ∈ lateDates k E.card, Schedule.z i) ≤ ∑ i ∈ univ \ E, Schedule.z i := by exact_mod_cast h
  have hz' := div_le_div_of_nonneg_right hz hk'.le
  rw [late_z_average hk hE] at hz'
  have hJ := sum_sdiff (f := fun i : Fin k => Schedule.j i) (subset_univ E)
  have hh : (∑ i ∈ E, Schedule.j i) ≤ (E.card:ℚ)*finiteJMax k := by
    exact (sum_le_sum fun i _ => finite_jMax_dom hk hT i).trans_eq (by simp [nsmul_eq_mul])
  have hj := div_le_div_of_nonneg_right
    (show (∑ i : Fin k, Schedule.j i)-(E.card:ℚ)*finiteJMax k ≤ ∑ i ∈ univ \ E, Schedule.j i by
      linarith only [hJ,hh]) hk'.le
  rw [sub_div,bump_average_eq hk,mul_comm (E.card:ℚ)] at hj
  rw [sum_add_distrib,add_div]
  linarith only [hz',hj]

end
end SubadditiveProphet.Budgets
