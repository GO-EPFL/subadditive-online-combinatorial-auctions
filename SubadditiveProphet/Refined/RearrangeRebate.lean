import SubadditiveProphet.Refined.UnanimousRebate
import SubadditiveProphet.Refined.BaseTail

namespace SubadditiveProphet.Refined
open Finset
open SubadditiveProphet.Schedule (w u a lam w_pos w_lt_one lam_mul_u_mul_w)
local notation "rk" => SubadditiveProphet.Schedule.r

private def factor {k : ℕ} (i : Fin k) : ℚ := if Schedule.early i then 21/16 else 1

private def compressedRate (k : ℕ) (v : ℚ) (z l : ℕ) : ℚ :=
  let y := (w k)^(z+l)
  y*(2*v-v^2*rk k*y+(13/20)*(l:ℚ)/k)

private theorem factor_mem {k : ℕ} (i : Fin k) : factor i ∈ Set.Icc (1:ℚ) (21/16) := by
  unfold factor
  split_ifs <;> norm_num

private theorem factor_antitone {k : ℕ} : Antitone (@factor k) := by
  intro i j hij
  change i.val ≤ j.val at hij
  unfold factor
  split_ifs with hj hi hi
  · exact le_rfl
  · have h : Schedule.early i := by dsimp [Schedule.early] at *; omega
    exact (hi h).elim
  · norm_num
  · exact le_rfl

private theorem compressedRate_antitone {k : ℕ} (hk : 1 < k) (hr : rk k ≤ 3/8)
    {v : ℚ} (hv : v ∈ Set.Icc 1 (21/16)) (z : ℕ) :
    Antitone (compressedRate k v z) := by
  apply antitone_nat_of_succ_le
  intro l
  let y := (w k)^(z+l)
  have hw := (w_pos hk).le
  have hw₁ := (w_lt_one (by omega : 0 < k)).le
  have hy : 0 ≤ y := pow_nonneg hw _
  have hy₁ : y ≤ 1 := pow_le_one₀ hw hw₁
  have hr₀ : 0 ≤ rk k := pow_nonneg hw _
  have hv₀ : 0 ≤ v := (by norm_num : (0:ℚ) ≤ 1).trans hv.1
  have hvr : v*rk k ≤ 1/2 := by
    have h := mul_le_mul hv.2 hr hr₀ (by norm_num : (0:ℚ) ≤ 21/16)
    exact h.trans (by norm_num)
  have h₁ : v^2*rk k*y*(1+w k) ≤ v := by
    calc
      _ = v*(v*rk k)*y*(1+w k) := by ring
      _ ≤ v*(1/2)*1*2 := by
        have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvr hv₀) hy
        have h₃ := mul_le_mul_of_nonneg_left hy₁ (show 0 ≤ v*(1/2) by positivity)
        exact mul_le_mul (h₂.trans h₃) (by linarith only [hw₁]) (by positivity) (by positivity)
      _ = _ := by ring
  have h₂ : w k-(l:ℚ)/k ≤ 1 := sub_le_self _ (by positivity) |>.trans hw₁
  have h₃ : v^2*rk k*y*(1+w k)-2*v+(13/20)*(w k-(l:ℚ)/k) ≤ 0 := by
    linarith only [h₁,h₂,hv.1]
  have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hStep : compressedRate k v z (l+1) - compressedRate k v z l =
      y/k*(v^2*rk k*y*(1+w k)-2*v+(13/20)*(w k-(l:ℚ)/k)) := by
    unfold compressedRate
    rw [show z+(l+1)=z+l+1 by omega,pow_succ,Nat.cast_add,Nat.cast_one]
    dsimp only [y]
    unfold w
    field_simp
    ring
  apply sub_nonpos.mp
  rw [hStep]
  exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hy (by positivity)) h₃

private theorem compressedRate_mono_factor {k : ℕ} (hk : 1 < k) (hr : rk k ≤ 3/8)
    {v v' : ℚ} (hv : v ∈ Set.Icc 1 (21/16)) (hv' : v' ∈ Set.Icc 1 (21/16))
    (hle : v ≤ v') (z l : ℕ) :
    compressedRate k v z l ≤ compressedRate k v' z l := by
  let y := (w k)^(z+l)
  have hy : 0 ≤ y := pow_nonneg (w_pos hk).le _
  have hy₁ : y ≤ 1 := pow_le_one₀ (w_pos hk).le (w_lt_one (by omega : 0 < k)).le
  have hr₀ : 0 ≤ rk k := pow_nonneg (w_pos hk).le _
  have hvSum : 0 ≤ v+v' := by linarith only [hv.1,hv'.1]
  have h₂ : rk k*y*(v+v') ≤ 2 := by
    have h := mul_le_mul hr hy₁ hy (by norm_num : (0:ℚ) ≤ 3/8)
    have h' := mul_le_mul h (show v+v' ≤ 42/16 by linarith only [hv.2,hv'.2]) hvSum
      (by norm_num : (0:ℚ) ≤ 3/8*1)
    exact h'.trans (by norm_num)
  have h := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hle)) (sub_nonneg.mpr h₂)
  unfold compressedRate
  change y*(2*v-v^2*rk k*y+(13/20)*(l:ℚ)/k) ≤ y*(2*v'-v'^2*rk k*y+(13/20)*(l:ℚ)/k)
  nlinarith only [h]

private theorem overlapBasicRebate_eq {k : ℕ} (hk : 1 < k) (i : Fin k) (l z : ℕ)
    (hz : i.val = z+l) :
    Schedule.overlapBasicRebate i l = (rk k)^3/w k*compressedRate k (factor i) z l := by
  have h := lam_mul_u_mul_w i
  have hA : lam i*(a i)^2 = (rk k)^3/w k*u i := by
    unfold a
    field_simp [(w_pos hk).ne']
    linear_combination (rk k)^2*u i*h
  unfold Schedule.overlapBasicRebate compressedRate
  rw [firstBasicRebate_eq hk i,show (13/20:ℚ)*lam i*(a i)^2 =
    (13/20:ℚ)*(lam i*(a i)^2) by ring,hA]
  change basicRate (factor i) i + (13/20)*(rk k^3/w k*u i)*(l:ℚ)/k = _
  unfold basicRate
  simp only [u,hz]
  ring

theorem packed_realizes_rebate_lower {k : ℕ} (hk : 1 < k) (hr : rk k ≤ 3/8)
    (E : Finset (Fin k)) (i : (univ \ E : Finset (Fin k))) :
    Schedule.overlapBasicRebate (packedDate E i) E.card ≤
      Schedule.overlapBasicRebate i.val (prefixCount E i.val) := by
  let z := prefixCount (univ \ E) i.val
  let j := packedDate E i
  have h₁ : i.val.val = z + prefixCount E i.val := by
    have h := prefixCount_add_complement E i.val
    dsimp [z]
    omega
  have h₂ : j.val = z + E.card := by dsimp [j,packedDate,z]; omega
  have h₃ : prefixCount E i.val ≤ E.card := card_le_card (filter_subset ..)
  have h₄ : i.val ≤ j := by change i.val.val ≤ j.val; omega
  rw [overlapBasicRebate_eq hk _ _ z h₂,overlapBasicRebate_eq hk _ _ z h₁]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by have := w_pos hk; unfold SubadditiveProphet.Schedule.r; positivity) (w_pos hk).le)
  exact (compressedRate_antitone hk hr (factor_mem j) z h₃).trans
    (compressedRate_mono_factor hk hr (factor_mem j) (factor_mem i.val) (factor_antitone h₄) _ _)

theorem packed_rebate_sum_lower {k : ℕ} (hk : 1 < k) (hr : rk k ≤ 3/8) (E : Finset (Fin k)) :
    (∑ i ∈ Budgets.lateDates k E.card, Schedule.overlapBasicRebate i E.card) ≤
      ∑ i ∈ univ \ E, Schedule.overlapBasicRebate i (prefixCount E i) := by
  classical
  rw [← packedDate_image E,sum_map,← Finset.sum_attach (s := univ \ E)]
  apply sum_le_sum
  intro i _
  exact packed_realizes_rebate_lower hk hr E i

end SubadditiveProphet.Refined
