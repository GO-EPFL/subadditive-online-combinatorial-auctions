import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace SubadditiveProphet.Refined.ThreeRecords

open Finset
open scoped BigOperators

def dateBin {n m : ℕ} (i : Fin (n*m)) : Fin n :=
  ((finProdFinEquiv (m := n) (n := m)).symm i).1

def dateOffset {n m : ℕ} (i : Fin (n*m)) : Fin m :=
  ((finProdFinEquiv (m := n) (n := m)).symm i).2

theorem dateBin_index {n m : ℕ} (i : Fin (n*m)) :
    (dateOffset i).val+m*(dateBin i).val = i.val :=
  congrArg Fin.val ((finProdFinEquiv (m := n) (n := m)).apply_symm_apply i)

theorem date_in_bin {n m : ℕ} (i : Fin (n*m)) :
    ((dateBin i).val:ℝ)/n < ((i.val:ℝ)+1)/(n*m) ∧
      ((i.val:ℝ)+1)/(n*m) ≤ ((dateBin i).val+1:ℝ)/n := by
  have hmn : 0 < n*m := Nat.zero_lt_of_lt i.isLt
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_right hmn)
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_mul_pos_left hmn)
  have he : ((dateOffset i).val:ℝ)+(m:ℝ)*(dateBin i).val = i.val := by
    exact_mod_cast dateBin_index i
  have hoff := (show ((dateOffset i).val:ℝ) < m from by exact_mod_cast (dateOffset i).isLt)
  have hoff' : ((dateOffset i).val:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (dateOffset i).isLt
  have hoff₀ : 0 ≤ ((dateOffset i).val:ℝ) := Nat.cast_nonneg _
  constructor
  · apply (div_lt_div_iff₀ hn (mul_pos hn hm)).mpr
    have h : (dateBin i).val * (m:ℝ) < (i.val:ℝ)+1 := by linarith only [he,hoff₀]
    nlinarith only [mul_lt_mul_of_pos_left h hn]
  · apply (div_le_div_iff₀ (mul_pos hn hm) hn).mpr
    have h : (i.val:ℝ)+1 ≤ ((dateBin i).val+1:ℝ)*m := by linarith only [he,hoff']
    nlinarith only [mul_le_mul_of_nonneg_left h hn.le]

theorem dateBin_card_le {n m : ℕ} (S : Finset (Fin (n*m))) (j : Fin n) :
    (S.filter fun i => dateBin i=j).card ≤ m := by
  let P := S.filter fun i => dateBin i=j
  have hinj : Set.InjOn (fun i : Fin (n*m) => dateOffset i) P := by
    intro i hi l hl he
    have hi' := (mem_filter.mp hi).2
    have hl' := (mem_filter.mp hl).2
    apply (finProdFinEquiv (m := n) (n := m)).symm.injective
    exact Prod.ext (hi'.trans hl'.symm) he
  have h := card_le_card_of_injOn (fun i : Fin (n*m) => dateOffset i)
    (t := (univ : Finset (Fin m))) (fun _ _ => mem_univ _) hinj
  simpa only [card_univ,Fintype.card_fin] using h

noncomputable def binMass {n m : ℕ} (S : Finset (Fin (n*m))) (j : Fin n) : ℝ :=
  ((S.filter fun i => dateBin i=j).card:ℝ)/(n*m)

theorem binMass_range {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (S : Finset (Fin (n*m))) (j : Fin n) : 0 ≤ binMass S j ∧ binMass S j ≤ 1/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc : ((S.filter fun i => dateBin i=j).card:ℝ) ≤ (m:ℝ) := by exact_mod_cast dateBin_card_le S j
  refine ⟨by unfold binMass; positivity, ?_⟩
  unfold binMass
  apply (div_le_div_iff₀ (mul_pos hn' hm') hn').mpr
  nlinarith only [mul_le_mul_of_nonneg_right hc hn'.le]

theorem sum_binMass {n m : ℕ} (S : Finset (Fin (n*m))) :
    (∑ j : Fin n, binMass S j) = (S.card:ℝ)/(n*m) := by
  unfold binMass
  rw [← sum_div,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  simp

theorem weighted_binMass_eq {n m : ℕ} (S : Finset (Fin (n*m))) (f : Fin n → ℝ) :
    (∑ i ∈ S, f (dateBin i))/(n*m) = ∑ j : Fin n, binMass S j*f j := by
  have h := sum_fiberwise_eq_sum_filter S univ (@dateBin n m) (fun i : Fin (n*m) => f (dateBin i))
  have he : S.filter (fun i => dateBin i ∈ (univ : Finset (Fin n))) = S := by simp
  rw [he] at h
  unfold binMass
  simp_rw [div_mul_eq_mul_div,← sum_div]
  apply congrArg (fun z : ℝ => z/(n*m))
  rw [← h]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _i ∈ S.filter (fun i => dateBin i = j), f j :=
      sum_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)
    _ = _ := by rw [sum_const,nsmul_eq_mul]


theorem dateBin_lt_implies_date_lt {n m : ℕ} {i j : Fin (n*m)}
    (h : dateBin i < dateBin j) : i<j := by
  have hi := dateBin_index i
  have hj := dateBin_index j
  have hOff := (dateOffset i).isLt
  have hh := Nat.mul_le_mul_left m (show (dateBin i).val+1 ≤ (dateBin j).val from h)
  rw [Nat.mul_add,Nat.mul_one] at hh
  change i.val<j.val
  omega

/-- The whole future bins occupy exactly their nominal fractions on an
aligned market mesh. -/
theorem whole_bin_suffix_average {n m : ℕ} (hn : 0<n) (hm : 0<m) (z : Fin n)
    (f : Fin n → ℝ) :
    (∑ i ∈ (univ : Finset (Fin (n*m))).filter (fun i => z<dateBin i), f (dateBin i))/((n*m:ℕ):ℝ) =
      (∑ j ∈ (univ : Finset (Fin n)).filter (z < ·), f j)/(n:ℝ) := by
  classical
  rw [sum_filter,sum_filter]
  have h := Fintype.sum_equiv (finProdFinEquiv (m := n) (n := m))
    (fun a : Fin n × Fin m => if z<a.1 then f a.1 else 0)
    (fun i => if z<dateBin i then f (dateBin i) else 0) (fun a => by simp [dateBin])
  rw [← h,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [hmR,hnR]

/-- Omitting all positions in the current bin leaves a genuine lower
bound on the future rate at any particular position. -/
theorem aligned_suffix_rate_lower {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (i : Fin (n*m)) (f : Fin n → ℝ) (hF : ∀ j, 0 ≤ f j) :
    (∑ j ∈ (univ : Finset (Fin n)).filter (dateBin i < ·), f j)/(n:ℝ) ≤
      (∑ j ∈ (univ : Finset (Fin (n*m))).filter (i < ·), f (dateBin j))/((n*m:ℕ):ℝ) := by
  rw [← whole_bin_suffix_average hn hm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hF (dateBin j))
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,dateBin_lt_implies_date_lt (mem_filter.mp hj).2⟩


/-- On an aligned grid the ordinary sum over all dates is exactly the
mean of any step function indexed by its bin. -/
theorem whole_grid_average {n m : ℕ} (hm : 0<m) (f : Fin n → ℝ) :
    (∑ i : Fin (n*m), f (dateBin i))/((n*m:ℕ):ℝ) = (∑ j : Fin n, f j)/(n:ℝ) := by
  have h := Fintype.sum_equiv (finProdFinEquiv (m := n) (n := m))
    (fun a : Fin n × Fin m => f a.1) (fun i => f (dateBin i)) (fun a => by simp [dateBin])
  rw [← h,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,Nat.cast_mul]
  rw [mul_comm (m:ℝ) (∑ j : Fin n, f j),←mul_div_mul_right (∑ j : Fin n, f j) (n:ℝ)
    (show (m:ℝ)≠0 by exact_mod_cast hm.ne')]

/-- Each bin in the complete aligned partition contains exactly the same
number of finite market dates. -/
theorem dateBin_card_eq {n m : ℕ} (j : Fin n) :
    ((univ : Finset (Fin (n*m))).filter (fun i => dateBin i=j)).card=m := by
  let e : Fin m ↪ Fin (n*m) :=
    ⟨fun l => finProdFinEquiv (j,l),fun u v h =>
      congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have he : (univ : Finset (Fin (n*m))).filter (fun i => dateBin i=j)=
      (univ : Finset (Fin m)).map e := by
    ext i
    simp only [mem_filter,mem_map,mem_univ,true_and]
    constructor
    · intro h
      have he : (finProdFinEquiv (m := n) (n := m)).symm i = (j,dateOffset i) :=
        Prod.ext h rfl
      exact ⟨dateOffset i,by
        change finProdFinEquiv (j,dateOffset i)=i
        rw [← he,Equiv.apply_symm_apply]⟩
    · rintro ⟨l,rfl⟩
      simp [e,dateBin]
  rw [he,card_map,card_univ,Fintype.card_fin]

theorem binMass_univ_eq {n m : ℕ} (hm : 0<m) (j : Fin n) :
    binMass (univ : Finset (Fin (n*m))) j = 1/(n:ℝ) := by
  unfold binMass
  rw [dateBin_card_eq]
  calc
    _ = (1*(m:ℝ))/((n:ℝ)*(m:ℝ)) := by rw [one_mul]
    _ = _ := mul_div_mul_right 1 (n:ℝ) (show (m:ℝ)≠0 by exact_mod_cast hm.ne')

end SubadditiveProphet.Refined.ThreeRecords
