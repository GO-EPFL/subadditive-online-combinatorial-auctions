import SubadditiveProphet.Budgets.HarrisFactor

/-! Pair partition and four-record shared-hit lower bounds for a Bernoulli test family. -/
namespace SubadditiveProphet.Budgets
open Finset IndependentTests
noncomputable section

variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]

private def hitIndicator (T : Finset α) (Z : Finset α) : ℚ := if ¬Disjoint Z T then 1 else 0

omit [Fintype α] in
private theorem hitIndicator_mono (T : Finset α) : Monotone (hitIndicator T) := by
  intro X Y h
  by_cases hX : Disjoint X T
  · unfold hitIndicator
    simp only [hX,not_true_eq_false,if_false]
    split_ifs <;> norm_num
  · have hY : ¬Disjoint Y T := fun hD => hX (hD.mono_left h)
    simp [hitIndicator,hX,hY]

omit [Fintype α] in
private theorem hitIndicator_nonneg (T Z : Finset α) : 0≤hitIndicator T Z := by
  unfold hitIndicator
  split_ifs <;> norm_num

private theorem expect_hitIndicator {p : ℚ} (hp : 0≤p) (hp' : p≤1) (T : Finset α) :
    (independentHits p hp hp').expect (hitIndicator T) = 1-(1-p)^T.card := by
  let P : Law (Finset α) := independentHits p hp hp'
  have heq : hitIndicator T = fun Z => 1-(if Disjoint Z T then 1 else 0) := by
    funext Z
    by_cases h : Disjoint Z T <;> simp [hitIndicator,h]
  rw [heq]
  change P.expect _ = _
  rw [show P.expect (fun Z => 1-(if Disjoint Z T then 1 else 0)) =
      1-P.expect (fun Z => if Disjoint Z T then 1 else 0) by
    simp only [Law.expect,mul_sub,mul_one,sum_sub_distrib,P.total]]
  rw [show P = independentHits p hp hp' from rfl,independentHits_expect_disjoint]

private theorem expect_pair {p : ℚ} (hp : 0≤p) (hp' : p≤1) (A B : Finset α) :
    (independentHits p hp hp').expect (fun Z => hitIndicator A Z*hitIndicator B Z) =
      1-(1-p)^A.card-(1-p)^B.card+(1-p)^(A ∪ B).card := by
  let P : Law (Finset α) := independentHits p hp hp'
  have heq : (fun Z => hitIndicator A Z*hitIndicator B Z) = fun Z =>
      1-(if Disjoint Z A then (1:ℚ) else 0)-(if Disjoint Z B then 1 else 0)+
        (if Disjoint Z (A ∪ B) then 1 else 0) := by
    funext Z
    by_cases ha : Disjoint Z A <;> by_cases hb : Disjoint Z B <;>
      simp [hitIndicator,disjoint_union_right,ha,hb]
  change P.expect _ = _
  rw [heq]
  rw [show P.expect (fun Z => 1-(if Disjoint Z A then (1:ℚ) else 0)-
      (if Disjoint Z B then 1 else 0)+(if Disjoint Z (A ∪ B) then 1 else 0)) =
      1-P.expect (fun Z => if Disjoint Z A then 1 else 0)-
        P.expect (fun Z => if Disjoint Z B then 1 else 0)+P.expect (fun Z => if Disjoint Z (A ∪ B) then 1 else 0) by
    simp only [Law.expect,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,P.total]]
  simp only [P,independentHits_expect_disjoint]

/-- Two pairs and a singleton give a product lower bound by Harris. -/
theorem paired_residual_hit {p : ℚ} (hp : 0≤p) (hp' : p≤1)
    (J : Finset ι) (T : ι → Finset α) (a b c d j : ι)
    (hJ : J = {a,b,c,d,j}) (n : ℕ) (hn : ∀ l ∈ J, (T l).card=n) :
    let w := 1-p
    (1-w^n)*(1-2*w^n+w^((T a) ∪ (T b)).card)*(1-2*w^n+w^((T c) ∪ (T d)).card) ≤
      wholeHitProbability (independentHits p hp hp') (testHits J T) J := by
  classical
  let P : Law (Finset α) := independentHits p hp hp'
  let f (Z : Finset α) := hitIndicator (T a) Z*hitIndicator (T b) Z
  let g (Z : Finset α) := hitIndicator (T c) Z*hitIndicator (T d) Z
  let h (Z : Finset α) := hitIndicator (T j) Z
  have hf : Monotone f ∧ ∀ Z, 0≤f Z :=
    ⟨fun X Y hXY => mul_le_mul (hitIndicator_mono _ hXY) (hitIndicator_mono _ hXY)
      (hitIndicator_nonneg _ _) (hitIndicator_nonneg _ _),fun Z => mul_nonneg (hitIndicator_nonneg _ _) (hitIndicator_nonneg _ _)⟩
  have hg : Monotone g ∧ ∀ Z, 0≤g Z :=
    ⟨fun X Y hXY => mul_le_mul (hitIndicator_mono _ hXY) (hitIndicator_mono _ hXY)
      (hitIndicator_nonneg _ _) (hitIndicator_nonneg _ _),fun Z => mul_nonneg (hitIndicator_nonneg _ _) (hitIndicator_nonneg _ _)⟩
  have th := harris_hits_product hp hp' [h,f,g] (by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨hitIndicator_mono _,hitIndicator_nonneg _⟩
    · exact hf
    · exact hg)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at th
  have heq : (fun Z => h Z*(f Z*g Z)) = (fun Z => if J ⊆ testHits J T Z then (1:ℚ) else 0) := by
    funext Z
    have hz : (J ⊆ testHits J T Z) ↔ ¬Disjoint Z (T a) ∧ ¬Disjoint Z (T b) ∧
        ¬Disjoint Z (T c) ∧ ¬Disjoint Z (T d) ∧ ¬Disjoint Z (T j) := by
      simp only [hJ,insert_subset_iff,singleton_subset_iff,testHits,mem_filter]
      simp
    simp only [hz]
    unfold h f g hitIndicator
    by_cases ha : Disjoint Z (T a) <;> by_cases hb : Disjoint Z (T b) <;>
      by_cases hc : Disjoint Z (T c) <;> by_cases hd : Disjoint Z (T d) <;>
      by_cases hj : Disjoint Z (T j) <;> simp [ha,hb,hc,hd,hj]
  rw [heq] at th
  change P.expect h*(P.expect f*P.expect g) ≤ wholeHitProbability P _ _ at th
  have hn' (l : ι) (hl : l=a ∨ l=b ∨ l=c ∨ l=d ∨ l=j) := hn l (by simpa [hJ] using hl)
  have hh : P.expect h=1-(1-p)^n := by
    rw [show h=hitIndicator (T j) from rfl,show P = independentHits p hp hp' from rfl,expect_hitIndicator,hn' _ (by simp)]
  have hfa := expect_pair hp hp' (T a) (T b)
  have hgc := expect_pair hp hp' (T c) (T d)
  change P.expect f = _ at hfa
  change P.expect g = _ at hgc
  rw [hn' a (by simp),hn' b (by simp)] at hfa
  rw [hn' c (by simp),hn' d (by simp)] at hgc
  rw [hh,hfa,hgc] at th
  dsimp only
  convert th using 1
  ring

/-- The selected hits cover all records except the unique excluded record
for each group of shared tests. Subtract the probability of that exception. -/
theorem shared_residual_hit {p : ℚ} (hp : 0≤p) (hp' : p≤1)
    (J : Finset ι) (T : ι → Finset α) (A : ι → Finset α) (n : ℕ)
    (hn : ∀ j ∈ J, (T j).card=n)
    (hmiss : ∀ j ∈ J, Disjoint (A j) (T j))
    (hhit : ∀ j ∈ J, ∀ l ∈ J, j≠l → A j ⊆ T l) :
    let w := 1-p
    1-w^(J.biUnion A).card-w^n*(∑ j ∈ J, (1-w^(A j).card)) ≤
      wholeHitProbability (independentHits p hp hp') (testHits J T) J := by
  classical
  let P : Law (Finset α) := independentHits p hp hp'
  let B := J.biUnion A
  let I (j : ι) (Z : Finset α) : ℚ := if ¬Disjoint Z (A j) ∧ Disjoint Z (T j) then 1 else 0
  have H (Z : Finset α) : hitIndicator B Z-(∑ j ∈ J, I j Z) ≤
      (if J ⊆ testHits J T Z then 1 else 0) := by
    have H₀ : 0 ≤ ∑ j ∈ J, I j Z := sum_nonneg fun j _ => by unfold I; split_ifs <;> norm_num
    by_cases hZ : Disjoint Z B
    · simpa [hitIndicator,hZ] using sub_nonpos.mpr H₀ |>.trans (by split_ifs <;> norm_num)
    · by_cases hb : J ⊆ testHits J T Z
      · rw [hitIndicator,if_pos hZ,if_pos hb]
        linarith only [H₀]
      · rw [if_neg hb]
        have hout : ∃ j ∈ J, Disjoint Z (T j) := by
          by_contra! hh
          exact hb fun j hj => mem_filter.mpr ⟨hj,hh j hj⟩
        obtain ⟨j,hj,hDj⟩ := hout
        have ha : ¬Disjoint Z (A j) := by
          intro hA
          apply hZ
          apply disjoint_left.mpr
          intro t ht hB
          obtain ⟨l,hl,htl⟩ := mem_biUnion.mp hB
          by_cases he : l=j
          · subst l
            exact disjoint_left.mp hA ht htl
          · exact disjoint_left.mp hDj ht (hhit l hl j hj he htl)
        have h1 := single_le_sum (f := fun j => I j Z)
          (fun l _ => by unfold I; split_ifs <;> norm_num) hj
        have hI₁ : I j Z = 1 := by simp [I,ha,hDj]
        rw [hI₁] at h1
        simp only [hitIndicator,if_pos hZ]
        linarith only [h1]
  have hI (j : ι) (hj : j∈J) : P.expect (I j)=(1-p)^n*(1-(1-p)^(A j).card) := by
    have hEq : I j = fun Z => (if Disjoint Z (T j) then (1:ℚ) else 0)-
        (if Disjoint Z (T j ∪ A j) then 1 else 0) := by
      funext Z
      by_cases h₁ : Disjoint Z (T j) <;> by_cases h₂ : Disjoint Z (A j) <;>
        simp [I,disjoint_union_right,h₁,h₂]
    rw [hEq]
    rw [show P.expect (fun Z => (if Disjoint Z (T j) then (1:ℚ) else 0)-
        (if Disjoint Z (T j ∪ A j) then 1 else 0)) =
        P.expect (fun Z => if Disjoint Z (T j) then 1 else 0)-
        P.expect (fun Z => if Disjoint Z (T j ∪ A j) then 1 else 0) by
      simp only [Law.expect,mul_sub,sum_sub_distrib]]
    rw [show P = independentHits p hp hp' from rfl,independentHits_expect_disjoint,
      independentHits_expect_disjoint,card_union_of_disjoint (hmiss j hj).symm,hn j hj,pow_add]
    ring
  have he := P.expect_mono H
  change P.expect _ ≤ wholeHitProbability P _ _ at he
  rw [show P.expect (fun Z => hitIndicator B Z-(∑ j ∈ J, I j Z)) =
      P.expect (hitIndicator B)-(∑ j ∈ J, P.expect (I j)) by
    simp only [Law.expect,mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm]] at he
  rw [show P.expect (hitIndicator B)=1-(1-p)^B.card from expect_hitIndicator hp hp' B,
    sum_congr rfl hI,← mul_sum] at he
  exact he

end
end SubadditiveProphet.Budgets
