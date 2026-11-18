import SubadditiveProphet.Budgets.FiveFiniteHits
import SubadditiveProphet.Budgets.FiveSmall
import SubadditiveProphet.Construction.SurvivalLimit
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Uniform scalar versions of the two five-record overlap estimates. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

private theorem abs_mul_sub_le {a b A B K L : ℝ} (ha : |a|≤K) (hB : |B|≤L) :
    |a*b-A*B|≤K*|b-B|+L*|a-A| := by
  rw [show a*b-A*B=a*(b-B)+(a-A)*B by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hB (abs_nonneg (a-A))))

private theorem paired_budget_approx {u U Q Q' A A' B B' e : ℝ}
    (hu : u∈Set.Icc 0 1)
    (hq : Q∈Set.Icc 0 1) (hq' : Q'∈Set.Icc 0 1)
    (ha : A∈Set.Icc 0 1) (ha' : A'∈Set.Icc 0 1)
    (hb' : B'∈Set.Icc 0 1)
    (heu : |u-U|≤e) (heq : |Q-Q'|≤e) (hea : |A-A'|≤e) (heb : |B-B'|≤e) :
    1-U+U*(1-Q')*(1-2*Q'+ A')*(1-2*Q'+B')-22*e ≤
      1-u+u*(1-Q)*(1-2*Q+A)*(1-2*Q+B) := by
  have habs {q a : ℝ} (hq : q∈Set.Icc 0 1) (ha : a∈Set.Icc 0 1) : |1-2*q+a|≤2 :=
    abs_le.mpr ⟨by linarith only [hq.2,ha.1],by linarith only [hq.1,ha.2]⟩
  have hdiff {a a' : ℝ} (h : |a-a'|≤e) : |(1-2*Q+a)-(1-2*Q'+a')|≤3*e := by
    rw [show (1-2*Q+a)-(1-2*Q'+a')=(-2)*(Q-Q')+(a-a') by ring]
    have ht := abs_add_le ((-2)*(Q-Q')) (a-a')
    rw [abs_mul,show |(-2:ℝ)|=2 by norm_num] at ht
    linarith only [ht,heq,h]
  let d := 1-2*Q+A
  let D := 1-2*Q'+A'
  let f := 1-2*Q+B
  let F := 1-2*Q'+B'
  have h₀ := abs_mul_sub_le (b := f) (A := D) (habs hq ha) (habs hq' hb')
  change |d*f-D*F| ≤ 2*|f-F|+2*|d-D| at h₀
  have h₁ : |d*f-D*F|≤12*e := by linarith only [h₀,hdiff hea,hdiff heb]
  have hq₁ : |1-Q|≤1 := abs_le.mpr ⟨by linarith only [hq.2],by linarith only [hq.1]⟩
  have hq₂ : |1-Q'|≤1 := abs_le.mpr ⟨by linarith only [hq'.2],by linarith only [hq'.1]⟩
  have hprod : |D*F|≤4 := by
    rw [abs_mul]
    exact (mul_le_mul (habs hq' ha') (habs hq' hb') (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hdiff₀ : |(1-Q)-(1-Q')|≤e := by rwa [show (1-Q)-(1-Q')= -(Q-Q') by ring,abs_neg]
  have h₂ := abs_mul_sub_le (b := d*f) (A := 1-Q') hq₁ hprod
  change |(1-Q)*(d*f)-(1-Q')*(D*F)|≤1*|d*f-D*F|+4*|(1-Q)-(1-Q')| at h₂
  have h₃ : |(1-Q)*(d*f)-(1-Q')*(D*F)|≤16*e := by linarith only [h₂,h₁,hdiff₀]
  have hprod' : |(1-Q')*(D*F)|≤4 := by
    rw [abs_mul]
    exact (mul_le_mul hq₂ hprod (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  have h₄ := abs_mul_sub_le (b := (1-Q)*(d*f)) (A := U) (show |u|≤1 from abs_le.mpr ⟨by linarith only [hu.1],hu.2⟩) hprod'
  change |u*((1-Q)*(d*f))-U*((1-Q')*(D*F))|≤1*|(1-Q)*(d*f)-(1-Q')*(D*F)|+4*|u-U| at h₄
  have h₅ : |u*((1-Q)*(d*f))-U*((1-Q')*(D*F))|≤20*e := by
    linarith only [h₄,h₃,heu]
  have he : 0≤e := (abs_nonneg _).trans heu
  have h₆ := (abs_le.mp h₅).1
  have h₇ := (abs_le.mp heu).2
  unfold d D f F at h₆
  nlinarith only [h₆,h₇,he]

private theorem fiveShared_sum {ι : Type} (J : Finset ι) (hJ : J.card=5) (x : ι → ℝ) :
    (∑ j∈J, (1-Real.exp (x j))) ≤ 5*(1-Real.exp ((∑ j∈J, x j)/5)) := by
  have h := ConvexOn.map_sum_le convexOn_exp (t := J) (w := fun _ => (1/5:ℝ)) (p := x)
    (fun _ _ => by norm_num) (by simp [hJ]) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← mul_sum] at h
  rw [show (1/5:ℝ)*(∑ j∈J, x j)=(∑ j∈J, x j)/5 by ring] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hJ]
  push_cast
  linarith only [h]

/-- The paired and shared exponential bounds hold with a common vanishing
error on the original categorical inventory. -/
theorem uniform_five_hit_bounds :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (W : ι → Construction.Path k q)
        (a b c d : ι), J.card=5 →
        (a,b)∈J.offDiag → (c,d)∈(fiveOutside J a b).offDiag →
        let x : ℝ := ((unanimousDates J W).card:ℝ)/k
        let z : ℝ := ((fourOneDates J W).card:ℝ)/k
        let s : ℝ := ((pairDates W a b).card:ℝ)/k
        let m : ℝ := ((pairDates W c d).card:ℝ)/k
        max (fivePairedBudget x s m) (fiveSharedBudget x z)-e k ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
  obtain ⟨e,he,HE⟩ := Schedule.uniform_survival_limit 2
  have hδ : Tendsto (fun k : ℕ => (25:ℝ)/k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 25
  refine ⟨fun k => 22*e k+25/(k:ℝ),by simpa using (he.const_mul 22).add hδ,?_⟩
  filter_upwards [HE,eventually_ge_atTop 2] with k KE hk q ι J W a b c d hJ hp hq
  dsimp only
  have hk' : 0 < (k:ℝ) := by positivity
  let E := (unanimousDates J W).card
  let Z := (fourOneDates J W).card
  let s₀ := (pairDates W a b).card
  let m₀ := (pairDates W c d).card
  let x : ℝ := (E:ℝ)/k
  let z : ℝ := (Z:ℝ)/k
  let s : ℝ := (s₀:ℝ)/k
  let m : ℝ := (m₀:ℝ)/k
  let w := (Schedule.w k:ℝ)
  let u := w^E
  let U₀ := Real.exp (-x)
  let Q := w^(k-E)
  let Q' := Real.exp (x-1)
  let n₁ := 2*k-s₀-E
  let n₂ := 2*k-m₀-E
  let A := w^n₁
  let A' := Real.exp (s+x-2)
  let B := w^n₂
  let B' := Real.exp (m+x-2)
  have ht (D : Finset (Fin k)) : D.card≤k := by simpa using card_le_univ D
  have hE : E≤k := ht _
  have hZ : Z≤k := ht _
  have hs : s₀≤k := ht _
  have hm : m₀≤k := ht _
  have hw : (0:ℝ)≤(Schedule.w k:ℝ) := by exact_mod_cast (Schedule.w_pos hk).le
  have hw' : (Schedule.w k:ℝ)≤1 := by exact_mod_cast (Schedule.w_lt_one (by omega : 0<k)).le
  have hmem (n : ℕ) : w^n ∈ Set.Icc 0 1 := ⟨pow_nonneg hw _,pow_le_one₀ hw hw'⟩
  have hexp (v : ℝ) (hv : v≤0) : Real.exp v∈Set.Icc 0 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr hv⟩
  have hExp (n : ℕ) (hn : n≤2*k) : |w^n-Real.exp (-((n:ℝ)/k))|≤e k := by
    simpa only [← neg_div] using KE n hn
  have he₀ : 0≤e k := (abs_nonneg _).trans (hExp 0 (Nat.zero_le _))
  have hn₁ : (n₁:ℝ) = 2*(k:ℝ)-(s₀:ℝ)-(E:ℝ) := by
    unfold n₁
    rw [Nat.cast_sub (by omega : E ≤ 2*k-s₀),Nat.cast_sub (by omega : s₀ ≤ 2*k),Nat.cast_mul,Nat.cast_ofNat]
  have hn₂ : (n₂:ℝ) = 2*(k:ℝ)-(m₀:ℝ)-(E:ℝ) := by
    unfold n₂
    rw [Nat.cast_sub (by omega : E ≤ 2*k-m₀),Nat.cast_sub (by omega : m₀ ≤ 2*k),Nat.cast_mul,Nat.cast_ofNat]
  have ex₀ : -(((k-E:ℕ):ℝ)/k)=x-1 := by rw [Nat.cast_sub hE]; unfold x; field_simp; ring
  have ex₁ : -((n₁:ℝ)/k)=s+x-2 := by rw [hn₁]; unfold s x; field_simp; ring
  have ex₂ : -((n₂:ℝ)/k)=m+x-2 := by rw [hn₂]; unfold m x; field_simp; ring
  have h₀ : |u-U₀|≤e k := hExp E (by omega)
  have h₁ : |Q-Q'|≤e k := by unfold Q Q'; rw [← ex₀]; exact hExp _ (by omega)
  have h₂ : |A-A'|≤e k := by unfold A A'; rw [← ex₁]; exact hExp _ (by unfold n₁; omega)
  have h₃ : |B-B'|≤e k := by unfold B B'; rw [← ex₂]; exact hExp _ (by unfold n₂; omega)
  have hn (n : ℕ) : -((n:ℝ)/k)≤0 := neg_nonpos.mpr (by positivity)
  have hpair := paired_budget_approx (hmem E) (hmem (k-E))
    (hexp _ (ex₀ ▸ hn (k-E))) (hmem n₁) (hexp _ (ex₁ ▸ hn n₁)) (hexp _ (ex₂ ▸ hn n₂))
    h₀ h₁ h₂ h₃
  have hFinite := five_finite_hits J W hk hJ hp hq
  change 1-u+u*(1-Q)*(1-2*Q+A)*(1-2*Q+B)-25/(k:ℝ) ≤ _ ∧
    1-u*w^Z-(Schedule.r k:ℝ)*(∑ l∈J, (1-w^(fourOneTests (W := W) hJ l).card))-25/(k:ℝ) ≤ _ at hFinite
  have hq' : Q'=r/U₀ := by
    unfold Q' r U₀
    rw [← Real.exp_sub]
    congr 1
    ring
  have ha₁ (h : ℝ) : Real.exp (h+x-2) = Q'^2*Real.exp (h-x) := by
    unfold Q'
    rw [← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    congr 1
    ring
  have hAl : 1-2*Q'+A'=fivePairHit x s := by rw [show A'=Real.exp (s+x-2) from rfl,ha₁,fivePairHit,← hq']; ring
  have hBl : 1-2*Q'+B'=fivePairHit x m := by rw [show B'=Real.exp (m+x-2) from rfl,ha₁,fivePairHit,← hq']; ring
  have hPair : fivePairedBudget x s m-(22*e k+25/(k:ℝ)) ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
    rw [hAl,hBl] at hpair
    have hEq : fivePairedBudget x s m=1-U₀+U₀*((1-Q')*fivePairHit x s*fivePairHit x m) := by
      change 1-U₀+U₀*(1-r/U₀)*fivePairHit x s*fivePairHit x m = _
      rw [← hq']
      ring
    rw [hEq]
    linarith only [hFinite.1,hpair]
  let N (l : ι) := (fourOneTests (W := W) hJ l).card
  have hsum : (∑ l∈J, N l)=Z := sum_card_fourOneTests (W := W) hJ
  have hNL (l : ι) (hl : l∈J) : N l≤Z := hsum ▸ (single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hl)
  have ez : (∑ l∈J, -((N l:ℝ)/k)) = -z := by
    rw [sum_neg_distrib,← sum_div,← Nat.cast_sum,hsum]
  have hJR := fiveShared_sum J hJ (fun l => -((N l:ℝ)/k))
  rw [ez] at hJR
  have hS : (∑ l∈J, (1-w^(N l))) ≤ 5*(1-Real.exp (-z/5))+5*e k := by
    have hL := sum_le_sum (s := J) (f := fun l => 1-w^(N l)) (g := fun l =>
      (1-Real.exp (-((N l:ℝ)/k)))+e k) (fun l hl => by
        have hD := (abs_le.mp (hExp (N l) (by have := hNL l hl; omega))).1
        linarith only [hD])
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hJ] at hL
    push_cast at hL
    linarith only [hL,hJR]
  have hSz : |w^Z-Real.exp (-z)|≤e k := hExp _ (by omega)
  have lu : |u|≤1 := abs_le.2 ⟨by linarith only [(hmem E).1],(hmem E).2⟩
  have le : |Real.exp (-z)|≤1 := abs_le.2 ⟨by linarith only [(hexp _ (hn Z)).1],(hexp _ (hn Z)).2⟩
  have hProd := abs_mul_sub_le (b := w^Z) (A := U₀) lu le
  change |u*w^Z-U₀*Real.exp (-z)| ≤ 1*|w^Z-Real.exp (-z)|+1*|u-U₀| at hProd
  have hProd' : u*w^Z-U₀*Real.exp (-z)≤2*e k := by
    linarith only [le_abs_self (u*w^Z-U₀*Real.exp (-z)),hProd,hSz,h₀]
  have hR : (Schedule.r k:ℝ)∈Set.Icc 0 1 := by simpa [Schedule.r,w,Rat.cast_pow] using hmem k
  have hR' : |(Schedule.r k:ℝ)-r|≤e k := by
    have h := hExp k (by omega)
    simpa [w,Schedule.r,r,Rat.cast_pow,div_self hk'.ne'] using h
  let t := 1-Real.exp (-z/5)
  have ht₀ : 0≤t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold z; positivity)) (by norm_num)))
  have ht₁ : t≤1 := sub_le_self _ (Real.exp_pos _).le
  have hX := mul_le_mul_of_nonneg_left hS hR.1
  have hD := mul_le_mul_of_nonneg_right ((abs_le.mp hR').2) ht₀
  have hB := mul_le_of_le_one_right he₀ ht₁
  have hC := mul_le_of_le_one_left he₀ hR.2
  change (Schedule.r k:ℝ)*(∑ l∈J, (1-w^(N l))) ≤ (Schedule.r k:ℝ)*(5*t+5*e k) at hX
  have hShared : fiveSharedBudget x z-(22*e k+25/(k:ℝ)) ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
    have hFin := hFinite.2
    change 1-u*w^Z-(Schedule.r k:ℝ)*(∑ l∈J, (1-w^(N l)))-25/(k:ℝ) ≤ _ at hFin
    change 1-U₀*Real.exp (-z)-5*r*t-(22*e k+25/(k:ℝ)) ≤ _
    nlinarith only [hX,hD,hB,hC,hProd',hFin,he₀]
  change max (fivePairedBudget x s m) (fiveSharedBudget x z)-(22*e k+25/(k:ℝ)) ≤ _
  rw [← max_sub_sub_right]
  exact max_le hPair hShared

end
end SubadditiveProphet.Budgets
