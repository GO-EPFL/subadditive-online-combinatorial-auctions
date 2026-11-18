import SubadditiveProphet.Budgets.FiveWeights
import SubadditiveProphet.Budgets.FiveSmall
import SubadditiveProphet.Budgets.PremiumLimit

/-! The finite ordinary five-record cost, including its two premium terms. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

/-- Uniform reduction to the scalar weighted-premium expression. -/
theorem uniform_five_basic_cost :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q) (hk : 0<k) (a b : ι),
        J.card=5 → (a,b)∈J.offDiag →
        let W := fun j => (R j).val.witness
        let S := fiveOutside J a b
        let t := (pairDates W a b).card
        ∀ m : ℕ, m≤t →
        (∀ l∈J.offDiag, (pairDates W l.1 l.2).card≤t) →
        (∀ l∈S.offDiag, (pairDates W l.1 l.2).card≤m) →
        let x : ℝ := ((unanimousDates J W).card:ℝ)/k
        let z : ℝ := ((fourOneDates J W).card:ℝ)/k
        5*baseBudget (Real.exp (-x))+fivePremium x z ((t:ℝ)/k) ((m:ℝ)/k)+
          (inventoryMass (jointHitGoods J W):ℝ)-e k ≤ (basicBudget hk J R J:ℝ) := by
  obtain ⟨s,hs,HS⟩ := Schedule.uniform_survival_limit 1
  obtain ⟨b,hb,HB⟩ := nonunanimous_base_budget_uniform
  obtain ⟨d,hd,hd₀,HD⟩ := uniform_premium_factor
  let o (k : ℕ) := |(Schedule.opening k:ℝ)-(U+b₂)|
  let c₀ (k : ℕ) := |(Schedule.c k:ℝ)-c|
  let r₀ (k : ℕ) := |(Schedule.r k:ℝ)-r|
  let e (k : ℕ) := 5*(o k+c₀ k+|b k|+36/(k:ℝ)+d k)+5*c₀ k+4*|s k|+2*r₀ k
  have ho : Tendsto o atTop (𝓝 0) := by
    simpa [o,opening] using (Schedule.tendsto_opening.sub (tendsto_const_nhds (x := U+b₂))).abs
  have hc : Tendsto c₀ atTop (𝓝 0) := by
    simpa [c₀,Schedule.c,c] using
      (((Schedule.tendsto_r.const_sub (1:ℝ)).sub (tendsto_const_nhds (x := 1-r))).abs)
  have hr₀ : Tendsto r₀ atTop (𝓝 0) := by
    simpa [r₀] using (Schedule.tendsto_r.sub (tendsto_const_nhds (x := r))).abs
  have hInv : Tendsto (fun k : ℕ => (36:ℝ)/k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 36
  refine ⟨e,?_,?_⟩
  · simpa [e] using ((((((ho.add hc).add hb.abs).add hInv).add hd).const_mul 5).add
      (hc.const_mul 5) |>.add (hs.abs.const_mul 4) |>.add (hr₀.const_mul 2))
  · filter_upwards [HS,HB,HD,Schedule.eventually_slice_parameters] with k ks kb kd kp
    intro q ι hι J R hk a a' hJ hpair
    dsimp only
    intro m hm ht hM
    obtain ⟨hk',hr,hT⟩ := kp
    obtain ⟨ha,ha',hneq⟩ := mem_offDiag.mp hpair
    let W := fun j => (R j).val.witness
    let S := fiveOutside J a a'
    let E := unanimousDates J W
    let Z := fourOneDates J W
    let t := (pairDates W a a').card
    let x : ℝ := (E.card:ℝ)/k
    let z : ℝ := (Z.card:ℝ)/k
    let σ : ℝ := (t:ℝ)/k
    let μ : ℝ := (m:ℝ)/k
    let u := Real.exp (-x)
    let L := r^3*(1-r*Real.exp σ)
    let P := 2*r^4*(Real.exp σ-Real.exp μ)
    let A := max 0 (σ-3*μ)
    have hK : 0 < (k:ℝ) := by positivity
    have hS := fiveOutside_subset J a a'
    have hS₃ := card_fiveOutside ha ha' hneq hJ
    have hσ : ∀ l∈J.offDiag, ((pairDates W l.1 l.2).card:ℝ)/k ≤ σ := fun l hl =>
      div_le_div_of_nonneg_right (by exact_mod_cast (ht l hl)) hK.le
    have hμ : ∀ l∈S.offDiag, ((pairDates W l.1 l.2).card:ℝ)/k ≤ μ := fun l hl =>
      div_le_div_of_nonneg_right (by exact_mod_cast (hM l hl)) hK.le
    have hzK : Z.card≤k := by simpa using card_le_univ Z
    have hσ₁ : σ≤1 := (div_le_one hK).2 (by exact_mod_cast (show t≤k from by simpa using card_le_univ (pairDates W a a')))
    have hμσ : μ≤σ := div_le_div_of_nonneg_right (by exact_mod_cast hm) hK.le
    have hμ₀ : 0≤μ := by unfold μ; positivity
    have hr₁ : r≤1 := by linarith [r_coarse.2]
    have hrP : 0<r := Real.exp_pos _
    have hep : r*Real.exp σ ≤ 1 := by
      calc
        r*Real.exp σ=Real.exp (σ-1) := by unfold r; rw [sub_eq_add_neg,Real.exp_add,mul_comm]
        _ ≤ Real.exp 0 := Real.exp_le_exp.2 (sub_nonpos.mpr hσ₁)
        _ = 1 := Real.exp_zero
    have hL₀ : 0≤L := mul_nonneg (by positivity) (sub_nonneg.mpr hep)
    have hL₁ : L≤1 :=
      (mul_le_of_le_one_right (pow_nonneg hrP.le 3) (sub_le_self _ (by positivity))).trans
        (pow_le_one₀ hrP.le hr₁)
    have hP₀ : 0≤P := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.2 hμσ))
    have hP₂ : P≤2 := by
      have htop0 := mul_le_mul_of_nonneg_left hep (pow_nonneg hrP.le 3)
      rw [mul_one] at htop0
      have htop := htop0.trans (show r^3≤1 from pow_le_one₀ hrP.le hr₁)
      have ht' : r^4*Real.exp σ≤1 := by nlinarith only [htop]
      unfold P
      nlinarith only [ht',mul_nonneg (pow_nonneg hrP.le 4) (Real.exp_pos μ).le]
    have hA₀ : 0≤A := le_max_left ..
    have hA₁ : A≤1 := max_le (by norm_num) (by linarith only [hσ₁,hμ₀])
    have hEL := fiveEligibleWeight_ge J W hJ hk'
    have hBL := fiveBonusWeight_ge S W a a' hk' hS₃ m hM
    have hcs := le_abs_self (c-(Schedule.c k:ℝ))
    rw [abs_sub_comm] at hcs
    have hzs := (abs_le.mp (ks Z.card (by simpa using hzK))).1
    rw [neg_div] at hzs
    change -s k ≤ (Schedule.w k:ℝ)^Z.card-Real.exp (-z) at hzs
    have hE₀ : fiveEligibleMass x z-(5*c₀ k+4*|s k|) ≤ fiveEligibleWeight J W := by
      have h₁ := (le_max_left ((Schedule.c k:ℝ)-x)
        (5*((Schedule.c k:ℝ)-x)-4*(1-(Schedule.w k:ℝ)^Z.card))).trans hEL
      have h₂ := (le_max_right ((Schedule.c k:ℝ)-x)
        (5*((Schedule.c k:ℝ)-x)-4*(1-(Schedule.w k:ℝ)^Z.card))).trans hEL
      rw [fiveEligibleMass,← max_sub_sub_right]
      exact max_le
        (by unfold c₀; linarith only [h₁,hcs,abs_nonneg (s k),abs_nonneg ((Schedule.c k:ℝ)-c)])
        (by unfold c₀; linarith only [h₂,hcs,hzs,le_abs_self (s k)])
    have hE₁ := mul_le_mul_of_nonneg_left hE₀ hL₀
    have hEE := mul_le_of_le_one_left (show 0≤5*c₀ k+4*|s k| by unfold c₀; positivity) hL₁
    have hR := le_abs_self (r-(Schedule.r k:ℝ))
    rw [abs_sub_comm] at hR
    have hR' := mul_le_mul_of_nonneg_right hR hA₀
    have hR'' := mul_le_of_le_one_right (show 0≤r₀ k by unfold r₀; positivity) hA₁
    have hBT : r*A-r₀ k ≤ fiveBonusWeight S W a a' := by
      change (Schedule.r k:ℝ)*A≤_ at hBL
      change r-(Schedule.r k:ℝ)≤r₀ k at hR
      change (r-(Schedule.r k:ℝ))*A ≤ r₀ k*A at hR'
      nlinarith only [hBL,hR',hR'']
    have hB' := mul_le_mul_of_nonneg_left hBT hP₀
    have hBB := mul_le_mul_of_nonneg_right hP₂ (show 0≤r₀ k by unfold r₀; positivity)
    have hPrem := five_rebates_ge_weighted_premiums J S R a a' ha ha' hneq hJ hS hS₃ hk' hr hT
      (hd₀ k) hσ hμ kd
    change 5*(∑ i : Fin k, fiveBaseAt J W i/k)+L*fiveEligibleWeight J W+
      P*fiveBonusWeight S W a a'-5*(36/(k:ℝ)+d k) ≤ _ at hPrem
    have hBase := kb E
    push_cast at hBase
    rw [neg_div] at hBase
    have heq : (∑ i : Fin k, fiveBaseAt J W i/k) =
        (∑ i ∈ univ \ E, ((Schedule.z i:ℝ)+(Schedule.j i:ℝ)))/k := by
      rw [sum_div,show univ \ E = univ.filter (fun i => i∉E) by ext i; simp,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i∈E <;> simp [fiveBaseAt,E,hi]
    rw [← heq] at hBase
    change baseBudget u-(U-c)-b k ≤ _ at hBase
    have hOC := neg_abs_le ((Schedule.opening k:ℝ)-(U+b₂))
    have hCC := le_abs_self ((Schedule.c k:ℝ)-c)
    unfold basicBudget deletionBudget
    rw [wholeHitProbability_inventory hk J J W Subset.rfl]
    push_cast
    rw [hJ]
    change 5*baseBudget u+fivePremium x z σ μ+_ - e k ≤ _
    have hdef : fivePremium x z σ μ = L*fiveEligibleMass x z+P*(r*A) := by
      unfold fivePremium L P A
      ring
    rw [hdef]
    dsimp only [e,o,c₀,r₀] at hE₁ hEE hB' hBB ⊢
    unfold b₂ at hOC ⊢
    nlinarith only [hBase,hPrem,hE₁,hEE,hB',hBB,hOC,hCC,le_abs_self (b k)]

end
end SubadditiveProphet.Budgets
