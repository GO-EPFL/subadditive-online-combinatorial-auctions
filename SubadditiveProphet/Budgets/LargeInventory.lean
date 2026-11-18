import SubadditiveProphet.Budgets.UnanimousHits
import SubadditiveProphet.Budgets.BaseUniform

/-! The full-inventory cover estimate for bounded families with at least eight
records, with a uniform error that tends to zero. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

theorem uniform_large_cover_budget (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (R : ι → RegularRecord k q),
        8 ≤ J.card → J.card ≤ N →
        (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover) →
        G+3*b₂-e k ≤
          ((∑ j ∈ J, ((finalMenu k q).price (some (R j)) / Fintype.card (Good k q)) : ℚ):ℝ) := by
  obtain ⟨b,hb,HB⟩ := nonunanimous_base_budget_uniform
  obtain ⟨s,hs,HS⟩ := Schedule.uniform_survival_limit 1
  let eo (k : ℕ) : ℝ := |(Schedule.opening k:ℝ)-(U+b₂)|
  let ec (k : ℕ) : ℝ := |(Schedule.c k:ℝ)-c|
  let e₀ (k : ℕ) : ℝ := (30:ℝ)/k+2/(k:ℝ)^2
  let e (k : ℕ) : ℝ := (N:ℝ)*(eo k+ec k+|b k|+e₀ k)+|s k|
  have ho : Tendsto eo atTop (𝓝 0) := by
    have h := (Schedule.tendsto_opening.sub (tendsto_const_nhds (x := U+b₂))).abs
    simpa [eo,opening] using h
  have hc : Tendsto ec atTop (𝓝 0) := by
    simpa [ec,Schedule.c,c] using
      (((Schedule.tendsto_r.const_sub (1:ℝ)).sub (tendsto_const_nhds (x := 1-r))).abs)
  have he₀ : Tendsto e₀ atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [e₀,div_eq_mul_inv,inv_pow] using (h.const_mul (30:ℝ)).add ((h.pow 2).const_mul (2:ℝ))
  refine ⟨e,?_,?_⟩
  · simpa [e] using ((((ho.add hc).add hb.abs).add he₀).const_mul (N:ℝ)).add hs.abs
  · filter_upwards [HB,HS,Schedule.eventually_slice_parameters] with k KB KS K q ι J R ht ht' hcover
    obtain ⟨hk,hr,hT⟩ := K
    let W := fun j => (R j).val.witness
    let E := unanimousDates J W
    let x : ℝ := (E.card:ℝ)/k
    let u := Real.exp (-x)
    let t : ℝ := J.card
    have hJ : J.Nonempty := card_pos.mp (by omega)
    have hk₁ : 0 < k := by omega
    have hE : E.card ≤ k := by simpa using card_le_univ E
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx' : x ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hE)
    have ht₈ : (8:ℝ) ≤ t := by
      change (8:ℝ) ≤ (J.card:ℝ)
      exact_mod_cast ht
    have htN : t ≤ N := by
      change (J.card:ℝ) ≤ (N:ℝ)
      exact_mod_cast ht'
    have ht₀ : 0 ≤ t := by linarith
    have Hmain : G < t*baseBudget u+1-u := unanimous_budget_ge_eight ht₈ hx hx'
    have Hb2 : 3*b₂ ≤ t*b₂ := mul_le_mul_of_nonneg_right (by linarith) (by norm_num [b₂])
    have Hp := (Rat.cast_le (K := ℝ)).mpr (one_rival_cover_price_ge hk hr hT J R hcover)
    push_cast at Hp
    push_cast
    have Hbase := KB E
    push_cast at Hbase
    rw [neg_div] at Hbase
    change baseBudget u-(U-c)-b k ≤ _ at Hbase
    have Hhit := (Rat.cast_le (K := ℝ)).mpr (unanimousHitMass_lower hk₁ J hJ R)
    push_cast at Hhit
    have Hsurv := (abs_le.mp (KS E.card (by rw [one_mul]; exact hE))).2
    rw [neg_div] at Hsurv
    change (Schedule.w k:ℝ)^E.card-u ≤ s k at Hsurv
    have Hos := neg_abs_le ((Schedule.opening k:ℝ)-(U+b₂))
    have Hcs := le_abs_self ((Schedule.c k:ℝ)-c)
    have HbaseLower : baseBudget u+b₂-(eo k+ec k+|b k|+e₀ k) ≤
        (Schedule.opening k:ℝ)-(Schedule.c k:ℝ)+
          (∑ i ∈ univ \ E, ((Schedule.z i:ℝ)+(Schedule.j i:ℝ)))/(k:ℝ) - e₀ k := by
      unfold eo ec
      linarith only [Hbase,Hos,Hcs,le_abs_self (b k)]
    have HbMul := mul_le_mul_of_nonneg_left HbaseLower ht₀
    have Hcmp := mul_le_mul_of_nonneg_right htN (by unfold eo ec e₀; positivity :
      0 ≤ eo k+ec k+|b k|+e₀ k)
    unfold e₀ at HbMul Hcmp
    unfold e
    nlinarith only [Hmain,Hb2,Hp,Hhit,Hsurv,HbMul,Hcmp,le_abs_self (s k)]

end
end SubadditiveProphet.Budgets
