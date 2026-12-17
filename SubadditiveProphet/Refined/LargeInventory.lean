import SubadditiveProphet.Budgets.UnanimousHits
import SubadditiveProphet.Refined.BaseCover
import SubadditiveProphet.Refined.BaseTail
import SubadditiveProphet.Refined.Pricing

namespace SubadditiveProphet.Refined
open Finset Filter Topology CommonPartition
open Construction (inventoryMass allHitGoods)
open Budgets (unanimousDates)

theorem uniform_large_cover_budget (N : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (ι : Type) (J : Finset ι) (R : ι → RegularRecord k q),
        8 ≤ J.card → J.card ≤ N →
        (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover) →
        baseCover+3*complementaryCredit-e k ≤
          ((∑ j ∈ J, ((finalMenu k q).price (some (R j)) / Fintype.card (Good k q)) : ℚ):ℝ) := by
  obtain ⟨b,hb,HB⟩ := nonunanimous_base_uniform
  obtain ⟨s,hs,HS⟩ := SubadditiveProphet.Schedule.uniform_survival_limit 1
  let eo (k : ℕ) : ℝ := |(Schedule.openingOnGrid k:ℝ)-opening|
  let ec (k : ℕ) : ℝ := |(SubadditiveProphet.Schedule.c k:ℝ)-c|
  let e₀ (k : ℕ) : ℝ := (30:ℝ)/k+2/(k:ℝ)^2
  let e (k : ℕ) : ℝ := (N:ℝ)*(eo k+ec k+|b k|+e₀ k)+|s k|
  have ho : Tendsto eo atTop (𝓝 0) := by
    simpa [eo] using (openingOnGrid_tendsto.sub_const opening).abs
  have hc : Tendsto ec atTop (𝓝 0) := by
    simpa [ec,SubadditiveProphet.Schedule.c,c] using
      ((SubadditiveProphet.Schedule.tendsto_r.const_sub (1:ℝ)).sub_const (1-r)).abs
  have he₀ : Tendsto e₀ atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [e₀,div_eq_mul_inv,inv_pow] using (h.const_mul (30:ℝ)).add ((h.pow 2).const_mul (2:ℝ))
  have hR : r < ((3/8:ℚ):ℝ) := by norm_num; linarith only [r_coarse.2]
  refine ⟨e,?_,?_⟩
  · simpa [e] using ((((ho.add hc).add hb.abs).add he₀).const_mul (N:ℝ)).add hs.abs
  · filter_upwards [HB,HS,eventually_ge_atTop 2,
      SubadditiveProphet.Schedule.tendsto_r.eventually_lt_const hR] with k KB KS hk hRk q ι J R ht ht' hcover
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
    have hu : r ≤ u ∧ u ≤ 1 :=
      ⟨Real.exp_le_exp.mpr (by linarith only [hx']), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
    have ht₈ : (8:ℝ) ≤ t := by dsimp [t]; exact_mod_cast ht
    have htN : t ≤ N := by dsimp [t]; exact_mod_cast ht'
    have ht₀ : 0 ≤ t := by linarith
    have Hmain := largeRecordBudget hu ht₈
    have Hcredit : 3*complementaryCredit ≤ t*complementaryCredit :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num [complementaryCredit])
    have Hp := (Rat.cast_le (K := ℝ)).mpr (one_rival_cover_price_ge hk (Rat.cast_le.mp hRk.le) J R hcover)
    push_cast at Hp ⊢
    have Hbase := KB E
    rw [neg_div] at Hbase
    change largeRecordBase u-(baseOpening-c)-b k ≤ _ at Hbase
    let oldR (j : ι) : Construction.RegularRecord k q := ⟨(R j).val, by
      intro Q hQ hW
      exact (R j).property Q (by omega) hW⟩
    have Hhit := (Rat.cast_le (K := ℝ)).mpr (Budgets.unanimousHitMass_lower hk₁ J hJ oldR)
    push_cast at Hhit
    change 1-(SubadditiveProphet.Schedule.w k:ℝ)^E.card ≤
      (inventoryMass (allHitGoods J (fun j => (R j).val)):ℝ) at Hhit
    have Hsurv := (abs_le.mp (KS E.card (by rw [one_mul]; exact hE))).2
    rw [neg_div] at Hsurv
    change (SubadditiveProphet.Schedule.w k:ℝ)^E.card-u ≤ s k at Hsurv
    have Hos := neg_abs_le ((Schedule.openingOnGrid k:ℝ)-opening)
    have Hcs := le_abs_self ((SubadditiveProphet.Schedule.c k:ℝ)-c)
    have HbaseLower : largeRecordBase u+complementaryCredit-(eo k+ec k+|b k|+e₀ k) ≤
        (Schedule.openingOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ)+
          ((∑ i ∈ univ \ E, Schedule.firstBasicRebate i : ℚ):ℝ)/(k:ℝ) - e₀ k := by
      unfold eo ec opening at *
      linarith only [Hbase,Hos,Hcs,le_abs_self (b k)]
    have HbMul := mul_le_mul_of_nonneg_left HbaseLower ht₀
    have Hcmp := mul_le_mul_of_nonneg_right htN (by unfold eo ec e₀; positivity :
      0 ≤ eo k+ec k+|b k|+e₀ k)
    unfold e₀ at HbMul Hcmp
    unfold e
    push_cast at HbMul
    nlinarith only [Hmain,Hcredit,Hp,Hhit,Hsurv,HbMul,Hcmp,le_abs_self (s k)]

end SubadditiveProphet.Refined
