import SubadditiveProphet.Construction.Online
import SubadditiveProphet.Construction.Limit

namespace SubadditiveProphet.Construction
open Finset CommonPartition Filter Topology
noncomputable section

def opportunities {k q} (R : SalesRecord k q) : Finset (Good k q) :=
  univ.biUnion (fun i => slice (R.witness i) i)

private def symbols {k q} (R : SalesRecord k q) (ℓ : Column k q) : Finset (Fin k) :=
  univ.filter fun i => R.witness i ≠ ℓ

private theorem card_symbols {k q} (R : SalesRecord k q) (ℓ : Column k q) :
    (symbols R ℓ).card = if ℓ ∈ univ.image R.witness then k-1 else k := by
  classical
  split_ifs with h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [symbols,R.witness.injective.eq_iff,filter_ne',Finset.erase_eq,card_sdiff_of_subset (singleton_subset_iff.mpr (mem_univ i))]
  · have hj (i : Fin k) : R.witness i ≠ ℓ := fun he => h (mem_image.mpr ⟨i,mem_univ _,he⟩)
    simp [symbols,hj]

/-- Independent choices of symbols in different columns give an exact finite
count even before taking k to infinity. -/
theorem missed_card {k q} (R : SalesRecord k q) :
    (univ \ opportunities R).card = (k-1)^k*k^(q^k-k) := by
  classical
  have hset : univ \ opportunities R = Fintype.piFinset (symbols R) := by
    ext x
    constructor
    · intro hx
      apply Fintype.mem_piFinset.mpr
      intro ℓ
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun he => (mem_sdiff.mp hx).2 ?_⟩
      exact mem_biUnion.mpr ⟨x ℓ,mem_univ _,mem_slice.mpr (congrArg x he)⟩
    · intro hx
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hh
      obtain ⟨i,_,hit⟩ := mem_biUnion.mp hh
      have h := (mem_filter.mp (Fintype.mem_piFinset.mp hx (R.witness i))).2
      exact h (congrArg R.witness (mem_slice.mp hit))
  rw [hset, Fintype.card_piFinset]
  simp only [card_symbols,prod_ite,prod_const,filter_mem_eq_inter,univ_inter]
  have hcard : (univ.image R.witness).card = k := by simp [card_image_of_injective _ R.witness.injective]
  rw [hcard]
  congr 1
  have he : univ.filter (fun ℓ => ℓ ∉ univ.image R.witness) = univ \ univ.image R.witness := by ext; simp
  rw [he,card_sdiff_of_subset (subset_univ _),hcard,card_univ]
  simp [Column]

theorem sales_le_opportunities {k q} (R : SalesRecord k q) :
    ∑ i, (R.sold i).card ≤ (opportunities R).card := by
  rw [← card_biUnion (fun i _ j _ hij => R.disjoint i j hij)]
  apply card_le_card
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,mem_univ _,R.inSlice i hi⟩

theorem opportunities_card_eq {k q} (R : SalesRecord k q) (hk : 0 < k) :
    ((opportunities R).card : ℚ) = Fintype.card (Good k q)*Schedule.c k := by
  have h₁ := R.witness.injective
  have hdim : k ≤ q^k := by simpa [Column] using Fintype.card_le_of_injective R.witness h₁
  have hmiss := card_sdiff_add_card_eq_card (subset_univ (opportunities R))
  rw [missed_card,card_univ,card_goods] at hmiss
  have hmk : (k : ℚ)^(q^k) = (k : ℚ)^(q^k-k)*(k : ℚ)^k := by
    rw [←pow_add,Nat.sub_add_cancel hdim]
  have hn : (k:ℚ) ≠ 0 := by positivity
  have hw : Schedule.w k = ((k-1:ℕ):ℚ)/k := by
    simp [Schedule.w,Nat.cast_sub hk]
    field_simp
  rw [card_goods,Schedule.c,Schedule.r,hw,div_pow]
  push_cast
  have hm : (((k-1:ℕ):ℚ)^k*(k:ℚ)^(q^k-k))+(opportunities R).card = (k:ℚ)^(q^k) := by
    exact_mod_cast hmiss
  rw [hmk] at hm ⊢
  have he : (k:ℚ)^(q^k-k)*(k:ℚ)^k * (1-((k-1:ℕ):ℚ)^k/(k:ℚ)^k) =
      (k:ℚ)^(q^k-k)*(k:ℚ)^k - ((k-1:ℕ):ℚ)^k*(k:ℚ)^(q^k-k) := by
    field_simp
  rw [he]; linarith

theorem recordCredit_le_capacity {k q} (R : SalesRecord k q) (hk : 0 < k) :
    recordCredit R ≤ Fintype.card (Good k q)*Schedule.c k := by
  apply (recordCredit_le_sales R).trans
  rw [← opportunities_card_eq R hk, ←Nat.cast_sum]
  exact_mod_cast sales_le_opportunities R

/-- The limiting opening price has a strict margin above the maximum
fraction of goods a record can sell. -/
theorem eventually_price_floor :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ Schedule.c k ≤ Schedule.opening k := by
  have hc : Tendsto (fun k => (Schedule.c k : ℝ)) atTop (𝓝 c) := by
    simpa [Schedule.c,c] using (tendsto_const_nhds (x := (1:ℝ))).sub Schedule.tendsto_r
  have hlim := Schedule.tendsto_opening.sub hc
  filter_upwards [hlim.eventually_const_lt (sub_pos.mpr opening_gt_c), eventually_ge_atTop 1]
    with k h hk
  refine ⟨hk,?_⟩
  exact_mod_cast (sub_pos.mp h).le

theorem regular_online_cap_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (hk : 0 < k) (R : RegularRecord k q)
    (S : Finset (Good k q)), S ⊆ R.val.leftover →
      recordCredit R.val + online [rareBuyer (lastValue k q) k hk] S ≤ openingPrice k q := by
  filter_upwards [eventually_price_floor] with k h q hk R S hS
  apply regular_online_cap hk R S hS
  exact (recordCredit_le_capacity R.val hk).trans
    (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))

end
end SubadditiveProphet.Construction
