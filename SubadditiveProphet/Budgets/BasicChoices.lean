import SubadditiveProphet.Budgets.RecurrenceBound
import SubadditiveProphet.Construction.InventoryFiber
import SubadditiveProphet.Construction.OverlapEvents

namespace SubadditiveProphet.Budgets
open Finset Construction CommonPartition Filter
noncomputable section

variable {ι : Type} {k q : ℕ}

def basicPiece (R : SalesRecord k q) (i : Fin k) (p : RivalPiece k q) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x

theorem basicPiece_realizes (R : SalesRecord k q) (i : Fin k) (p : RivalPiece k q) :
    RealizesInventoryPiece R i p (basicPiece R i p) := fun x => by simp [basicPiece]

def basicRivals (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) : Finset ι := by
  classical
  exact J.filter fun h => (R h).val.witness i ≠ (R j).val.witness i

def basicPairs (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) : Finset (ι × ι) := by
  classical
  exact ((basicRivals J R j i).product (basicRivals J R j i)).filter fun a => a.1 ≠ a.2

def basicRebate (R : SalesRecord k q) (i : Fin k) (p : RivalPiece k q) : ℚ :=
  effectiveInventoryRebate i (R.witness i) (basicPiece R i p)

def basicOptions (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) : Finset ℚ :=
  insert 0 (((basicRivals J R j i).image fun r => basicRebate (R j).val i (.one (R r).val.witness)) ∪
    ((basicPairs J R j i).image fun a => basicRebate (R j).val i (.two (R a.1).val.witness (R a.2).val.witness)))

def bestBasicRebate (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) : ℚ :=
  (basicOptions J R j i).max' (insert_nonempty ..)

theorem bestBasicRebate_mono {J K : Finset ι} (h : J ⊆ K) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) :
    bestBasicRebate J R j i ≤ bestBasicRebate K R j i := by
  classical
  have hR : basicRivals J R j i ⊆ basicRivals K R j i := filter_subset_filter _ h
  have hP : basicPairs J R j i ⊆ basicPairs K R j i := filter_subset_filter _ (product_subset_product hR hR)
  unfold bestBasicRebate
  exact le_max' _ _ (insert_subset_insert _ (union_subset_union (image_subset_image hR) (image_subset_image hP))
    (max'_mem _ _))

theorem bestBasicRebate_cases (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) (i : Fin k) :
    bestBasicRebate J R j i = 0 ∨
      (∃ r ∈ basicRivals J R j i, bestBasicRebate J R j i = basicRebate (R j).val i (.one (R r).val.witness)) ∨
      ∃ a ∈ basicPairs J R j i, bestBasicRebate J R j i =
        basicRebate (R j).val i (.two (R a.1).val.witness (R a.2).val.witness) := by
  have h := max'_mem (basicOptions J R j i) (insert_nonempty ..)
  change bestBasicRebate J R j i ∈ basicOptions J R j i at h
  rcases mem_insert.mp h with h | h
  · exact Or.inl h
  · rcases mem_union.mp h with h | h
    · obtain ⟨r,hr,h⟩ := mem_image.mp h
      exact Or.inr (Or.inl ⟨r,hr,h.symm⟩)
    · obtain ⟨a,ha,h⟩ := mem_image.mp h
      exact Or.inr (Or.inr ⟨a,ha,h.symm⟩)

def averageBasicRebate (J : Finset ι) (R : ι → RegularRecord k q) (j : ι) : ℚ :=
  (∑ i, bestBasicRebate J R j i)/(k:ℚ)

theorem averageBasicRebate_mono {J K : Finset ι} (h : J ⊆ K) (R : ι → RegularRecord k q) (j : ι) :
    averageBasicRebate J R j ≤ averageBasicRebate K R j := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => bestBasicRebate_mono h R j i) (Nat.cast_nonneg _)

theorem best_basic_attained (hk : 1 < k) (J : Finset ι) (R : ι → RegularRecord k q)
    (j : ι) (i : Fin k) : ∃ A : Finset (Good k q),
    (A=∅ ∨ offered i ((R j).val.witness i) A) ∧ (∀ x ∈ A, predecessors (R j).val.witness i x) ∧
    (A=∅ ∨ ∃ p, RealizesInventoryPiece (R j).val i p A) ∧
    (∀ x ∈ A, ∃ b ∈ J, misses (R b).val.witness x) ∧
    effectiveInventoryRebate i ((R j).val.witness i) A = bestBasicRebate J R j i := by
  classical
  rcases bestBasicRebate_cases J R j i with h0 | ⟨b,hb,he⟩ | ⟨a,ha,he⟩
  · exact ⟨∅,Or.inl rfl,by simp,Or.inl rfl,by simp,(effectiveInventoryRebate_empty hk i _).trans h0.symm⟩
  · let p := RivalPiece.one (R b).val.witness
    let A := basicPiece (R j).val i p
    have hb' := mem_filter.mp hb
    have hA := basicPiece_realizes (R j).val i p
    refine ⟨A,Or.inr ⟨(R j).val.witness,p,rfl,hb'.2,hA⟩,?_,Or.inr ⟨p,hA⟩,?_,he.symm⟩
    · exact fun x hx => ((hA x).mp hx).2.1
    · exact fun x hx => ⟨b,hb'.1,((hA x).mp hx).2.2⟩
  · let p := RivalPiece.two (R a.1).val.witness (R a.2).val.witness
    let A := basicPiece (R j).val i p
    have hpair := mem_product.mp (mem_filter.mp ha).1
    have hA := basicPiece_realizes (R j).val i p
    have h₁ := mem_filter.mp hpair.1
    have h₂ := mem_filter.mp hpair.2
    refine ⟨A,Or.inr ⟨(R j).val.witness,p,rfl,⟨h₁.2,h₂.2⟩,hA⟩,?_,Or.inr ⟨p,hA⟩,?_,he.symm⟩
    · exact fun x hx => ((hA x).mp hx).2.1
    · intro x hx
      rcases ((hA x).mp hx).2.2 with h | h
      · exact ⟨a.1,h₁.1,h⟩
      · exact ⟨a.2,h₂.1,h⟩

def basicBudget [DecidableEq ι] (hk : 0 < k) (ambient : Finset ι)
    (R : ι → RegularRecord k q) (J : Finset ι) : ℚ :=
  deletionBudget (inventoryLaw k q hk) (inventoryHits ambient (fun j => (R j).val.witness))
    (Schedule.opening k - 8703/10^8 - Schedule.c k) (fun J => averageBasicRebate J R) J

theorem cover_price_ge_basicBudget [DecidableEq ι] (hk : 1 < k) (J : Finset ι)
    (R : ι → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover)) :
    basicBudget (show 0 < k by omega) J R J + (J.card:ℚ)*(8703/10^8) - (J.card:ℚ)*(18/(k:ℚ)+2/(k:ℚ)^2) ≤
      ∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  have hk₀ : 0 < k := by omega
  choose T h₁ h₂ h₃ h₄ h₅ using fun j i => best_basic_attained hk J R j i
  let B (j : ι) : InventoryPieces (R j).val := ⟨T j,h₁ j,h₂ j⟩
  have hd : allHitReturned J (fun j => (R j).val) B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := (mem_filter.mp hx).2
    obtain ⟨j,_,hxj⟩ := hh.2
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hxj
    have hm := (mem_sdiff.mp (mem_filter.mp hxi).1).1
    obtain ⟨l,hl,hm⟩ := h₄ j i x hm
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp (hh.1 l hl)
    exact hm a (mem_slice.mp ha)
  have h := full_inventory_price_ge_rival_budget hk J R B hcover (fun j _ i => h₃ j i)
  rw [hd] at h
  have hr (j : ι) : (∑ i, effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i)/(k:ℚ)) =
      averageBasicRebate J R j := by
    simp only [B,h₅,averageBasicRebate,sum_div]
  simp_rw [hr] at h
  unfold basicBudget deletionBudget
  rw [wholeHitProbability_inventory hk₀ J J _ Subset.rfl, jointHitGoods_eq_allHitGoods]
  have hzero : inventoryMass (∅ : Finset (Good k q)) = 0 := by simp [inventoryMass]
  rw [hzero,sub_zero] at h
  linarith only [h]

theorem basicOptions_map {α β : Type} (e : α ↪ β) (J : Finset α)
    (R : β → RegularRecord k q) (j : α) (i : Fin k) :
    basicOptions J (R ∘ e) j i = basicOptions (J.map e) R (e j) i := by
  classical
  have hs (a : α) : a ∈ basicRivals J (R ∘ e) j i ↔ e a ∈ basicRivals (J.map e) R (e j) i := by
    simp [basicRivals,Function.comp_apply]
  have hs' {v : β} (h : v ∈ basicRivals (J.map e) R (e j) i) : ∃ a, e a = v := by
    obtain ⟨a,_,he⟩ := Finset.mem_map.mp (mem_filter.mp h).1
    exact ⟨a,he⟩
  have ht (a b : α) : (a,b) ∈ basicPairs J (R ∘ e) j i ↔ (e a,e b) ∈ basicPairs (J.map e) R (e j) i := by
    constructor
    · intro h
      obtain ⟨hh,hn⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(hs a).mp ha,(hs b).mp hb⟩,e.injective.ne hn⟩
    · intro h
      obtain ⟨hh,hn⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(hs a).mpr ha,(hs b).mpr hb⟩,fun he => hn (congrArg e he)⟩
  unfold basicOptions
  congr 1
  apply congrArg₂ (· ∪ ·)
  · ext v
    simp only [mem_image]
    constructor
    · rintro ⟨a,ha,hv⟩
      exact ⟨e a,(hs a).mp ha,hv⟩
    · rintro ⟨a,ha,hv⟩
      obtain ⟨p,rfl⟩ := hs' ha
      exact ⟨p,(hs p).mpr ha,hv⟩
  · ext v
    simp only [mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,ha,hv⟩
      exact ⟨(e a,e b),(ht a b).mp ha,hv⟩
    · rintro ⟨⟨a,b⟩,ha,hv⟩
      obtain ⟨ha',hb'⟩ := mem_product.mp (mem_filter.mp ha).1
      obtain ⟨p,rfl⟩ := hs' ha'
      obtain ⟨q,rfl⟩ := hs' hb'
      exact ⟨(p,q),(ht p q).mpr ha,hv⟩

theorem basicBudget_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (hk : 0 < k) (e : α ↪ β) (J : Finset α) (R : β → RegularRecord k q) :
    basicBudget hk J (R ∘ e) J = basicBudget hk (J.map e) R (J.map e) := by
  classical
  have hHit : jointHitGoods J (fun j => ((R ∘ e) j).val.witness) =
      jointHitGoods (J.map e) (fun j => (R j).val.witness) := by
    ext x
    simp only [jointHitGoods,mem_filter,mem_univ,true_and,Function.comp_apply]
    constructor
    · intro h j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact h i hi
    · intro h i hi
      exact h (e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  have hAvg (j : α) : averageBasicRebate J (R ∘ e) j = averageBasicRebate (J.map e) R (e j) := by
    simp only [averageBasicRebate,bestBasicRebate,basicOptions_map]
  unfold basicBudget deletionBudget
  rw [wholeHitProbability_inventory hk J J _ Subset.rfl,
    wholeHitProbability_inventory hk (J.map e) (J.map e) _ Subset.rfl,hHit,card_map,sum_map]
  simp only [hAvg]

theorem nearJointHitGoods_map {α β : Type} (e : α ↪ β) (J : Finset α) (W : β → Construction.Path k q) :
    nearJointHitGoods J (W ∘ e) = nearJointHitGoods (J.map e) W := by
  classical
  ext x
  simp only [nearJointHitGoods,mem_filter,mem_univ,true_and,Function.comp_apply]
  have h : (J.filter fun j => misses (W (e j)) x).map e = (J.map e).filter (fun j => misses (W j) x) := by
    ext p
    simp only [mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨j,⟨hj,hm⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,hm⟩
    · rintro ⟨⟨j,hj,rfl⟩,hm⟩
      exact ⟨j,⟨hj,hm⟩,rfl⟩
  rw [← h,card_map]

theorem basicBudget_ambient [DecidableEq ι] (hk : 0 < k)
    {S J : Finset ι} (h : S ⊆ J) (R : ι → RegularRecord k q) :
    basicBudget hk J R S = basicBudget hk S R S := by
  unfold basicBudget deletionBudget
  rw [wholeHitProbability_inventory hk J S _ h,wholeHitProbability_inventory hk S S _ Subset.rfl]

theorem nearWholeHitProbability_subset [DecidableEq ι] (hk : 0 < k)
    {S J : Finset ι} (h : S ⊆ J) (W : ι → Construction.Path k q) :
    nearWholeHitProbability (inventoryLaw k q hk) (inventoryHits J W) S =
      inventoryMass (nearJointHitGoods S W) := by
  classical
  rw [← nearWholeHitProbability_inventory hk S W]
  unfold nearWholeHitProbability
  congr 1
  funext x
  have he : S \ inventoryHits J W x = S \ inventoryHits S W x := by
    ext j
    constructor
    · intro h₁
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp h₁
      exact Finset.mem_sdiff.mpr ⟨hj,fun hh =>
        hn (Finset.mem_filter.mpr ⟨h hj,(Finset.mem_filter.mp hh).2⟩)⟩
    · intro h₁
      obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp h₁
      exact Finset.mem_sdiff.mpr ⟨hj,fun hh =>
        hn (Finset.mem_filter.mpr ⟨hj,(Finset.mem_filter.mp hh).2⟩)⟩
  simp only [he]

theorem fin_index_family (J : Finset ι) {n : ℕ} (hJ : J.card=n) :
    ∃ e : Fin n ↪ ι, (univ : Finset (Fin n)).map e = J := by
  have hc : Fintype.card J=n := by simpa using hJ
  let f := (Fintype.equivFinOfCardEq hc).symm
  let e : Fin n ↪ ι := f.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨e,?_⟩
  ext j
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
    exact (f a).property
  · intro hj
    exact Finset.mem_map.mpr ⟨f.symm ⟨j,hj⟩,mem_univ _,by simp [e]⟩

theorem uniform_basicBudget_of_fin {n : ℕ} {target : ℕ → ℝ}
    (h : ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (R : Fin n → RegularRecord k q),
      target k ≤ (basicBudget hk univ R univ:ℝ)) :
    ∀ᶠ k : ℕ in atTop, ∀ (hk : 0 < k) (q : ℕ) (ι : Type) [DecidableEq ι]
      (J : Finset ι) (R : ι → RegularRecord k q), J.card=n →
      target k ≤ (basicBudget hk J R J:ℝ) := by
  filter_upwards [h] with k hh hk q ι _ J R hJ
  obtain ⟨f,hf⟩ := fin_index_family J hJ
  have h' := hh hk q (R ∘ f)
  rw [basicBudget_map hk f univ R,hf] at h'
  exact h'

end
end SubadditiveProphet.Budgets
