import SubadditiveProphet.Construction.ProphetBound

namespace SubadditiveProphet.Construction
open Finset CommonPartition
noncomputable section

/-- Cardinality relative to the entire inventory. -/
def inventoryMass {k q : ℕ} (S : Finset (Good k q)) : ℚ :=
  (S.card : ℚ) / Fintype.card (Good k q)

theorem inventoryGoods_pos {k q : ℕ} (hk : 0 < k) : 0 < Fintype.card (Good k q) :=
  Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0,hk⟩⟩

theorem slice_inventoryMass {k q : ℕ} (i : Fin k) (col : Column k q) :
    inventoryMass (slice col i) = 1 / (k : ℚ) := by
  have hk := Nat.zero_lt_of_lt i.isLt
  have hc : 0 < q^k := by
    have h : 0 < Fintype.card (Column k q) := Fintype.card_pos_iff.mpr ⟨col⟩
    simpa [Column] using h
  have hs : (slice col i).card * k = Fintype.card (Good k q) := by
    rw [slice_card, card_goods, ← pow_succ, Nat.sub_add_cancel hc]
  have hm : (0 : ℚ) < Fintype.card (Good k q) := by exact_mod_cast inventoryGoods_pos (q := q) hk
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  unfold inventoryMass
  apply (div_eq_div_iff hm.ne' hk'.ne').mpr
  rw [one_mul]
  exact_mod_cast hs

theorem opportunities_inventoryMass {k q : ℕ} (R : SalesRecord k q) (hk : 0 < k) :
    inventoryMass (opportunities R) = Schedule.c k := by
  unfold inventoryMass
  rw [opportunities_card_eq R hk]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (inventoryGoods_pos (q := q) hk).ne')

/-- The local rebate, clipped at the count of sale opportunities it discounts. -/
def effectiveInventoryRebate {k q : ℕ} (i : Fin k) (col : Column k q)
    (B : Finset (Good k q)) : ℚ :=
  let v := (B.card : ℚ) / (slice col i).card
  min (Schedule.rebate i v) (Schedule.lam i * v)

theorem effectiveInventoryRebate_empty {k q : ℕ} (hk : 1 < k) (i : Fin k) (col : Column k q) :
    effectiveInventoryRebate i col ∅ = 0 := by
  have ha : 0 < Schedule.a i := by
    unfold Schedule.a Schedule.r Schedule.u
    positivity [Schedule.w_pos hk]
  simp [effectiveInventoryRebate, Schedule.rebate, ha.le]

/-- The selected bulk pieces in each slot. A slot can also decline a rebate. -/
structure InventoryPieces {k q : ℕ} (R : SalesRecord k q) where
  piece : Fin k → Finset (Good k q)
  available : ∀ i, piece i = ∅ ∨ offered i (R.witness i) (piece i)
  earlier : ∀ i x, x ∈ piece i → predecessors R.witness i x

namespace InventoryPieces
variable {k q : ℕ} {R : SalesRecord k q} (B : InventoryPieces R)

theorem inSlice (i : Fin k) : B.piece i ⊆ slice (R.witness i) i := by
  rcases B.available i with h | ⟨_,_,_,_,h⟩
  · rw [h]
    exact empty_subset _
  · intro x hx
    exact mem_slice.mpr ((h x).mp hx).1

/-- Items in the selected piece that are unsold and miss every later own test. -/
def chargeAt (i : Fin k) : Finset (Good k q) :=
  (B.piece i \ R.sold i).filter fun x => ∀ h, i < h → x (R.witness h) ≠ h

theorem unique_hit {i : Fin k} {x : Good k q} (hx : x ∈ B.chargeAt i) :
    sole R.witness i x := by
  obtain ⟨hx,hlater⟩ := mem_filter.mp hx
  have hp := (mem_sdiff.mp hx).1
  intro h
  constructor
  · intro hh
    rcases lt_trichotomy h i with hlt | heq | hgt
    · exact False.elim (B.earlier i x hp h hlt hh)
    · exact heq
    · exact False.elim (hlater h hgt hh)
  · intro heq
    subst h
    exact mem_slice.mp (B.inSlice i hp)

/-- Combining the charges over the slots of one record counts each item once. -/
def charged : Finset (Good k q) := univ.biUnion B.chargeAt

theorem charged_subset : B.charged ⊆ opportunities R \ univ.biUnion R.sold := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have hhit := B.unique_hit hi
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,mem_slice.mpr ((hhit i).mpr rfl)⟩,?_⟩
  intro h
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  have hji := (hhit j).mp (mem_slice.mp (R.inSlice j hj))
  subst j
  exact (mem_sdiff.mp (mem_filter.mp hi).1).2 hj

theorem mass_charged :
    inventoryMass B.charged = ∑ i, inventoryMass (B.chargeAt i) := by
  have hdis : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
      Disjoint (B.chargeAt i) (B.chargeAt j) := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro x hi hj
    exact hne (((B.unique_hit hj) i).mp (((B.unique_hit hi) i).mpr rfl))
  unfold charged inventoryMass
  rw [card_biUnion hdis, Nat.cast_sum, sum_div]

/-- An offered rebate consumes the corresponding loss in sale capacity. This
bound takes a normalized error on the missing-sale estimate for this slot. -/
theorem slotCredit_le_charged (hk : 1 < k) (i : Fin k) {ε : ℚ}
    (hε : Schedule.lam i * inventoryMass (B.piece i \ R.sold i) ≤
      inventoryMass (B.chargeAt i) + ε) :
    (sliceValue i (R.witness i)).value (R.sold i) / Fintype.card (Good k q) ≤
    inventoryMass (R.sold i) - effectiveInventoryRebate i (R.witness i) (B.piece i) / (k : ℚ) +
      inventoryMass (B.chargeAt i) + ε := by
  have hm : (0 : ℚ) < Fintype.card (Good k q) := by
    exact_mod_cast inventoryGoods_pos (q := q) (show 0 < k by omega)
  have hs := slice_inventoryMass i (R.witness i)
  unfold inventoryMass at hs
  have hlocal :
      (sliceValue i (R.witness i)).value (R.sold i) ≤
        (R.sold i).card -
          ((slice (R.witness i) i).card : ℚ) * effectiveInventoryRebate i (R.witness i) (B.piece i) +
        Schedule.lam i * ((B.piece i \ R.sold i).card : ℚ) := by
    rcases B.available i with h | h
    · simpa [h, effectiveInventoryRebate_empty hk, inter_eq_left.mpr (R.inSlice i)] using
        sliceValue_le_card i (R.witness i) (R.sold i)
    · exact sliceValue_le_offered_rebate i (R.witness i) h (R.inSlice i) (Schedule.lam_pos hk i)
  have hval := div_le_div_of_nonneg_right hlocal hm.le
  rw [add_div, sub_div, mul_comm ((slice (R.witness i) i).card : ℚ),
    mul_div_assoc, hs, mul_one_div, mul_div_assoc] at hval
  unfold inventoryMass at hε ⊢
  linarith only [hval,hε]

end InventoryPieces

/-- Goods which have a sale opportunity in every record of the family. -/
def allHitGoods {ι : Type} {k q : ℕ} (J : Finset ι) (R : ι → SalesRecord k q) :
    Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∀ j ∈ J, x ∈ opportunities (R j)

/-- All-hit goods for which a charge consumes the baseline one-sale deduction. -/
def allHitReturned {ι : Type} {k q : ℕ} (J : Finset ι) (R : ι → SalesRecord k q)
    (B : ∀ j, InventoryPieces (R j)) : Finset (Good k q) := by
  classical
  exact univ.filter fun x =>
    (∀ j ∈ J, x ∈ opportunities (R j)) ∧ ∃ j ∈ J, x ∈ (B j).charged

/-- The itemwise charging inequality applies to any local valuation whose
credited welfare is bounded by the net rebate estimates. -/
theorem cover_cost_ge_charged_budget {ι : Type} {k q : ℕ}
    (hk : 0 < k) (J : Finset ι) (R : ι → SalesRecord k q)
    (charge : ι → Finset (Good k q)) (paid rebate error : ι → ℚ) (P : ℚ)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).leftover))
    (hcharge : ∀ j ∈ J, charge j ⊆ opportunities (R j) \ univ.biUnion (R j).sold)
    (hpaid : ∀ j ∈ J, P + rebate j - error j ≤ paid j +
      inventoryMass (univ.biUnion (R j).sold) + inventoryMass (charge j)) :
    (J.card : ℚ)*(P-Schedule.c k) + inventoryMass (allHitGoods J R) +
      (∑ j ∈ J, rebate j) - (∑ j ∈ J, error j) -
        inventoryMass (univ.filter fun x => x ∈ allHitGoods J R ∧ ∃ j ∈ J, x ∈ charge j) ≤
      ∑ j ∈ J, paid j := by
  classical
  let m : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (inventoryGoods_pos (q := q) hk)
  let sold (j : ι) := univ.biUnion (R j).sold
  let possible (j : ι) := opportunities (R j)
  let common := allHitGoods J R
  let returned := univ.filter fun x => x ∈ common ∧ ∃ j ∈ J, x ∈ charge j
  have hsold (j : ι) : sold j ⊆ possible j := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,(R j).inSlice i hi⟩
  have hcap := total_capacity_with_charges univ J possible sold charge
    (fun _ _ => subset_univ _) (fun j _ => hsold j) hcharge (by
      intro x hx
      obtain ⟨j,hj,hr⟩ := mem_biUnion.mp (hcover hx)
      exact ⟨j,hj,(mem_sdiff.mp hr).2⟩)
  have hreturned : (univ.filter fun x => (∀ j ∈ J, x ∈ possible j) ∧ ∃ j ∈ J, x ∈ charge j) =
      returned := by
    ext x
    simp [returned, common, allHitGoods, possible]
  rw [hreturned] at hcap
  have hcapQ :
      (∑ j ∈ J, ((sold j).card : ℚ)) + (∑ j ∈ J, ((charge j).card : ℚ)) + (common.card : ℚ) ≤
        (∑ j ∈ J, ((possible j).card : ℚ)) + (returned.card : ℚ) := by
    exact_mod_cast hcap
  have hcapMass := div_le_div_of_nonneg_right hcapQ hm.le
  simp only [add_div,sum_div] at hcapMass
  change (∑ j ∈ J, inventoryMass (sold j)) + (∑ j ∈ J, inventoryMass (charge j)) +
    inventoryMass common ≤ (∑ j ∈ J, inventoryMass (possible j)) + inventoryMass returned at hcapMass
  simp only [possible, opportunities_inventoryMass _ hk, sum_const,nsmul_eq_mul] at hcapMass
  have hsum := sum_le_sum hpaid
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at hsum
  change _ + inventoryMass common + _ - _ - inventoryMass returned ≤ _
  linarith only [hsum,hcapMass]

/-- Every full cover by records pays the opening margin, the common-hit
deduction, and the net local rebates. Each all-hit good returns at most one
sale, regardless of how many selected pieces charge it. -/
theorem full_inventory_price_ge_charged_budget {ι : Type} {k q : ℕ}
    (hk : 1 < k) (J : Finset ι) (R : ι → RegularRecord k q)
    (B : ∀ j, InventoryPieces (R j).val) (ε : ι → Fin k → ℚ)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover))
    (hcharge : ∀ j ∈ J, ∀ i, Schedule.lam i * inventoryMass ((B j).piece i \ (R j).val.sold i) ≤
      inventoryMass ((B j).chargeAt i) + ε j i) :
    (J.card : ℚ) * (Schedule.opening k - Schedule.c k) +
        inventoryMass (allHitGoods J (fun j => (R j).val)) +
        (∑ j ∈ J, ∑ i, effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i) / (k : ℚ)) -
        (∑ j ∈ J, ∑ i, ε j i) - inventoryMass (allHitReturned J (fun j => (R j).val) B) ≤
      ∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  let m : ℚ := Fintype.card (Good k q)
  have hk' : 0 < k := by omega
  have hm : 0 < m := Nat.cast_pos.mpr (inventoryGoods_pos (q := q) hk')
  let sold (j : ι) := univ.biUnion (R j).val.sold
  let charge (j : ι) := (B j).charged
  have hrec (j : ι) (hj : j ∈ J) :
      recordCredit (R j).val / m ≤ inventoryMass (sold j) -
        (∑ i, effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i) / (k : ℚ)) +
        inventoryMass (charge j) + ∑ i, ε j i := by
    have hslot (i : Fin k) :
        (sliceValue i ((R j).val.witness i)).value ((R j).val.sold i) / m ≤
          inventoryMass ((R j).val.sold i) -
            effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i) / (k : ℚ) +
          inventoryMass ((B j).chargeAt i) + ε j i := by
      exact (B j).slotCredit_le_charged hk i (hcharge j hj i)
    have hsum := sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ => hslot i)
    simp only [sum_add_distrib,sum_sub_distrib, ← sum_div] at hsum
    rw [show (∑ i, inventoryMass ((R j).val.sold i)) = inventoryMass (sold j) by
      unfold inventoryMass sold
      rw [← sum_div, ← Nat.cast_sum, card_biUnion (fun i _ l _ hil => (R j).val.disjoint i l hil)],
      ← (B j).mass_charged] at hsum
    simpa [recordCredit, sum_div, charge] using hsum
  have hprice (j : ι) (hj : j ∈ J) :
      Schedule.opening k - recordCredit (R j).val/m ≤ (finalMenu k q).price (some (R j))/m := by
    have h := div_le_div_of_nonneg_right
      (le_max_right 0 (openingPrice k q-recordCredit (R j).val)) hm.le
    change (openingPrice k q-recordCredit (R j).val)/m ≤ _ at h
    have hP : openingPrice k q / m = Schedule.opening k := by
      change m * Schedule.opening k / m = _
      rw [mul_comm, mul_div_cancel_right₀ _ hm.ne']
    rwa [sub_div, hP] at h

  have hCore := cover_cost_ge_charged_budget hk' J (fun j => (R j).val) charge
    (fun j => (finalMenu k q).price (some (R j))/m)
    (fun j => ∑ i, effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i) / (k : ℚ))
    (fun j => ∑ i, ε j i) (Schedule.opening k) hcover (fun j _ => (B j).charged_subset)
    (fun j hj => by linarith only [hrec j hj, hprice j hj])
  have hReturn : (univ.filter fun x => x ∈ allHitGoods J (fun j => (R j).val) ∧
      ∃ j ∈ J, x ∈ charge j) = allHitReturned J (fun j => (R j).val) B := by
    ext x
    simp [allHitReturned, allHitGoods, charge]
  rwa [hReturn] at hCore

theorem not_mem_opportunities_iff_misses {k q : ℕ} (R : SalesRecord k q) (x : Good k q) :
    x ∉ opportunities R ↔ misses R.witness x := by
  simp [opportunities,mem_biUnion,misses]

/-- A charge from a piece requiring a missed rival only deducts sales outside
the common-hit event. -/
theorem allHitReturned_empty_of_missed_rival {ι : Type} {k q : ℕ}
    (J : Finset ι) (R : ι → SalesRecord k q) (B : ∀ j, InventoryPieces (R j))
    (h : ∀ j ∈ J, ∀ i x, x ∈ (B j).piece i → ∃ l ∈ J, misses (R l).witness x) :
    allHitReturned J R B = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hAll,j,hj,hCharge⟩ := (mem_filter.mp hx).2
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hCharge
  obtain ⟨l,hl,hm⟩ := h j hj i x (mem_sdiff.mp (mem_filter.mp hi).1).1
  exact (not_mem_opportunities_iff_misses _ _).mpr hm (hAll l hl)

/-- A bounded optimal menu cover reduces the full-inventory price to its
explicit whole-market option or a comparably sized family of regular records. -/
theorem cover_value_lower_from_record_budget {α ι : Type} [Fintype α] [DecidableEq α]
    [Fintype (Option ι)] (C : CoverMenu α (Option ι)) (N : ℕ) {L : ℚ}
    (hmin : ∃ J : Finset (Option ι), C.covers J univ ∧ C.value univ = C.cost J ∧ J.card ≤ N)
    (hwhole : L ≤ C.price none / Fintype.card α)
    (hbudget : ∀ J : Finset ι, J.card ≤ N →
      (univ : Finset α) ⊆ J.biUnion (fun r => C.piece (some r)) →
      L ≤ ∑ r ∈ J, C.price (some r) / Fintype.card α) :
    L ≤ C.value univ / Fintype.card α := by
  classical
  obtain ⟨J,hcov,hcost,hcard⟩ := hmin
  let M : ℚ := Fintype.card α
  have hM : 0 ≤ M := Nat.cast_nonneg _
  rw [hcost, CoverMenu.cost, sum_div]
  by_cases hn : none ∈ J
  · apply hwhole.trans
    exact single_le_sum (fun r _ => div_nonneg (C.nonneg r) hM) hn
  · let e : ι ↪ Option (ι) :=
      ⟨some, Option.some_injective _⟩
    let T := J.preimage e e.injective.injOn
    have hm : T.map e = J := by
      ext r
      cases r with
      | none => simp [e,hn]
      | some r => simp [T,e,Finset.mem_preimage]
    have hc : T.card ≤ N := by
      rwa [← card_map e, hm]
    have hT : (univ : Finset α) ⊆ T.biUnion (fun r => C.piece (some r)) := by
      intro x hx
      obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp (hcov hx)
      rw [← hm] at hp
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hp
      exact mem_biUnion.mpr ⟨r,hr,hxp⟩
    rw [← hm, sum_map]
    exact hbudget T hc hT

theorem lastValue_lower_from_cover_budget {k q N : ℕ} {L : ℚ}
    (hmin : ∃ J : Finset (Option (RegularRecord k q)),
      (finalMenu k q).covers J univ ∧ (lastValue k q).value univ = (finalMenu k q).cost J ∧
        J.card ≤ N)
    (hwhole : L ≤ (finalMenu k q).price none / Fintype.card (Good k q))
    (hbudget : ∀ J : Finset (RegularRecord k q), J.card ≤ N →
      (univ : Finset (Good k q)) ⊆ J.biUnion (fun r => r.val.leftover) →
      L ≤ ∑ r ∈ J, (finalMenu k q).price (some r) / Fintype.card (Good k q)) :
    L ≤ (lastValue k q).value univ / Fintype.card (Good k q) := by
  classical
  letI := Fintype.ofFinite (Option (RegularRecord k q))
  exact cover_value_lower_from_record_budget (finalMenu k q) N hmin hwhole hbudget

end
end SubadditiveProphet.Construction
