import SubadditiveProphet.Construction.MaskedOverlap
import SubadditiveProphet.Construction.InventoryFiber
import SubadditiveProphet.Construction.RivalRebate

/-! The guaranteed base rebate of a permissible one-rival piece. -/
namespace SubadditiveProphet.Budgets
open Finset CommonPartition Construction
noncomputable section

private theorem maskedTestCount_le_sum {ι : Type} {k q : ℕ} (J : Finset ι)
    (W : ι → Construction.Path k q) (dates : ι → Finset (Fin k)) :
    maskedTestCount J W dates ≤ ∑ j ∈ J, (dates j).card := by
  classical
  unfold maskedTestCount
  calc
    _ ≤ ∑ h : Fin k, (J.filter fun j => h∈dates j).card :=
      sum_le_sum fun _ _ => card_image_le
    _ = _ := by
      simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [sum_ite_mem,univ_inter]

private theorem one_rival_sliceMass_ge {k q : ℕ} (hk : 1 < k)
    (R : SalesRecord k q) (other : Construction.Path k q) (i : Fin k) (hother : other i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.one other) B) :
    Schedule.a i-12/(k:ℚ) ≤ sliceMass i (R.witness i) B := by
  let J : Finset (Fin 2) := univ
  let W : Fin 2 → Construction.Path k q := ![R.witness,other]
  let dates : Fin 2 → Finset (Fin k) := ![Iio i,univ]
  have hEq : maskedMissOnSlice J W dates (R.witness i) i = B := by
    classical
    ext x
    rw [hB x]
    simp only [maskedMissOnSlice,mem_filter,mem_slice]
    apply and_congr_right
    intro _
    constructor
    · intro h
      exact ⟨fun d hd => h 0 (mem_univ _) d (mem_Iio.2 hd), fun d => h 1 (mem_univ _) d (mem_univ d)⟩
    · rintro ⟨h₀,h₁⟩ j _
      fin_cases j
      · intro d hd
        exact h₀ d (mem_Iio.1 hd)
      · intro d _
        exact h₁ d
  have hfilter : ∀ j ∈ J, i ∈ dates j → W j i ≠ R.witness i := by
    intro j _
    fin_cases j <;> simp [W,dates,hother]
  have happ := maskedMissOnSlice_approx J W dates (R.witness i) i hfilter
  rw [hEq] at happ
  have hCount : maskedTestCount J W dates ≤ k+i.val := by
    have h := maskedTestCount_le_sum J W dates
    simpa [J,dates,Fin.sum_univ_two,Fin.card_Iio,Nat.add_comm] using h
  have hw := Schedule.w_lt_one (show 0 < k by omega)
  have hsurv := pow_le_pow_of_le_one (Schedule.w_pos hk).le hw.le hCount
  change (Schedule.w k)^(k+i.val) ≤ (Schedule.w k)^(maskedTestCount J W dates) at hsurv
  rw [pow_add,← Schedule.r,← Schedule.u,← Schedule.a] at hsurv
  have hh := (abs_le.mp happ).1
  norm_num [J] at hh
  dsimp only [J] at hsurv
  have h6 : 6/(k:ℚ) ≤ 12/(k:ℚ) :=
    div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  calc
    _ ≤ Schedule.a i - 6/(k:ℚ) := sub_le_sub_left h6 _
    _ ≤ _ := (sub_le_iff_le_add).2 (hsurv.trans hh)

theorem one_rival_base_rebate {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (R : SalesRecord k q) (other : Construction.Path k q) (i : Fin k) (hother : other i ≠ R.witness i)
    (B : Finset (Good k q)) (hB : RealizesInventoryPiece R i (.one other) B) :
    Schedule.z i+Schedule.j i-12/(k:ℚ) ≤ effectiveInventoryRebate i (R.witness i) B := by
  let m := sliceMass i (R.witness i) B
  have hMass : Schedule.a i-12/(k:ℚ) ≤ m := one_rival_sliceMass_ge hk R other i hother B hB
  have hm : 0 ≤ m := by unfold m sliceMass; positivity
  have hSub : B ⊆ slice (R.witness i) i :=
    fun x hx => mem_slice.mpr ((hB x).mp hx).1
  have hhpos : 0 < (slice (R.witness i) i).card :=
    card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩
  have hCard : (B.card : ℚ) ≤ ((slice (R.witness i) i).card : ℚ) := by exact_mod_cast card_le_card hSub
  have hm' : m ≤ 1 := (div_le_one (by exact_mod_cast hhpos)).2 hCard
  have hFloor := Schedule.rebate_price_floor hk hr hT i hm hm'
  have hReb : Schedule.rebate i m ≤ Schedule.lam i*m := by
    have hInt : Schedule.rebate i m/Schedule.lam i ≤ m := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ (Schedule.lam_pos hk i)).1 hInt
  change Schedule.z i+Schedule.j i-12/(k:ℚ) ≤ min (Schedule.rebate i m) (Schedule.lam i*m)
  rw [min_eq_left hReb]
  have hh : Schedule.a i ≤ Schedule.A i := by
    unfold Schedule.A
    nlinarith only [mul_nonneg (Schedule.c_pos hk).le (Schedule.a_pos hk i).le]
  have h := Schedule.rebate_ge_old_chord_sub_error hk hr hT i le_rfl (by positivity) hMass
  rw [min_eq_left hh,sub_self,mul_zero,add_zero] at h
  have herror := mul_le_of_le_one_left (show (0:ℚ) ≤ 12/k by positivity) (Schedule.lam_mem i).2
  linarith only [h,herror]

/-- The dates when all records share the same witness column. -/
def unanimousDates {ι : Type} {k q : ℕ} (J : Finset ι) (W : ι → Construction.Path k q) : Finset (Fin k) := by
  classical
  exact univ.filter fun i => ∀ a ∈ J, ∀ b ∈ J, W a i = W b i

theorem one_rival_cover_price_ge {ι : Type} {k q : ℕ} (hk : 1 < k)
    (hr : Schedule.r k ≤ 2/5) (hT : 3/4 ≤ Schedule.expT k)
    (J : Finset ι) (R : ι → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover)) :
    let E := unanimousDates J (fun j => (R j).val.witness)
    ((J.card:ℚ) * (Schedule.opening k - Schedule.c k)) +
        inventoryMass (allHitGoods J (fun j => (R j).val)) +
        (J.card:ℚ)*((∑ i ∈ univ \ E, (Schedule.z i+Schedule.j i))/(k:ℚ)) -
        (J.card:ℚ)*(30/(k:ℚ)+2/(k:ℚ)^2) ≤
      ∑ j ∈ J, ((finalMenu k q).price (some (R j)) / Fintype.card (Good k q)) := by
  classical
  let W (j : ι) := (R j).val.witness
  let E := unanimousDates J W
  let eligible (j : ι) (i : Fin k) := ∃ l ∈ J, W l i ≠ W j i
  let ps (j : ι) (i : Fin k) : Option (RivalPiece k q) :=
    if h : eligible j i then some (.one (W (Classical.choose h))) else none
  have hp (j : ι) (i : Fin k) (p : RivalPiece k q) (h : ps j i = some p) :
      p.admissible i ((R j).val.witness i) := by
    by_cases hj : eligible j i
    · have h' : .one (W (Classical.choose hj)) = p := Option.some.inj (by simpa only [ps,dif_pos hj] using h)
      rw [← h']
      exact (Classical.choose_spec hj).2
    · simp [ps,hj] at h
  let B (j : ι) := InventoryPieces.ofRivals (R j).val (ps j) (hp j)
  have hpiece (j : ι) (i : Fin k) :
      (B j).piece i = ∅ ∨ ∃ l ∈ J, W l i ≠ W j i ∧
        RealizesInventoryPiece (R j).val i (.one (W l)) ((B j).piece i) := by
    by_cases hj : eligible j i
    · exact Or.inr ⟨Classical.choose hj,(Classical.choose_spec hj).1,(Classical.choose_spec hj).2,
        fun _ => by simp [B,InventoryPieces.ofRivals,ps,hj]⟩
    · exact Or.inl (by simp [B,InventoryPieces.ofRivals,ps,hj])
  have hNo : allHitReturned J (fun j => (R j).val) B = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have h := (mem_filter.mp hx).2
    obtain ⟨j,_,hxj⟩ := h.2
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hxj
    have hm := (mem_sdiff.mp (mem_filter.mp hxi).1).1
    rcases hpiece j i with he | ⟨l,hl,_,hP⟩
    · simp [he] at hm
    · have hmiss := ((hP x).mp hm).2.2
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp (h.1 l hl)
      exact hmiss d (mem_slice.mp hd)
  have hE (j : ι) (hj : j ∈ J) (i : Fin k) : eligible j i ↔ i ∉ E := by
    constructor
    · rintro ⟨l,hl,hEq⟩ he
      exact hEq ((mem_filter.mp he).2 l hl j hj)
    · intro he
      by_contra h'
      have hSame (l : ι) (hl : l ∈ J) : W l i = W j i := by
        by_contra hn
        exact h' ⟨l,hl,hn⟩
      apply he
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro a ha b hb
      exact (hSame a ha).trans (hSame b hb).symm
  have hRate (j : ι) (hj : j ∈ J) :
      (∑ i ∈ univ \ E, (Schedule.z i+Schedule.j i))/(k:ℚ)-12/(k:ℚ) ≤
        (∑ i, (effectiveInventoryRebate i (W j i) ((B j).piece i)/(k:ℚ))) := by
    have hk' : 0 < (k:ℚ) := by positivity
    have hSum : (∑ i : Fin k, ((if i ∈ univ \ E then Schedule.z i+Schedule.j i-12/(k:ℚ) else 0)/(k:ℚ))) ≤
        ∑ i, (effectiveInventoryRebate i (W j i) ((B j).piece i)/(k:ℚ)) := by
      apply sum_le_sum
      intro i _
      apply div_le_div_of_nonneg_right _ hk'.le
      by_cases hi : i ∈ E
      · have hn : ¬ eligible j i := fun hd => (hE j hj i).mp hd hi
        have he : (B j).piece i = ∅ := by simp [B,InventoryPieces.ofRivals,ps,hn]
        simp [he,effectiveInventoryRebate_empty hk,hi]
      · have hel := (hE j hj i).mpr hi
        rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,hi⟩)]
        exact one_rival_base_rebate hk hr hT (R j).val (W (Classical.choose hel)) i
          (Classical.choose_spec hel).2 ((B j).piece i)
          (fun _ => by simp [B,InventoryPieces.ofRivals,ps,hel])
    rw [← sum_div,← sum_filter] at hSum
    have hf : (univ.filter fun i => i ∈ univ \ E) = univ \ E := by ext i; simp
    rw [hf,sum_sub_distrib,sub_div,sum_const,nsmul_eq_mul] at hSum
    have hc : ((univ \ E).card : ℚ) ≤ (k:ℚ) := by
      exact_mod_cast (show (univ \ E).card ≤ k from by simpa using card_le_univ (univ \ E))
    have hErr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 12/(k:ℚ))) hk'.le
    have he : (k:ℚ)*(12/(k:ℚ))/(k:ℚ) = 12/(k:ℚ) := by field_simp
    rw [he] at hErr
    linarith only [hSum,hErr]
  have hBudget := full_inventory_price_ge_rival_budget hk J R B hcover
    (fun j _ i => InventoryPieces.ofRivals_spec (R j).val (ps j) (hp j) i)
  rw [hNo] at hBudget
  have hTotal := sum_le_sum hRate
  rw [sum_const,nsmul_eq_mul,mul_sub] at hTotal
  change _ + _ + (J.card:ℚ) * ((∑ i ∈ univ \ E, (Schedule.z i+Schedule.j i))/(k:ℚ)) - _ ≤ _
  unfold inventoryMass at hBudget ⊢
  simp only [card_empty,Nat.cast_zero,zero_div,sub_zero] at hBudget
  rw [show (J.card:ℚ)*(30/(k:ℚ)+2/(k:ℚ)^2) =
    (J.card:ℚ)*(18/(k:ℚ)+2/(k:ℚ)^2)+(J.card:ℚ)*(12/(k:ℚ)) by ring]
  linarith only [hBudget,hTotal]

end
end SubadditiveProphet.Budgets
