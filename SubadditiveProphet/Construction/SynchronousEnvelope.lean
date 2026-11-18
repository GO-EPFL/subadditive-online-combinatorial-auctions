import SubadditiveProphet.Construction.RivalMass

namespace SubadditiveProphet.Construction
open Finset CommonPartition
open scoped BigOperators
noncomputable section

variable {k q : ℕ}

/-- The distinct tests of the three paths when all three skip the current date. -/
def synchronousEnvelopeCount (own r s : Path k q) (i : Fin k) : ℕ :=
  maskedTestCount (univ : Finset (Fin 3)) ![own,r,s]
    (fun _ : Fin 3 => univ.erase i)

/-- The common all-hit event that can return one sale for a synchronous
rebate. Each participating path hits solely at the current date. -/
def synchronousEnvelope (own r s : Path k q) (i : Fin k) : Finset (Good k q) := by
  classical
  exact (slice (own i) i).filter fun x => sole own i x ∧ sole r i x ∧ sole s i x

private theorem envelope_mem_iff_masked (own r s : Path k q) (i : Fin k)
    (hr : r i = own i) (hs : s i = own i) (x : Good k q) :
    x ∈ synchronousEnvelope own r s i ↔
      x ∈ maskedMissOnSlice (univ : Finset (Fin 3)) ![own,r,s]
        (fun _ : Fin 3 => univ.erase i) (own i) i := by
  simp only [synchronousEnvelope,maskedMissOnSlice,mem_filter,mem_slice]
  apply and_congr_right
  intro hx
  have he (t : Path k q) (ht : t i = own i) :
      sole t i x ↔ ∀ h ∈ (univ : Finset (Fin k)).erase i, x (t h) ≠ h := by
    simp only [sole,mem_erase,mem_univ,and_true]
    constructor
    · intro h j hj heq
      exact hj ((h j).mp heq)
    · intro h j
      by_cases hji : j=i
      · subst j
        simp [ht,hx]
      · simp [hji,h j hji]
  simp only [he own rfl,he r hr,he s hs]
  constructor
  · rintro ⟨ho,hr',hs'⟩ j _
    fin_cases j
    · exact ho
    · exact hr'
    · exact hs'
  · intro h
    exact ⟨h 0 (mem_univ _),h 1 (mem_univ _),h 2 (mem_univ _)⟩

/-- The synchronous envelope's finite mass has the expected joint survival
exponent and one categorical comparison error. -/
theorem synchronousEnvelope_mass_approx (own r s : Path k q) (i : Fin k)
    (hr : r i = own i) (hs : s i = own i) :
    |sliceMass i (own i) (synchronousEnvelope own r s i) -
      (Schedule.w k)^(synchronousEnvelopeCount own r s i)| ≤ 12/(k:ℚ) := by
  have he : synchronousEnvelope own r s i =
      maskedMissOnSlice (univ : Finset (Fin 3)) ![own,r,s] (fun _ : Fin 3 => univ.erase i)
        (own i) i := by
    ext x
    exact envelope_mem_iff_masked own r s i hr hs x
  rw [he]
  have h := maskedMissOnSlice_approx (univ : Finset (Fin 3)) ![own,r,s]
    (fun _ : Fin 3 => univ.erase i) (own i) i (by simp)
  norm_num [synchronousEnvelopeCount] at h ⊢
  exact h

theorem synchronousCharge_subset_envelope (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (hr : r i = R.witness i) (hs : s i = R.witness i)
    (B : InventoryPieces R)
    (hB : RealizesInventoryPiece R i (.synchronous r s) (B.piece i)) :
    B.chargeAt i ⊆ synchronousEnvelope R.witness r s i := by
  classical
  intro x hx
  have hh := B.unique_hit hx
  have hp := (hB x).mp (mem_sdiff.mp (mem_filter.mp hx).1).1
  have h (j : Fin k) (hj : j ≠ i) : x (r j) ≠ j ∧ x (s j) ≠ j := hp.2.2 j hj
  have hr' : sole r i x := by
    intro j
    by_cases hj : j=i
    · subst j
      simp [hr,hp.1]
    · exact ⟨fun hhit => False.elim ((h j hj).1 hhit),fun he => False.elim (hj he)⟩
  have hs' : sole s i x := by
    intro j
    by_cases hj : j=i
    · subst j
      simp [hs,hp.1]
    · exact ⟨fun hhit => False.elim ((h j hj).2 hhit),fun he => False.elim (hj he)⟩
  unfold synchronousEnvelope
  exact mem_filter.mpr ⟨mem_slice.mpr hp.1,hh,hr',hs'⟩

theorem synchronousEnvelopeCount_eq_overlap (own r s : Path k q) (i : Fin k)
    (hr : r i = own i) (hs : s i = own i) :
    synchronousEnvelopeCount own r s i + 1 =
      overlapTestCount (univ : Finset (Fin 3)) ![own,r,s] := by
  let f (h : Fin k) := ((univ : Finset (Fin 3)).image (fun j => (![own,r,s] : Fin 3 → Path k q) j h)).card
  have hi : f i = 1 := by
    have h : (univ : Finset (Fin 3)) = {0,1,2} := by decide
    simp [f,h,hr,hs]
  have hf (j : Fin k) :
      (((univ : Finset (Fin 3)).filter fun _ => j ∈ (univ : Finset (Fin k)).erase i).image
        (fun l => (![own,r,s] : Fin 3 → Path k q) l j)).card = if j=i then 0 else f j := by
    by_cases h : j=i
    · simp [h]
    · simp [h,f]
  unfold synchronousEnvelopeCount maskedTestCount overlapTestCount
  simp only [hf]
  have hsum : (∑ j : Fin k, if j=i then 0 else f j) = ∑ j ∈ (univ : Finset (Fin k)).erase i, f j := by
    calc
      _ = ∑ j : Fin k, if j≠i then f j else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases h : j=i <;> simp [h]
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext j
        simp
  rw [hsum]
  calc
    _ = (∑ j ∈ univ.erase i, f j)+f i := congrArg ((∑ j ∈ univ.erase i, f j) + ·) hi.symm
    _ = _ := sum_erase_add _ f (mem_univ i)

/-- Future dates where the own-path test was already imposed as a miss by a
rival in the synchronous piece. -/
def synchronousFutureOverlap (own r s : Path k q) (i : Fin k) : ℕ :=
  ((Ioi i).filter fun j => own j = r j ∨ own j = s j).card



theorem synchronousEnvelopeCount_gap (own r s : Path k q) (i : Fin k) :
    synchronousRivalsCount own r s i + (k-(i.val+1)) =
      synchronousEnvelopeCount own r s i + synchronousFutureOverlap own r s i := by
  classical
  let P := Iio i
  let F := Ioi i
  let D := (univ : Finset (Fin k)).erase i
  have hD : P ∪ F = D := by
    ext j
    simp only [P,F,D,mem_union,mem_Iio,mem_Ioi,mem_erase,mem_univ,and_true]
    constructor
    · exact fun h => h.elim (fun a => a.ne) (fun b => b.ne.symm)
    · intro h
      rcases lt_trichotomy j i with a | b | c
      · exact Or.inl a
      · exact False.elim (h b)
      · exact Or.inr c
  have hPF : Disjoint P F := by
    refine disjoint_left.mpr fun j hp hf => ?_
    exact (lt_asymm (mem_Iio.mp hp)) (mem_Ioi.mp hf)
  have hPD : P ∩ D = P := inter_eq_left.mpr (hD ▸ subset_union_left)
  have hCard : D.card = P.card+F.card := by rw [← hD,card_union_of_disjoint hPF]
  have hFuture : F.card = k-(i.val+1) := by
    dsimp [F]
    rw [Fin.card_Ioi]
    omega
  have hadd (Q : Fin k → Prop) [DecidablePred Q] :
      (D.filter Q).card = (P.filter Q).card + (F.filter Q).card := by
    rw [← hD,filter_union,card_union_of_disjoint]
    exact hPF.mono (filter_subset _ _) (filter_subset _ _)
  have hdup :
      pairCoincidenceCount own r F + pairCoincidenceCount own s F =
      synchronousFutureOverlap own r s i + tripleCoincidenceCount own r s F := by
    let U := F.filter fun j => own j = r j
    let V := F.filter fun j => own j = s j
    have hU : U ∪ V = F.filter (fun j => own j = r j ∨ own j = s j) := by
      ext j
      simp [U,V]
      tauto
    have hV : U ∩ V = F.filter (fun j => own j = r j ∧ own j = s j) := by
      ext j
      simp [U,V]
      tauto
    have h := card_union_add_card_inter U V
    rw [hU,hV] at h
    exact h.symm
  have hp := maskedTestCount_three own r s P D D
  change synchronousRivalsCount own r s i + _ + _ + _ = _ at hp
  simp only [hPD,inter_self] at hp
  have hd := maskedTestCount_three own r s D D D
  change synchronousEnvelopeCount own r s i + _ + _ + _ = _ at hd
  simp only [inter_self] at hd
  have h₁ : pairCoincidenceCount own r D = pairCoincidenceCount own r P + pairCoincidenceCount own r F :=
    hadd (fun j => own j = r j)
  have h₂ : pairCoincidenceCount own s D = pairCoincidenceCount own s P + pairCoincidenceCount own s F :=
    hadd (fun j => own j = s j)
  have h₃ : tripleCoincidenceCount own r s D = tripleCoincidenceCount own r s P + tripleCoincidenceCount own r s F :=
    hadd (fun j => own j = r j ∧ own j = s j)
  omega

/-- The synchronous lost-sale survival factor is the common all-hit
envelope's survival factor times the precise remaining overlap correction. -/
theorem synchronous_survival_exact (own r s : Path k q) (i : Fin k) :
    Schedule.lam i * (Schedule.w k)^(synchronousRivalsCount own r s i) =
      (Schedule.w k)^(synchronousEnvelopeCount own r s i) *
      (Schedule.w k)^(synchronousFutureOverlap own r s i) := by
  rw [Schedule.lam,mul_comm,← pow_add,synchronousEnvelopeCount_gap,pow_add]


/-- A single slice's normalized charge translates to a whole-market charge
with a factor of one over the number of buyers. -/
theorem inventoryMass_eq_sliceMass_div (i : Fin k) (col : Column k q) (B : Finset (Good k q)) :
    inventoryMass B = sliceMass i col B/(k:ℚ) := by
  have hs : (0:ℚ) < (slice col i).card := Nat.cast_pos.mpr
    (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hm : (0:ℚ) < Fintype.card (Good k q) :=
    Nat.cast_pos.mpr (inventoryGoods_pos (Nat.zero_lt_of_lt i.isLt))
  calc
    _ = sliceMass i col B * inventoryMass (slice col i) := by
      unfold sliceMass inventoryMass
      field_simp [hs.ne',hm.ne']
    _ = _ := by rw [slice_inventoryMass,mul_one_div]


/-- Dates at which at least two of the three paths use the same column. -/
def synchronousOverlapDates (own r s : Path k q) : Finset (Fin k) :=
  univ.filter fun j => own j=r j ∨ own j=s j ∨ r j=s j

theorem synchronousFutureOverlap_le (own r s : Path k q) (i : Fin k) :
    synchronousFutureOverlap own r s i ≤ (synchronousOverlapDates own r s).card := by
  apply card_le_card
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (mem_filter.mp hj).2.imp id Or.inl

/-- At a common date the missed-sale mass is bracketed by the whole
envelope mass and that mass times the survival factor for days with any
pair overlap, up to the explicit finite categorical error. -/
theorem synchronous_lambda_mass_bounds (R : SalesRecord k q) (r s : Path k q) (i : Fin k)
    (hk : 1 < k) (B : Finset (Good k q))
    (hB : RealizesInventoryPiece R i (.synchronous r s) B) :
    let f := (Schedule.w k)^(synchronousEnvelopeCount R.witness r s i)
    let m := sliceMass i (R.witness i) B
    f*(Schedule.w k)^(synchronousOverlapDates R.witness r s).card-12/(k:ℚ) ≤ Schedule.lam i*m ∧
      Schedule.lam i*m ≤ f+12/(k:ℚ) := by
  dsimp only
  let f := (Schedule.w k)^(synchronousEnvelopeCount R.witness r s i)
  let c := (synchronousOverlapDates R.witness r s).card
  let m := sliceMass i (R.witness i) B
  let ε : ℚ := 12/k
  change f*(Schedule.w k)^c-ε ≤ Schedule.lam i*m ∧ Schedule.lam i*m ≤ f+ε
  have hx := abs_le.mp (synchronous_mass_approx R r s i B hB)
  have hLo := mul_le_mul_of_nonneg_left hx.1 (Schedule.lam_mem i).1
  have hHi := mul_le_mul_of_nonneg_left hx.2 (Schedule.lam_mem i).1
  have hE := synchronous_survival_exact R.witness r s i
  change Schedule.lam i*(Schedule.w k)^(synchronousRivalsCount R.witness r s i) =
    f*(Schedule.w k)^(synchronousFutureOverlap R.witness r s i) at hE
  change Schedule.lam i*(-ε) ≤
    Schedule.lam i*(m-(Schedule.w k)^(synchronousRivalsCount R.witness r s i)) at hLo
  change Schedule.lam i*(m-(Schedule.w k)^(synchronousRivalsCount R.witness r s i)) ≤
    Schedule.lam i*ε at hHi
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have hErr := mul_le_of_le_one_left he (Schedule.lam_mem i).2
  have hw : 0 ≤ Schedule.w k := (Schedule.w_pos hk).le
  have hw' : Schedule.w k ≤ 1 := (Schedule.w_lt_one (by omega : 0 < k)).le
  have hf : 0 ≤ f := pow_nonneg hw _
  have hExp := pow_le_pow_of_le_one hw hw' (synchronousFutureOverlap_le R.witness r s i)
  have hbrL := mul_le_mul_of_nonneg_left hExp hf
  have hbrU := mul_le_of_le_one_right hf (pow_le_one₀ hw hw' (n := synchronousFutureOverlap R.witness r s i))
  constructor
  · linarith only [hLo,hE,hErr,hbrL]
  · linarith only [hHi,hE,hErr,hbrU]

end
end SubadditiveProphet.Construction
