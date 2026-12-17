import SubadditiveProphet.Construction.InventoryProjection
import SubadditiveProphet.Construction.SliceProbability
import SubadditiveProphet.HitAssociation

namespace SubadditiveProphet.Construction
open Finset CommonPartition Projection IndependentTests
open scoped BigOperators
noncomputable section

private def relevantColumns {k q : ℕ} (ps : Finset (Path k q)) : Finset (Column k q) :=
  ps.biUnion fun r => univ.image r

private theorem mem_relevantColumns {k q : ℕ} {ps : Finset (Path k q)} {r : Path k q}
    (hr : r ∈ ps) (h : Fin k) : r h ∈ relevantColumns ps :=
  mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨h,mem_univ _,rfl⟩⟩

private theorem relevantColumns_card_le {k q : ℕ} (ps : Finset (Path k q)) :
    (relevantColumns ps).card ≤ ps.card * k := by
  apply card_biUnion_le_card_mul
  intro r _
  simp [card_image_of_injective _ r.injective]

/-- Tested symbols in the columns that are random on the fiber. -/
private def fiberLabels {k q : ℕ} (K : Finset (Column k q)) (ps : Finset (Path k q))
    (col : Column k q) : Finset (Fin k) :=
  if col ∈ K then ∅ else ps.biUnion fun r => pathLabels r col

private theorem mem_fiberLabels {k q : ℕ} {K : Finset (Column k q)} {ps : Finset (Path k q)}
    {r : Path k q} (hr : r ∈ ps) {h : Fin k} (hK : r h ∉ K) :
    h ∈ fiberLabels K ps (r h) := by
  rw [fiberLabels, if_neg hK]
  exact mem_biUnion.mpr ⟨r,hr,(mem_pathLabels ..).mpr rfl⟩

private theorem fiberLabels_card_le {k q : ℕ} (K : Finset (Column k q)) (ps : Finset (Path k q))
    (col : Column k q) : (fiberLabels K ps col).card ≤ ps.card := by
  unfold fiberLabels
  split_ifs
  · simp
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _r ∈ ps, 1 := sum_le_sum fun r _ => pathLabels_card_le_one r col
      _ = _ := by simp

private theorem fiberLabels_card_sum_le {k q : ℕ} (K : Finset (Column k q))
    (ps : Finset (Path k q)) : ∑ col, (fiberLabels K ps col).card ≤ k*ps.card := by
  have h (col : Column k q) : (fiberLabels K ps col).card ≤ ∑ r ∈ ps, (pathLabels r col).card := by
    unfold fiberLabels
    split_ifs
    · simp
    · exact card_biUnion_le
  calc
    _ ≤ ∑ col, ∑ r ∈ ps, (pathLabels r col).card := sum_le_sum (fun col _ => h col)
    _ = _ := by rw [sum_comm]; simp [sum_pathLabels_card, Nat.mul_comm]

private def fiberOracle {k q : ℕ} (K : Finset (Column k q)) (x : Good k q)
    (A : Column k q → Finset (Fin k)) (z : Finset (Σ l, A l)) (l : Column k q) (j : Fin k) :
    Prop :=
  if l ∈ K then x l = j else ∃ h : j ∈ A l, Sigma.mk l ⟨j,h⟩ ∈ z

private theorem fiberOracle_mono {k q : ℕ} {K : Finset (Column k q)} {x : Good k q}
    {A : Column k q → Finset (Fin k)} {z t : Finset (Σ l, A l)} (h : z ⊆ t)
    {l : Column k q} {j : Fin k} : fiberOracle K x A z l j → fiberOracle K x A t l j := by
  unfold fiberOracle
  split_ifs
  · exact id
  · exact fun ⟨hj,hm⟩ => ⟨hj,h hm⟩

private theorem fiberOracle_word {k q : ℕ} (K : Finset (Column k q)) (x y : Good k q)
    (A : Column k q → Finset (Fin k)) (l : Column k q) (j : Fin k) (h : l ∉ K → j ∈ A l) :
    fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l))) l j ↔ splice K x y l = j := by
  unfold fiberOracle splice
  split_ifs with hl
  · rfl
  · simp only [sigmaHitsEquiv,Equiv.coe_fn_mk,mem_sigma,mem_univ,true_and,mem_observedHits]
    exact ⟨fun ⟨_,he⟩ => he.symm,fun he => ⟨h hl,he.symm⟩⟩

private theorem categorical_expect_fiber {k q : ℕ} (hk : 0 < k) (K : Finset (Column k q)) (x : Good k q)
    (A : Column k q → Finset (Fin k)) (f : Finset (Σ l, A l) → ℚ) (g : Good k q → ℚ)
    (h : ∀ y : Good k q,
      f (sigmaHitsEquiv (fun l => observedHits (A l) (y l))) = g (splice K x y)) :
    (categoricalColumns hk A).expect f = proj K g x := by
  rw [categoricalColumns, Law.expect_pushforward, uniform_columns_expect]
  exact expect_congr rfl (fun y _ => h y)

private theorem indicator_bounds (P : Prop) [Decidable P] : (if P then (1:ℚ) else 0) ∈ Set.Icc 0 1 := by
  split_ifs <;> norm_num

private theorem indicator_antitone {α : Type} [Preorder α] (P : α → Prop) [∀ x, Decidable (P x)]
    (h : ∀ ⦃s t⦄, s ≤ t → P t → P s) : Antitone (fun x => if P x then (1:ℚ) else 0) := by
  intro s t hst
  change (if P t then (1:ℚ) else 0) ≤ (if P s then (1:ℚ) else 0)
  by_cases ht : P t
  · rw [if_pos ht,if_pos (h hst ht)]
  · rw [if_neg ht]
    positivity

private theorem future_not_fixed {k q : ℕ} (R : SalesRecord k q) (i : Fin k)
    (J : Finset (Column k q)) {h : Fin k} (hh : i < h) :
    R.witness h ∉ J \ futureWitnessColumns R i := by
  have hm : R.witness h ∈ futureWitnessColumns R i :=
    mem_image.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  exact fun hl => (mem_sdiff.mp hl).2 hm

private theorem current_fixed {k q : ℕ} (R : SalesRecord k q) (i : Fin k)
    (J : Finset (Column k q)) (hi : R.witness i ∈ J) :
    R.witness i ∈ J \ futureWitnessColumns R i := by
  apply mem_sdiff.mpr ⟨hi,?_⟩
  intro h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  exact (mem_filter.mp hj).2.ne (R.witness.injective he).symm

private theorem fiber_future_independent {k q : ℕ} (hk : 0 < k) (R : SalesRecord k q)
    (i : Fin k) (J : Finset (Column k q)) (x : Good k q)
    (A : Column k q → Finset (Fin k)) (hA : ∀ h, i < h → h ∈ A (R.witness h)) : by
  classical
  exact
    let K := J \ futureWitnessColumns R i
    let p : ℚ := 1/(k:ℚ)
    let hp : 0 ≤ p := by positivity
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    (independentHits p hp hp').expect (fun z : Finset (Σ l, A l) =>
      if ∀ h, i < h → ¬fiberOracle K x A z (R.witness h) h then 1 else 0) =
      Schedule.lam i := by
  classical
  dsimp only
  let K := J \ futureWitnessColumns R i
  let dates := Ioi i
  let bit (h : dates) : Σ l, A l := ⟨R.witness h, ⟨h,hA h (mem_Ioi.mp h.property)⟩⟩
  let tests := dates.attach.image bit
  have hinj : Function.Injective bit := by
    intro a b hab
    apply Subtype.ext
    exact R.witness.injective (congrArg Sigma.fst hab)
  have hcard : tests.card = k-(i.val+1) := by
    unfold tests dates
    rw [card_image_of_injective _ hinj, card_attach, Fin.card_Ioi]
    omega
  have hEq (z : Finset (Σ l, A l)) :
      (∀ h, i < h → ¬fiberOracle K x A z (R.witness h) h) ↔ Disjoint z tests := by
    rw [disjoint_left]
    constructor
    · intro hz a ha ht
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      have hj := mem_Ioi.mp j.property
      apply hz j hj
      rw [fiberOracle, if_neg (future_not_fixed R i J hj)]
      exact ⟨hA j hj,ha⟩
    · intro hd j hj hhit
      rw [fiberOracle, if_neg (future_not_fixed R i J hj)] at hhit
      obtain ⟨_,hhit⟩ := hhit
      let a : dates := ⟨j,mem_Ioi.mpr hj⟩
      exact hd (by simpa only [bit,a] using hhit)
        (mem_image.mpr ⟨a,mem_attach dates a,rfl⟩)
  have hfn : (fun z : Finset (Σ l, A l) => if ∀ h, i < h → ¬fiberOracle K x A z (R.witness h) h then
      (1:ℚ) else 0) = fun z => if Disjoint z tests then 1 else 0 := by
    funext z
    exact if_congr (hEq z) rfl rfl
  rw [hfn, independentHits_expect_disjoint, hcard, Schedule.lam, Schedule.w]

/-- An actual bulk piece specified with the own witnesses and a rival
description. This condition selects the pieces used to charge missing sales. -/
def RealizesInventoryPiece {k q : ℕ} (R : SalesRecord k q) (i : Fin k)
    (p : RivalPiece k q) (B : Finset (Good k q)) : Prop :=
  ∀ x, x ∈ B ↔ x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x

/-- Missing-sale estimate for any piece based on the record's own columns
and up to two rival paths, including the shared-sale rebate pieces. -/
theorem slot_charge_of_slice_test {k q width : ℕ} (R : SalesRecord k q)
    (hR : R.regularFor width) (i : Fin k) {B : Finset (Good k q)}
    (d : SliceTest i (R.witness i) width) (hOwn : R.witness ∈ d.paths) (hreal : d.realizes B) :
    Schedule.lam i * inventoryMass (B \ R.sold i) ≤
      inventoryMass ((B \ R.sold i) ∩ futureMissGoods R i) +
        (2*(width:ℚ)^2/(k:ℚ)^2 + 2*(1/(k:ℚ)^3)) := by
  classical
  have hk := Nat.zero_lt_of_lt i.isLt
  let ps := d.paths.toFinset
  have hown : R.witness ∈ ps := List.mem_toFinset.mpr hOwn
  have hpaths (r : Path k q) (hr : r ∈ d.paths) : r ∈ ps := List.mem_toFinset.mpr hr
  have hpc : ps.card ≤ width := (List.toFinset_card_le _).trans d.paths_length
  let J := relevantColumns ps
  let K := J \ futureWitnessColumns R i
  let A := fiberLabels K ps
  have hJ : ∀ h, R.witness h ∈ J := mem_relevantColumns hown
  have hJC : J.card ≤ width*k :=
    (relevantColumns_card_le ps).trans (Nat.mul_le_mul_right k hpc)
  have hDep : EventDependsOn J B := by
    intro x y hxy
    have he h : x (R.witness h) = y (R.witness h) := hxy _ (hJ h)
    have hp := d.accepts_congr (X := fun l j => x l = j) (Y := fun l j => y l = j)
      (fun r hr j => by rw [hxy _ (mem_relevantColumns (hpaths r hr) j)])
    rw [hreal x, hreal y, he i, hp]
  have hA (l : Column k q) : (A l).card ≤ width := (fiberLabels_card_le K ps l).trans hpc
  have hsum : ∑ l, (A l).card ≤ k*width :=
    (fiberLabels_card_sum_le K ps).trans (Nat.mul_le_mul_left k hpc)
  have hError : columnError A ≤ (width:ℚ)^2/k := columnError_le hk A hA hsum
  have hFiber (x : Good k q) (hx : x ∈ slice (R.witness i) i) :
      Schedule.lam i * proj K (saleIndicator B) x ≤
        proj K (saleIndicator (B ∩ futureMissGoods R i)) x + 2*(width:ℚ)^2/k := by
    let f (z : Finset (Σ l, A l)) : ℚ :=
      if d.accepts (fiberOracle K x A z) then 1 else 0
    let g (z : Finset (Σ l, A l)) : ℚ :=
      if ∀ h, i < h → ¬fiberOracle K x A z (R.witness h) h then 1 else 0
    let u : ℚ := 1/(k:ℚ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hu' : u ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    let D : Law (Finset (Σ l, A l)) := independentHits u hu hu'
    let C := categoricalColumns hk A
    have hf : Antitone f := by
      apply indicator_antitone
      intro s t hst ht
      exact d.accepts_antitone (fun _ _ => fiberOracle_mono hst) ht
    have hg : Antitone g := by
      apply indicator_antitone
      intro s t hst ht h hh hhit
      exact ht h hh (fiberOracle_mono hst hhit)
    have hgD : D.expect g = Schedule.lam i :=
      fiber_future_independent hk R i J x A
        (fun h hh => mem_fiberLabels hown (future_not_fixed R i J hh))
    have hf01 (z) : f z ∈ Set.Icc 0 1 := indicator_bounds _
    have hg01 (z) : g z ∈ Set.Icc 0 1 := indicator_bounds _
    have hfg01 (z) : f z * g z ∈ Set.Icc 0 1 :=
      ⟨mul_nonneg (hf01 z).1 (hg01 z).1,mul_le_one₀ (hf01 z).2 (hg01 z).1 (hg01 z).2⟩
    have hfApprox : C.expect f - D.expect f ≤ columnError A :=
      (abs_le.mp (categorical_columns_expect_error hk A f hf01)).2
    have hfgApprox : -columnError A ≤ C.expect (fun z => f z * g z) -
        D.expect (fun z => f z * g z) :=
      (abs_le.mp (categorical_columns_expect_error hk A _ hfg01)).1
    have hHarris := harris_hits_antitone hu hu' f g hf hg
    change D.expect f * D.expect g ≤ D.expect _ at hHarris
    rw [hgD, mul_comm] at hHarris
    have hscaled := mul_le_mul_of_nonneg_left hfApprox (Schedule.lam_mem i).1
    have hle := mul_le_of_le_one_left (columnError_nonneg A) (Schedule.lam_mem i).2
    have hEstimate : Schedule.lam i * C.expect f ≤ C.expect (fun z => f z * g z) + 2*(width:ℚ)^2/k := by
      simp only [div_eq_mul_inv] at hError ⊢
      nlinarith only [hError,hscaled,hle,hHarris,hfgApprox]
    have hob (y : Good k q) (r : Path k q) (hr : r ∈ ps) (j : Fin k) :
        fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l))) (r j) j ↔
          splice K x y (r j) = j :=
      fiberOracle_word K x y A (r j) j (mem_fiberLabels hr)
    have hmemB (y : Good k q) :
        d.accepts (fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l)))) ↔
          splice K x y ∈ B := by
      rw [hreal]
      have hKcur : R.witness i ∈ K := current_fixed R i J (hJ i)
      have hval : splice K x y (R.witness i) = i := by
        rw [splice,if_pos hKcur,mem_slice.mp hx]
      simp only [hval, true_and]
      exact d.accepts_congr (fun r hr j => hob y r (hpaths r hr) j)
    have hmemF (y : Good k q) :
        (∀ h, i < h → ¬fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l)))
          (R.witness h) h) ↔ splice K x y ∈ futureMissGoods R i := by
      simp only [futureMissGoods,mem_filter,mem_univ,true_and,hob y R.witness hown]
    have hfEq : C.expect f = proj K (saleIndicator B) x :=
      categorical_expect_fiber hk K x A f _ (fun y => if_congr (hmemB y) rfl rfl)
    have hfgEq : C.expect (fun z => f z*g z) =
        proj K (saleIndicator (B ∩ futureMissGoods R i)) x := by
      apply categorical_expect_fiber hk K x A _ _
      intro y
      dsimp only [f,g]
      rw [if_congr (hmemB y) rfl rfl, if_congr (hmemF y) rfl rfl]
      by_cases hB : splice K x y ∈ B <;>
        by_cases hF : splice K x y ∈ futureMissGoods R i <;> simp [saleIndicator,hB,hF]
    rw [hfEq,hfgEq] at hEstimate
    exact hEstimate
  have hSlice : B ⊆ slice (R.witness i) i := fun x hx => mem_slice.mpr ((hreal x).mp hx).1
  have h := slot_charge_of_fiber_lower_for R hR i B hSlice J hJC hJ hDep
    (δ := 2*(width:ℚ)^2/k) (by positivity) hFiber
  simpa only [div_div, ← pow_two, add_assoc] using h


theorem slot_charge_of_rival_piece {k q : ℕ} (R : RegularRecord k q)
    (B : InventoryPieces R.val) (i : Fin k)
    (hpiece : B.piece i = ∅ ∨ ∃ p, RealizesInventoryPiece R.val i p (B.piece i)) :
    Schedule.lam i * inventoryMass (B.piece i \ R.val.sold i) ≤ inventoryMass (B.chargeAt i) +
      (18/(k:ℚ)^2 + 2*(1/(k:ℚ)^3)) := by
  classical
  have hk := Nat.zero_lt_of_lt i.isLt
  rcases hpiece with h | ⟨p,hreal⟩
  · simp [h, inventoryMass, InventoryPieces.chargeAt]
    positivity
  unfold RealizesInventoryPiece at hreal
  let ps := (R.val.witness :: p.paths).toFinset
  have hown : R.val.witness ∈ ps := by simp [ps]
  have hR (r : Path k q) (hr : r ∈ p.paths) : r ∈ ps := by simp [ps,hr]
  have hpc : ps.card ≤ 3 := by
    calc
      _ ≤ (R.val.witness :: p.paths).length := List.toFinset_card_le _
      _ ≤ 3 := by simpa using Nat.succ_le_succ p.paths_length_le
  let J := relevantColumns ps
  let K := J \ futureWitnessColumns R.val i
  let A := fiberLabels K ps
  have hJ : ∀ h, R.val.witness h ∈ J := mem_relevantColumns hown
  have hJC : J.card ≤ 3*k :=
    (relevantColumns_card_le ps).trans (Nat.mul_le_mul_right k hpc)
  have hDep : EventDependsOn J (B.piece i) := by
    intro x y hxy
    have he h : x (R.val.witness h) = y (R.val.witness h) := hxy _ (hJ h)
    have hp : predecessors R.val.witness i x ↔ predecessors R.val.witness i y := by
      simp only [predecessors,he]
    have hr : p.accepts i x ↔ p.accepts i y := by
      rw [← p.acceptsIn_word, ← p.acceptsIn_word]
      exact p.acceptsIn_congr i fun r hr j => by rw [hxy _ (mem_relevantColumns (hR r hr) j)]
    simp only [hreal,he,hp,hr]
  have hA (l : Column k q) : (A l).card ≤ 3 := (fiberLabels_card_le K ps l).trans hpc
  have hsum : ∑ l, (A l).card ≤ k*3 :=
    (fiberLabels_card_sum_le K ps).trans (Nat.mul_le_mul_left k hpc)
  have hError : columnError A ≤ (9:ℚ)/k := by
    have h := columnError_le hk A hA hsum
    norm_num at h
    exact h
  have hFiber (x : Good k q) (hx : x ∈ slice (R.val.witness i) i) :
      Schedule.lam i * proj K (saleIndicator (B.piece i)) x ≤
        proj K (saleIndicator (B.piece i ∩ futureMissGoods R.val i)) x + (18:ℚ)/k := by
    let f (z : Finset (Σ l, A l)) : ℚ :=
      if (∀ h < i, ¬fiberOracle K x A z (R.val.witness h) h) ∧
        p.acceptsIn i (fiberOracle K x A z) then 1 else 0
    let g (z : Finset (Σ l, A l)) : ℚ :=
      if ∀ h, i < h → ¬fiberOracle K x A z (R.val.witness h) h then 1 else 0
    let u : ℚ := 1/(k:ℚ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hu' : u ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    let D : Law (Finset (Σ l, A l)) := independentHits u hu hu'
    let C := categoricalColumns hk A
    have hf : Antitone f := by
      apply indicator_antitone
      intro s t hst ht
      exact ⟨fun h hh hhit => ht.1 h hh (fiberOracle_mono hst hhit),
        p.acceptsIn_antitone i (fun _ _ => fiberOracle_mono hst) ht.2⟩
    have hg : Antitone g := by
      apply indicator_antitone
      intro s t hst ht h hh hhit
      exact ht h hh (fiberOracle_mono hst hhit)
    have hgD : D.expect g = Schedule.lam i :=
      fiber_future_independent hk R.val i J x A
        (fun h hh => mem_fiberLabels hown (future_not_fixed R.val i J hh))
    have hf01 (z) : f z ∈ Set.Icc 0 1 := indicator_bounds _
    have hg01 (z) : g z ∈ Set.Icc 0 1 := indicator_bounds _
    have hfg01 (z) : f z * g z ∈ Set.Icc 0 1 :=
      ⟨mul_nonneg (hf01 z).1 (hg01 z).1,mul_le_one₀ (hf01 z).2 (hg01 z).1 (hg01 z).2⟩
    have hfApprox : C.expect f - D.expect f ≤ columnError A :=
      (abs_le.mp (categorical_columns_expect_error hk A f hf01)).2
    have hfgApprox : -columnError A ≤ C.expect (fun z => f z * g z) -
        D.expect (fun z => f z * g z) :=
      (abs_le.mp (categorical_columns_expect_error hk A _ hfg01)).1
    have hHarris := harris_hits_antitone hu hu' f g hf hg
    change D.expect f * D.expect g ≤ D.expect _ at hHarris
    rw [hgD, mul_comm] at hHarris
    have hscaled := mul_le_mul_of_nonneg_left hfApprox (Schedule.lam_mem i).1
    have hle := mul_le_of_le_one_left (columnError_nonneg A) (Schedule.lam_mem i).2
    have hEstimate : Schedule.lam i * C.expect f ≤ C.expect (fun z => f z * g z) + (18:ℚ)/k := by
      simp only [div_eq_mul_inv] at hError ⊢
      nlinarith only [hError,hscaled,hle,hHarris,hfgApprox]
    have hob (y : Good k q) (r : Path k q) (hr : r ∈ ps) (j : Fin k) :
        fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l))) (r j) j ↔
          splice K x y (r j) = j :=
      fiberOracle_word K x y A (r j) j (mem_fiberLabels hr)
    have hmemB (y : Good k q) :
        ((∀ h < i, ¬fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l)))
            (R.val.witness h) h) ∧
          p.acceptsIn i (fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l))))) ↔
            splice K x y ∈ B.piece i := by
      rw [hreal]
      have hKcur : R.val.witness i ∈ K := current_fixed R.val i J (hJ i)
      have hval : splice K x y (R.val.witness i) = i := by
        rw [splice,if_pos hKcur,mem_slice.mp hx]
      simp only [hval,true_and,predecessors,hob y R.val.witness hown]
      exact and_congr_right fun _ =>
        (p.acceptsIn_congr i (fun r hr j => hob y r (hR r hr) j)).trans (p.acceptsIn_word i _)
    have hmemF (y : Good k q) :
        (∀ h, i < h → ¬fiberOracle K x A (sigmaHitsEquiv (fun l => observedHits (A l) (y l)))
          (R.val.witness h) h) ↔ splice K x y ∈ futureMissGoods R.val i := by
      simp only [futureMissGoods,mem_filter,mem_univ,true_and,hob y R.val.witness hown]
    have hfEq : C.expect f = proj K (saleIndicator (B.piece i)) x :=
      categorical_expect_fiber hk K x A f _ (fun y => if_congr (hmemB y) rfl rfl)
    have hfgEq : C.expect (fun z => f z*g z) =
        proj K (saleIndicator (B.piece i ∩ futureMissGoods R.val i)) x := by
      apply categorical_expect_fiber hk K x A _ _
      intro y
      dsimp only [f,g]
      rw [if_congr (hmemB y) rfl rfl, if_congr (hmemF y) rfl rfl]
      by_cases hB : splice K x y ∈ B.piece i <;>
        by_cases hF : splice K x y ∈ futureMissGoods R.val i <;> simp [saleIndicator,hB,hF]
    rw [hfEq,hfgEq] at hEstimate
    exact hEstimate
  have h := slot_charge_of_fiber_lower R B i J hJC hJ hDep (δ := (18:ℚ)/k)
    (by positivity) hFiber
  simpa only [div_div, ← pow_two, add_assoc] using h


/-- Select the bulk piece specified by each admissible rival description.
A missing description selects the empty piece. -/
def InventoryPieces.ofRivals {k q : ℕ} (R : SalesRecord k q)
    (ps : Fin k → Option (RivalPiece k q))
    (hp : ∀ i p, ps i = some p → p.admissible i (R.witness i)) : InventoryPieces R := by
  classical
  let B (i : Fin k) : Finset (Good k q) :=
    match ps i with
    | none => ∅
    | some p => univ.filter fun x =>
        x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x
  refine ⟨B,?_,?_⟩
  · intro i
    cases h : ps i with
    | none => exact Or.inl (by simp [B,h])
    | some p =>
      exact Or.inr ⟨R.witness,p,rfl,hp i p h,fun _ => by simp [B,h]⟩
  · intro i x hx
    cases h : ps i with
    | none => simp [B,h] at hx
    | some p =>
      have hh : x (R.witness i) = i ∧ predecessors R.witness i x ∧ p.accepts i x := by
        simpa [B,h] using hx
      exact hh.2.1

theorem InventoryPieces.ofRivals_spec {k q : ℕ} (R : SalesRecord k q)
    (ps : Fin k → Option (RivalPiece k q))
    (hp : ∀ i p, ps i = some p → p.admissible i (R.witness i)) (i : Fin k) :
    (InventoryPieces.ofRivals R ps hp).piece i = ∅ ∨
      ∃ p, RealizesInventoryPiece R i p ((InventoryPieces.ofRivals R ps hp).piece i) := by
  classical
  cases h : ps i with
  | none => exact Or.inl (by simp [InventoryPieces.ofRivals,h])
  | some p => exact Or.inr ⟨p,fun _ => by simp [InventoryPieces.ofRivals,h]⟩

/-- Charged cover bound with an explicit uniform finite-size error. The
selected pieces may include the coincident and asynchronous rebate pieces. -/
theorem full_inventory_price_ge_rival_budget {ι : Type} {k q : ℕ}
    (hk : 1 < k) (J : Finset ι) (R : ι → RegularRecord k q)
    (B : ∀ j, InventoryPieces (R j).val)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover))
    (hpieces : ∀ j ∈ J, ∀ i, (B j).piece i = ∅ ∨
      ∃ p, RealizesInventoryPiece (R j).val i p ((B j).piece i)) :
    (J.card : ℚ) * (Schedule.opening k - Schedule.c k) +
        inventoryMass (allHitGoods J (fun j => (R j).val)) +
        (∑ j ∈ J, ∑ i, effectiveInventoryRebate i ((R j).val.witness i) ((B j).piece i) / (k : ℚ)) -
        (J.card : ℚ) * (18/(k:ℚ) + 2/(k:ℚ)^2) -
        inventoryMass (allHitReturned J (fun j => (R j).val) B) ≤
      ∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  let ε : ℚ := 18/(k:ℚ)^2 + 2*(1/(k:ℚ)^3)
  have h := full_inventory_price_ge_charged_budget hk J R B (fun _ _ => ε) hcover
    (fun j hj i => slot_charge_of_rival_piece (R j) (B j) i (hpieces j hj i))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hkq : (k:ℚ) ≠ 0 := by positivity
  have he : (k:ℚ)*ε = 18/(k:ℚ) + 2/(k:ℚ)^2 := by
    dsimp [ε]
    field_simp
  rwa [he] at h

end
end SubadditiveProphet.Construction
