import SubadditiveProphet.Construction.InventoryCharges
import SubadditiveProphet.Construction.Support

namespace SubadditiveProphet.Construction
open Finset CommonPartition Projection
open scoped BigOperators
noncomputable section

/-- An event depends on a set of columns when every fiber has constant membership. -/
def EventDependsOn {ι β : Type} (J : Finset ι) (E : Finset (ι → β)) : Prop :=
  ∀ x y, (∀ col ∈ J, x col = y col) → (x ∈ E ↔ y ∈ E)

theorem EventDependsOn.inter {ι β : Type} [DecidableEq (ι → β)] {J : Finset ι}
    {A B : Finset (ι → β)} (hA : EventDependsOn J A) (hB : EventDependsOn J B) :
    EventDependsOn J (A ∩ B) := by
  intro x y h
  simpa only [mem_inter] using and_congr (hA x y h) (hB x y h)

theorem EventDependsOn.mono {ι β : Type} {J K : Finset ι} {A : Finset (ι → β)}
    (h : EventDependsOn J A) (hJK : J ⊆ K) : EventDependsOn K A :=
  fun x y hxy => h x y (fun c hc => hxy c (hJK hc))

theorem proj_indicator_fixed {ι β : Type} [DecidableEq ι] [Fintype ι] [Fintype β] [Nonempty β]
    [DecidableEq (ι → β)] {J : Finset ι} {E : Finset (ι → β)} (hE : EventDependsOn J E) :
    proj J (saleIndicator E) = saleIndicator E := by
  funext x
  have h (y : ι → β) : splice J x y ∈ E ↔ x ∈ E :=
    hE (splice J x y) x (fun col hcol => by simp [splice,hcol])
  simp only [proj,saleIndicator,h,Fintype.expect_const]

theorem slice_dependsOn {k q : ℕ} {J : Finset (Column k q)} {col : Column k q}
    (hcol : col ∈ J) (i : Fin k) : EventDependsOn J (slice col i) := by
  intro x y h
  simp only [mem_slice,h col hcol]

/-- Columns used by the own record after a given date. -/
def futureWitnessColumns {k q : ℕ} (R : SalesRecord k q) (i : Fin k) : Finset (Column k q) :=
  (univ.filter fun h => i < h).image R.witness

/-- The event of missing every test of the own record after the current date. -/
def futureMissGoods {k q : ℕ} (R : SalesRecord k q) (i : Fin k) : Finset (Good k q) :=
  univ.filter fun x => ∀ h, i < h → x (R.witness h) ≠ h

theorem futureMiss_dependsOn {k q : ℕ} (R : SalesRecord k q) (i : Fin k)
    {J : Finset (Column k q)} (hJ : ∀ h, i < h → R.witness h ∈ J) :
    EventDependsOn J (futureMissGoods R i) := by
  intro x y hxy
  simp only [futureMissGoods,mem_filter,mem_univ,true_and]
  exact forall_congr' fun j => imp_congr_right fun hj => by rw [hxy _ (hJ j hj)]

private theorem indicator_inter {α : Type} [DecidableEq α] (A B : Finset α) (x : α) :
    saleIndicator A x * saleIndicator B x = saleIndicator (A ∩ B) x := by
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [saleIndicator,hA,hB]

private theorem indicator_sdiff {α : Type} [DecidableEq α] {A B : Finset α}
    (hBA : B ⊆ A) (x : α) : saleIndicator (A \ B) x = saleIndicator A x - saleIndicator B x := by
  by_cases hB : x ∈ B
  · simp [saleIndicator,hB,hBA hB]
  · simp [saleIndicator,hB]

private theorem pairing_proj_indicator {k q : ℕ} [NeZero k] (J : Finset (Column k q))
    (A E : Finset (Good k q)) (hE : EventDependsOn J E) :
    pairing (proj J (saleIndicator A)) (saleIndicator E) = inventoryMass (A ∩ E) := by
  rw [self_adjoint, proj_indicator_fixed hE]
  simp only [pairing,indicator_inter,Fintype.expect_eq_sum_div_card,saleIndicator_sum,inventoryMass]

private theorem indicator_energy_le_one {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β]
    [DecidableEq ι] [DecidableEq (ι → β)] (E : Finset (ι → β)) : energy (saleIndicator E) ≤ 1 := by
  unfold energy pairing
  rw [← Fintype.expect_const (ι := (ι → β)) (1 : ℚ)]
  apply expect_le_expect
  intro x _
  by_cases hx : x ∈ E <;> simp [saleIndicator,hx]

private theorem abs_pairing_sub_indicator_le {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β]
    [DecidableEq ι] [DecidableEq (ι → β)] (f g : (ι → β) → ℚ) (E : Finset (ι → β)) {e : ℚ} (he : 0 ≤ e)
    (hgap : energy (fun x => f x - g x) ≤ e^2) :
    |pairing f (saleIndicator E) - pairing g (saleIndicator E)| ≤ e := by
  have hc := expect_mul_sq_le_sq_mul_sq (univ : Finset (ι → β))
    (fun x => f x-g x) (saleIndicator E)
  have hpair : (𝔼 x, (f x-g x) * saleIndicator E x) =
      pairing f (saleIndicator E) - pairing g (saleIndicator E) := by
    simp only [pairing,sub_mul,expect_sub_distrib]
  rw [hpair] at hc
  simp only [pow_two] at hc
  change _ ≤ energy (fun x => f x-g x) * energy (saleIndicator E) at hc
  have henergy := energy_nonneg (fun x => f x-g x)
  have hE := indicator_energy_le_one E
  have hM := mul_le_mul_of_nonneg_left hE henergy
  apply abs_le_of_sq_le_sq _ he
  nlinarith only [hc,hM,hgap]

/-- For a regular record, the fiber estimate for the two test events implies
a missing-sale estimate on the actual unsold goods. The two projection errors
are bounded in the whole inventory, while the fiber error is paid on the
current slice of mass one over the number of stages. -/
theorem slot_charge_of_fiber_lower_for {k q width : ℕ} (R : SalesRecord k q)
    (hR : R.regularFor width) (i : Fin k) (B : Finset (Good k q)) (hSlice : B ⊆ slice (R.witness i) i)
    (J : Finset (Column k q)) (hsize : J.card ≤ width*k)
    (hJ : ∀ h, R.witness h ∈ J) (hB : EventDependsOn J B) {δ : ℚ}
    (hδ : 0 ≤ δ)
    (hFiber :
      let K := J \ futureWitnessColumns R i
      ∀ x ∈ slice (R.witness i) i,
        Schedule.lam i * proj K (saleIndicator B) x ≤
          proj K (saleIndicator (B ∩ futureMissGoods R i)) x + δ) :
    Schedule.lam i * inventoryMass (B \ R.sold i) ≤
      inventoryMass ((B \ R.sold i) ∩ futureMissGoods R i) + δ/(k:ℚ) + 2*(1/(k:ℚ)^3) := by
  classical
  have hk := Nat.zero_lt_of_lt i.isLt
  letI : NeZero k := ⟨hk.ne'⟩
  let K := J \ futureWitnessColumns R i
  let S := slice (R.witness i) i
  let U := S \ R.sold i
  let H := B ∩ futureMissGoods R i
  let f := proj J (saleIndicator U)
  let g := proj K (saleIndicator U)
  let e : ℚ := 1/(k:ℚ)^3
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hcur : R.witness i ∈ K := by
    apply mem_sdiff.mpr ⟨hJ i,?_⟩
    intro h
    obtain ⟨l,hl,hlw⟩ := mem_image.mp h
    exact ((mem_filter.mp hl).2.ne) (R.witness.injective hlw).symm
  have hS : EventDependsOn K S := slice_dependsOn hcur i
  have hSJ : EventDependsOn J S := slice_dependsOn (hJ i) i
  have hHJ : EventDependsOn J H := hB.inter (futureMiss_dependsOn R i fun h _ => hJ h)
  have hsub (D : Finset (Column k q)) (hSD : EventDependsOn D S) (x : Good k q) :
      proj D (saleIndicator U) x =
        saleIndicator S x - proj D (saleIndicator (R.sold i)) x := by
    have heq (y : Good k q) :
      saleIndicator U y = saleIndicator S y - saleIndicator (R.sold i) y :=
        indicator_sdiff (R.inSlice i) y
    have hD := congrFun (proj_indicator_fixed hSD) x
    rw [← hD]
    simp only [proj,heq,expect_sub_distrib]
  have hgapEq (x : Good k q) : f x - g x =
      -(proj J (saleIndicator (R.sold i)) x - proj K (saleIndicator (R.sold i)) x) := by
    change proj J (saleIndicator U) x - proj K (saleIndicator U) x = _
    rw [hsub J hSJ x,hsub K hS x]
    ring
  have hgap : energy (fun x => f x-g x) ≤ e^2 := by
    have h := hR J hsize hJ i
    change (∑ x, (projectIndicator J (R.sold i) x - projectIndicator K (R.sold i) x)^2) /
      Fintype.card (Good k q) ≤ e^2 at h
    simpa only [energy,pairing,← sq,hgapEq,neg_sq,projected_indicator,Fintype.expect_eq_sum_div_card] using h
  have hObsB : pairing f (saleIndicator B) = inventoryMass (B \ R.sold i) := by
    have heq : U ∩ B = B \ R.sold i := by
      ext x
      simp only [U,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hSlice h.1,h.2⟩,h.1⟩⟩
    exact (pairing_proj_indicator J U B hB).trans (congrArg inventoryMass heq)
  have hObsH : pairing f (saleIndicator H) = inventoryMass ((B \ R.sold i) ∩ futureMissGoods R i) := by
    have heq : U ∩ H = (B \ R.sold i) ∩ futureMissGoods R i := by
      ext x
      simp only [U,H,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩,fun h => ⟨⟨hSlice h.1.1,h.1.2⟩,h.1.1,h.2⟩⟩
    exact (pairing_proj_indicator J U H hHJ).trans (congrArg inventoryMass heq)
  have hErrB := abs_le.mp (abs_pairing_sub_indicator_le f g B he hgap)
  have hErrH := abs_le.mp (abs_pairing_sub_indicator_le f g H he hgap)
  have hgNonneg (x : Good k q) : 0 ≤ g x := by
    apply expect_nonneg
    intro y _
    simp [saleIndicator,apply_ite]
  have hgBound (x : Good k q) : g x ≤ saleIndicator S x := by
    change proj K (saleIndicator U) x ≤ _
    rw [← congrFun (proj_indicator_fixed hS) x]
    apply expect_le_expect
    intro y _
    by_cases hy : splice K x y ∈ U
    · have hys : splice K x y ∈ S := (mem_sdiff.mp hy).1
      simp [saleIndicator,hy,hys]
    · simp [saleIndicator,hy]; positivity
  have hgSupport (x : Good k q) (hx : x ∉ S) : g x = 0 := by
    apply le_antisymm _ (hgNonneg x)
    simpa [saleIndicator,hx] using hgBound x
  have hgMean : (𝔼 x, g x) ≤ 1/(k:ℚ) := by
    have h := expect_le_expect (s := (univ : Finset (Good k q))) fun x _ => hgBound x
    have hh : (𝔼 x : Good k q, saleIndicator S x) = 1/(k:ℚ) := by
      rw [Fintype.expect_eq_sum_div_card,saleIndicator_sum]
      exact slice_inventoryMass i (R.witness i)
    rw [hh] at h
    exact h
  have hgFixed : proj K g = g := by
    change proj K (proj K (saleIndicator U)) = _
    rw [proj_comp,inter_self]
  have hcond : Schedule.lam i * pairing g (saleIndicator B) ≤
      pairing g (saleIndicator H) + δ/(k:ℚ) := by
    have hproj (E : Finset (Good k q)) :
        pairing g (saleIndicator E) = pairing g (proj K (saleIndicator E)) := by
      calc
        _ = pairing (proj K g) (saleIndicator E) := by rw [hgFixed]
        _ = _ := self_adjoint K g (saleIndicator E)
    rw [hproj B, hproj H]
    have hp : Schedule.lam i * pairing g (proj K (saleIndicator B)) ≤
        pairing g (proj K (saleIndicator H)) + δ*(𝔼 x, g x) := by
      simp only [pairing,mul_expect,← expect_add_distrib]
      apply expect_le_expect
      intro x _
      by_cases hx : x ∈ S
      · have h := mul_le_mul_of_nonneg_left (hFiber x hx) (hgNonneg x)
        linarith only [h]
      · simp [hgSupport x hx]
    have hmean := mul_le_mul_of_nonneg_left hgMean hδ
    apply hp.trans
    rw [div_eq_mul_inv]
    exact add_le_add le_rfl (by simpa only [one_div] using hmean)
  have hErrB' : pairing f (saleIndicator B) ≤ pairing g (saleIndicator B) + e := by
    linarith only [hErrB.2]
  have hLamErr := mul_le_mul_of_nonneg_left hErrB' (Schedule.lam_mem i).1
  have hLamE := mul_le_mul_of_nonneg_right (Schedule.lam_mem i).2 he
  rw [← hObsB, ← hObsH]
  change _ ≤ pairing f (saleIndicator H) + δ/(k:ℚ) + 2*e
  calc
    _ ≤ Schedule.lam i * (pairing g (saleIndicator B) + e) := hLamErr
    _ = Schedule.lam i * pairing g (saleIndicator B) + Schedule.lam i * e := by ring
    _ ≤ (pairing g (saleIndicator H) + δ/(k:ℚ)) + e :=
      add_le_add hcond (by simpa only [one_mul] using hLamE)
    _ ≤ _ := by linarith only [hErrH.1]


theorem slot_charge_of_fiber_lower {k q : ℕ} (R : RegularRecord k q)
    (B : InventoryPieces R.val) (i : Fin k) (J : Finset (Column k q)) (hsize : J.card ≤ 3*k)
    (hJ : ∀ h, R.val.witness h ∈ J) (hB : EventDependsOn J (B.piece i)) {δ : ℚ}
    (hδ : 0 ≤ δ)
    (hFiber :
      let K := J \ futureWitnessColumns R.val i
      ∀ x ∈ slice (R.val.witness i) i,
        Schedule.lam i * proj K (saleIndicator (B.piece i)) x ≤
          proj K (saleIndicator (B.piece i ∩ futureMissGoods R.val i)) x + δ) :
    Schedule.lam i * inventoryMass (B.piece i \ R.val.sold i) ≤
      inventoryMass (B.chargeAt i) + δ/(k:ℚ) + 2*(1/(k:ℚ)^3) := by
  have he : (B.piece i \ R.val.sold i) ∩ futureMissGoods R.val i = B.chargeAt i := by
    ext x
    simp only [mem_inter, futureMissGoods, InventoryPieces.chargeAt, mem_filter, mem_univ, true_and]
  rw [← he]
  exact slot_charge_of_fiber_lower_for R.val R.property i (B.piece i) (B.inSlice i) J hsize hJ hB hδ hFiber

end
end SubadditiveProphet.Construction
