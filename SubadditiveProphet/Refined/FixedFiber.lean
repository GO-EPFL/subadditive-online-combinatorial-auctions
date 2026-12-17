import SubadditiveProphet.Construction.InventoryProjection

namespace SubadditiveProphet.Refined
open Finset CommonPartition Projection
open Construction (inventoryMass saleIndicator)
noncomputable section
variable {k q : ℕ}

def fixedFiber (K : Finset (Column k q)) (x : Good k q) : Finset (Good k q) :=
  univ.filter fun y => ∀ c ∈ K, y c = x c

theorem mem_fixedFiber {K : Finset (Column k q)} {x y : Good k q} :
    y ∈ fixedFiber K x ↔ ∀ c ∈ K, y c = x c := by simp [fixedFiber]

private def fiberEquiv (K : Finset (Column k q)) (x : Good k q) :
    fixedFiber K x ≃ ({c : Column k q // c ∉ K} → Fin k) where
  toFun y c := y.val c
  invFun f := ⟨fun c => if h : c ∈ K then x c else f ⟨c,h⟩,
    mem_fixedFiber.mpr (fun c hc => dif_pos hc)⟩
  left_inv y := by
    apply Subtype.ext
    funext c
    change (if h : c ∈ K then x c else y.val c) = y.val c
    by_cases hc : c ∈ K
    · rw [dif_pos hc, (mem_fixedFiber.mp y.property) c hc]
    · simp only [dif_neg hc]
  right_inv f := by
    funext c
    simp only [dif_neg c.property]

theorem fixedFiber_mass (hk : 0 < k) (K : Finset (Column k q)) (x : Good k q) :
    inventoryMass (fixedFiber K x) = (1/(k:ℚ))^K.card := by
  classical
  let C := (univ : Finset (Column k q)) \ K
  have hC : C.card+K.card = Fintype.card (Column k q) :=
    (card_sdiff_add_card_eq_card (subset_univ K)).trans card_univ
  have hcard : (fixedFiber K x).card = k^C.card := by
    rw [← Fintype.card_coe, Fintype.card_congr (fiberEquiv K x), Fintype.card_fun, Fintype.card_fin]
    have h := Fintype.card_congr (Equiv.subtypeEquivRight (fun c : Column k q =>
      (show c ∉ K ↔ c ∈ C by simp [C])))
    rw [h,Fintype.card_coe]
  unfold inventoryMass
  rw [hcard,Fintype.card_fun,Fintype.card_fin,← hC,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow,one_pow]
  have hkQ : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hkQ]

theorem inventoryMass_eq_fiber_expect (hk : 0 < k) (K : Finset (Column k q))
    (x : Good k q) {A : Finset (Good k q)} (hA : A ⊆ fixedFiber K x) :
    inventoryMass A = (1/(k:ℚ))^K.card * proj K (saleIndicator A) x := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let g := saleIndicator (fixedFiber K x)
  let f := saleIndicator A
  have hg : proj K g = g := Construction.proj_indicator_fixed (fun y z hyz => by
    simp only [mem_fixedFiber]
    exact forall_congr' (fun c => imp_congr_right (fun hc => by rw [hyz c hc])))
  have hEq (y : Good k q) : proj K f y * g y = proj K f x*g y := by
    by_cases hy : y ∈ fixedFiber K x
    · have hSplice (z : Good k q) : splice K y z = splice K x z := by
        funext c
        by_cases hc : c ∈ K
        · simpa only [splice,if_pos hc] using (mem_fixedFiber.mp hy) c hc
        · simp only [splice,if_neg hc]
      simp only [proj,hSplice]
    · simp [g,saleIndicator,hy]
  have hPair : pairing f g = inventoryMass A := by
    have hInt (y : Good k q) : f y*g y = f y := by
      by_cases hy : y ∈ A
      · simp [f,g,saleIndicator,hy,hA hy]
      · simp [f,g,saleIndicator,hy]
    simp only [pairing,hInt,Fintype.expect_eq_sum_div_card,f,Construction.saleIndicator_sum,inventoryMass]
  rw [← hPair,← hg,← self_adjoint,pairing]
  simp_rw [hEq]
  rw [Fintype.expect_eq_sum_div_card, ← mul_sum]
  change proj K f x*(∑ y : Good k q, saleIndicator (fixedFiber K x) y)/Fintype.card (Good k q) = _
  rw [Construction.saleIndicator_sum,mul_div_assoc]
  change proj K f x*inventoryMass (fixedFiber K x) = _
  rw [fixedFiber_mass hk]
  exact mul_comm ..

end
end SubadditiveProphet.Refined
