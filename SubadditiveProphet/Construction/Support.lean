import SubadditiveProphet.Projection

namespace SubadditiveProphet.Construction
open Finset CommonPartition Projection
open scoped BigOperators
noncomputable section

def saleIndicator {α : Type} [DecidableEq α] (S : Finset α) (x : α) : ℚ :=
  if x ∈ S then 1 else 0

theorem saleIndicator_sum {α : Type} [DecidableEq α] [Fintype α] (S : Finset α) :
    (∑ x, saleIndicator S x) = S.card := by simp [saleIndicator, sum_ite_mem]

theorem projected_indicator {k q : ℕ} [NeZero k] (J : Finset (Column k q))
    (T : Finset (Good k q)) (x : Good k q) :
    proj J (saleIndicator T) x = projectIndicator J T x := by
  classical
  let fiber := univ.filter fun z : Good k q => ∀ i ∈ J, z i = x i
  have hf (y : Good k q) : y ∈ fiber ↔ ∀ i ∈ J, y i=x i := by simp [fiber]
  have hP (y) (h : y ∈ fiber) : proj J (saleIndicator T) y = proj J (saleIndicator T) x := by
    have he (z : Good k q) : splice J y z = splice J x z := by
      funext i; by_cases hi : i ∈ J <;> simp [splice,hi,(hf y).mp h]
    simp only [proj,he]
  have hF : proj J (saleIndicator fiber) = saleIndicator fiber := by
    funext y
    have he (z : Good k q) : splice J y z ∈ fiber ↔ y ∈ fiber := by
      simp only [hf]
      exact forall_congr' fun i => forall_congr' fun hi => by simp [splice,hi]
    simp only [proj,saleIndicator,he,Fintype.expect_const]
  have h := self_adjoint J (saleIndicator fiber) (saleIndicator T)
  rw [hF] at h
  have lhs (y : Good k q) :
      saleIndicator fiber y*saleIndicator T y = saleIndicator (fiber ∩ T) y := by
    by_cases h₁ : y ∈ fiber <;> by_cases h₂ : y ∈ T <;> simp [saleIndicator,h₁,h₂]
  have rhs (y : Good k q) : saleIndicator fiber y*proj J (saleIndicator T) y =
      saleIndicator fiber y*proj J (saleIndicator T) x := by
    by_cases hy : y ∈ fiber
    · rw [hP y hy]
    · simp [saleIndicator,hy]
  simp only [pairing,Fintype.expect_eq_sum_div_card,lhs,rhs,← sum_mul,saleIndicator_sum] at h
  have hn : (Fintype.card (Good k q) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (fiber.card : ℚ) ≠ 0 := by
    exact_mod_cast (card_ne_zero.mpr ⟨x,(hf _).mpr (fun _ _ => rfl)⟩)
  change _ = ((fiber ∩ T).card : ℚ)/fiber.card
  apply (eq_div_iff hm).mpr
  have he := (div_left_inj' hn).mp h
  linarith only [he,mul_comm (fiber.card:ℚ) (proj J (saleIndicator T) x)]

/-- A sale set has at most 3 k⁷ protected columns. Removing any collection
of other columns preserves all queries of size at most 3k to the required
squared error. -/
theorem sale_support {k q : ℕ} [NeZero k] (sold : Finset (Good k q)) :
    ∃ S : Finset (Column k q), S.card ≤ 3*k^7 ∧
      ∀ J D : Finset (Column k q), J.card ≤ 3*k → Disjoint S D →
        (∑ x : Good k q, (projectIndicator J sold x-projectIndicator (J \ D) sold x)^2) /
          Fintype.card (Good k q) ≤ (1/(k:ℚ)^3)^2 := by
  have hk : (0:ℚ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  have henergy : energy (saleIndicator sold) ≤ 1 := by
    change (𝔼 x, saleIndicator sold x * saleIndicator sold x) ≤ 1
    rw [←Fintype.expect_const (ι := Good k q) (1:ℚ)]
    apply expect_le_expect
    intro x _
    by_cases h : x ∈ sold <;> simp [saleIndicator,h]
  obtain ⟨S,hs,hS⟩ := small_support _ henergy (1/(3*(k:ℚ)^7)) (by positivity)
  have hn : (0:ℚ) < 3*(k:ℚ)^7 := by positivity
  refine ⟨S,?_,?_⟩
  · rw [mul_one_div, div_le_iff₀ hn,one_mul] at hs
    exact_mod_cast hs
  · intro J D hj hd
    have hh := hS J D hd
    simp only [energy,pairing,Fintype.expect_eq_sum_div_card,projected_indicator,← sq] at hh
    apply hh.trans
    calc
      _ ≤ (3*(k:ℚ))*(1/(3*(k:ℚ)^7)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _ = _ := by field_simp

end
end SubadditiveProphet.Construction
