import SubadditiveProphet.Refined.ComplementaryRates

namespace SubadditiveProphet.Refined
open Finset

theorem sum_pair_le_rows {α β : Type} [Fintype α] [Fintype β]
    (A : Finset (α × β)) (I : α → Finset β) {f : α → β → ℝ}
    (hA : ∀ p ∈ A, p.2 ∈ I p.1) (hn : ∀ i t, 0 ≤ f i t) :
    (∑ p ∈ A, f p.1 p.2) ≤ ∑ i : α, ∑ t ∈ I i, f i t := by
  classical
  let S := (univ : Finset α).sigma I
  let e : (Σ _ : α, β) ↪ α × β := (Equiv.sigmaEquivProd α β).toEmbedding
  have hSub : A ⊆ S.map e := by
    intro p hp
    exact mem_map.mpr ⟨⟨p.1,p.2⟩,mem_sigma.mpr ⟨mem_univ _,hA p hp⟩,rfl⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p : α × β => f p.1 p.2) hSub (fun p _ _ => hn p.1 p.2)
  rw [sum_map,sum_sigma] at h
  exact h

theorem sum_pair_le_columns {α β : Type} [Fintype α] [Fintype β]
    (A : Finset (α × β)) (I : β → Finset α) {f : α → β → ℝ}
    (hA : ∀ p ∈ A, p.1 ∈ I p.2) (hn : ∀ i t, 0 ≤ f i t) :
    (∑ p ∈ A, f p.1 p.2) ≤ ∑ t : β, ∑ i ∈ I t, f i t := by
  let e := (Equiv.prodComm α β).toEmbedding
  have h := sum_pair_le_rows (A.map e) I (f := fun t i => f i t) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact hA q hq) (fun t i => hn i t)
  rw [sum_map] at h
  exact h

/-- The two one-coordinate deficits are charged separately before the
joint-credit probabilities are added over the allowed pairs. -/
theorem sum_joint_credit_paid {α : Type} [Fintype α]
    (A : Finset (α × α)) (I J : α → Finset α)
    (ha : ∀ p ∈ A, p.2 ∈ I p.1) (hb : ∀ p ∈ A, p.1 ∈ J p.2)
    (w : α → ℝ) (f g : α → α → ℝ) (C D : α → ℝ)
    (hF : ∀ i t, 0 ≤ f i t) (hG : ∀ i t, 0 ≤ g i t)
    (hC : ∀ i, ∑ t ∈ I i, f i t ≤ C i) (hD : ∀ t, ∑ i ∈ J t, g i t ≤ D t) :
    (∑ p ∈ A, w p.1*w p.2) ≤
      (∑ p ∈ A, (w p.1*w p.2-f p.1 p.2-g p.1 p.2)) + (∑ i, C i) + ∑ t, D t := by
  have h₀ := (sum_pair_le_rows A I ha hF).trans (sum_le_sum (fun i _ => hC i))
  have h₁ := (sum_pair_le_columns A J hb hG).trans (sum_le_sum (fun t _ => hD t))
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [h₀,h₁]

/-- Total gain pays the pair credit, including the portion assigned to
wholly unsold goods. -/
theorem pair_credit_le_total_gain {b gain credit joint sales unused allowances rowErr priceErr : ℝ}
    (hb : 0 ≤ b ∧ b ≤ 1) (hu : 0 ≤ unused)
    (hJoint : joint ≤ sales+unused)
    (hRows : credit ≤ joint+allowances+rowErr)
    (hPrice : b*(sales+allowances) ≤ gain+priceErr) :
    b*credit ≤ gain+unused+b*rowErr+priceErr := by
  have h₁ := mul_le_mul_of_nonneg_left hJoint hb.1
  have h₂ := mul_le_mul_of_nonneg_left hRows hb.1
  have h₃ := mul_le_of_le_one_left hu hb.2
  nlinarith only [h₁,h₂,h₃,hPrice]

theorem pair_weight_bound {α : Type} [Fintype α] (A : Finset (α × α)) (I J : α → Finset α)
    (ha : ∀ p ∈ A, p.2 ∈ I p.1) (hb : ∀ p ∈ A, p.1 ∈ J p.2)
    (weight : α → ℝ) (mass : α × α → ℝ) (f g : α → α → ℝ) (X Y : α → ℝ) (err : ℝ)
    (hf : ∀ i t, 0 ≤ f i t) (hg : ∀ i t, 0 ≤ g i t)
    (hX : ∀ i, ∑ t ∈ I i, f i t ≤ X i) (hY : ∀ t, ∑ i ∈ J t, g i t ≤ Y t)
    (hMass : ∀ p ∈ A, weight p.1*weight p.2-f p.1 p.2-g p.1 p.2 ≤ mass p+err) :
    (∑ p ∈ A, weight p.1*weight p.2) ≤ (∑ p ∈ A, mass p)+(∑ i, X i)+(∑ t, Y t)+A.card*err := by
  have h₁ := sum_joint_credit_paid A I J ha hb weight f g X Y hf hg hX hY
  have h₂ := sum_le_sum hMass
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₂
  linarith only [h₁,h₂]

end SubadditiveProphet.Refined
