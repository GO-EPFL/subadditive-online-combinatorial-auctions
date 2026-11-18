import SubadditiveProphet.Records
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Finite coordinate projections and a simultaneous low-degree approximation.
Maximizing projection energy minus a charge per coordinate gives a small
set of coordinates that works for every query of bounded size. -/
namespace SubadditiveProphet.Projection
open Finset
open scoped BigOperators
noncomputable section
variable {ι β : Type} [DecidableEq ι] [Fintype ι] [Fintype β]

abbrev Word (ι β : Type) := ι → β

def splice (S : Finset ι) (x y : Word ι β) : Word ι β :=
  fun i => if i ∈ S then x i else y i

def proj (S : Finset ι) (f : Word ι β → ℚ) (x : Word ι β) : ℚ :=
  𝔼 y, f (splice S x y)

private def switch (S : Finset ι) : (Word ι β × Word ι β) ≃ (Word ι β × Word ι β) where
  toFun p := (splice S p.1 p.2, splice S p.2 p.1)
  invFun p := (splice S p.1 p.2, splice S p.2 p.1)
  left_inv p := by ext i <;> by_cases h : i ∈ S <;> simp [splice,h]
  right_inv p := by ext i <;> by_cases h : i ∈ S <;> simp [splice,h]

private theorem switched (S : Finset ι) (F : Word ι β → Word ι β → ℚ) :
    (𝔼 x, 𝔼 y, F (splice S x y) (splice S y x)) = 𝔼 x, 𝔼 y, F x y := by
  rw [← expect_product', ← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (switch S) _ _ fun _ => rfl

variable [Nonempty β]

theorem proj_comp (J K : Finset ι) (f : Word ι β → ℚ) :
    proj J (proj K f) = proj (J ∩ K) f := by
  funext x
  have h (y z : Word ι β) :
      splice K (splice J x y) z = splice (J ∩ K) x (splice K y z) := by
    funext i
    by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;> simp [splice,hj,hk]
  simp only [proj,h]
  simpa only [Fintype.expect_const] using
    switched K (fun y (_ : Word ι β) => f (splice (J ∩ K) x y))

theorem proj_univ (f : Word ι β → ℚ) : proj univ f = f := by
  funext x
  have h (y : Word ι β) : splice univ x y = x := by funext i; simp [splice]
  simp only [proj,h,Fintype.expect_const]

def pairing (f g : Word ι β → ℚ) : ℚ := 𝔼 x, f x*g x

omit [Nonempty β] in
theorem self_adjoint (S : Finset ι) (f g : Word ι β → ℚ) :
    pairing (proj S f) g = pairing f (proj S g) := by
  have h (x y : Word ι β) : splice S (splice S x y) (splice S y x) = x := by
    funext i
    by_cases hi : i ∈ S <;> simp [splice,hi]
  simpa only [pairing,proj,expect_mul,mul_expect,h] using
    (switched S (fun x y => f x*g (splice S x y)))

def energy (f : Word ι β → ℚ) : ℚ := pairing f f

omit [Nonempty β] in
theorem energy_nonneg (f : Word ι β → ℚ) : 0 ≤ energy f :=
  expect_nonneg fun x _ => mul_self_nonneg (f x)

omit [Nonempty β] in
private theorem energy_sub (f g : Word ι β → ℚ) :
    energy (fun x => f x-g x) = energy f + energy g - 2*pairing f g := by
  unfold energy pairing
  rw [← expect_add_distrib, mul_expect, ← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  ring

theorem nested_gap {K J : Finset ι} (h : K ⊆ J) (f : Word ι β → ℚ) :
    energy (fun x => proj J f x-proj K f x) = energy (proj J f)-energy (proj K f) := by
  have hh : pairing (proj J f) (proj K f) = energy (proj K f) := by
    dsimp only [energy]
    rw [self_adjoint,self_adjoint,proj_comp,proj_comp,inter_eq_right.mpr h,inter_self]
  rw [energy_sub,hh]; ring

theorem contraction (J : Finset ι) (f : Word ι β → ℚ) :
    energy (proj J f) ≤ energy f := by
  have h := nested_gap (subset_univ J) f
  rw [proj_univ] at h
  linarith [energy_nonneg (fun x => f x-proj J f x)]

omit [Nonempty β] in
private theorem proj_sub (J : Finset ι) (f g : Word ι β → ℚ) :
    proj J (fun x => f x-g x) = fun x => proj J f x-proj J g x := by
  funext x
  exact expect_sub_distrib ..

theorem gain_le (S J : Finset ι) (f : Word ι β → ℚ) :
    energy (fun x => proj J f x-proj (J ∩ S) f x) ≤
      energy (proj (S ∪ J) f)-energy (proj S f) := by
  rw [←nested_gap (subset_union_left (s₂ := J))]
  have h := contraction J (fun x => proj (S ∪ J) f x-proj S f x)
  simpa only [proj_sub,proj_comp,inter_eq_left.mpr (subset_union_right : J ⊆ S ∪ J)] using h

/-- A single support controls every query of at most d coordinates. Subsequent
deletions may depend on the query. They need only avoid this support. -/
theorem small_support (f : Word ι β → ℚ) (hf : energy f ≤ 1) (charge : ℚ)
    (hpos : 0 < charge) :
    ∃ S : Finset ι, (S.card : ℚ)*charge ≤ 1 ∧
      ∀ J D : Finset ι, Disjoint S D →
        energy (fun x => proj J f x-proj (J \ D) f x) ≤ J.card*charge := by
  classical
  let score (S : Finset ι) := energy (proj S f)-(S.card:ℚ)*charge
  obtain ⟨S,_,best⟩ := univ.exists_max_image score univ_nonempty
  have he := best ∅ (mem_univ _)
  have hn := energy_nonneg (proj ∅ f)
  simp only [score,card_empty,Nat.cast_zero,zero_mul,sub_zero] at he
  refine ⟨S,by linarith [contraction S f],?_⟩
  intro J D hd
  have hgain := best (S ∪ J) (mem_univ _)
  dsimp only [score] at hgain
  have hsize : ((S ∪ J).card : ℚ) ≤ S.card+J.card := by exact_mod_cast card_union_le S J
  have sub : J ∩ S ⊆ J \ D := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp hi).1,disjoint_left.mp hd (mem_inter.mp hi).2⟩
  have hmono := nested_gap sub f
  have henergy := energy_nonneg (fun x => proj (J \ D) f x - proj (J ∩ S) f x)
  have hg := gain_le S J f
  rw [nested_gap inter_subset_left] at hg
  rw [nested_gap sdiff_subset]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsize) hpos.le]

end
end SubadditiveProphet.Projection
