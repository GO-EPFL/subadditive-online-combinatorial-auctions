import SubadditiveProphet.SliceProduct
import SubadditiveProphet.LocalAnalysis

namespace SubadditiveProphet.SliceProduct
noncomputable section

def small (a j : ℝ) : Piece := ⟨a, a^2*(2-a)+j⟩
def middle (a c j p : ℝ) : Piece :=
  ⟨a*(1+p), a^2*(2-a)+j+(1+c)*a*(a*p)⟩
def large (a c j : ℝ) : Piece :=
  ⟨(1+c)*a,a^2*(2-a)+a^2*c+2*j⟩

private def core (a c j p : ℝ) (x : Piece) : Prop :=
  x = small a j ∨ x = middle a c j p ∨ x = large a c j

/-- A positive rebate vertex up to A is one of the three specified points.
Beyond A the slope bound and plateau cap suffice. -/
def vertex (a c j p : ℝ) (x : Piece) : Prop :=
  core a c j p x ∨
  (large a c j).mass ≤ x.mass ∧ x.mass ≤ 1 ∧
    x.rebate ≤ (large a c j).rebate+a*(x.mass-(large a c j).mass) ∧
    x.rebate ≤ 2*(a^2*(2-a))-a^2+3*j

theorem vertex_small (a c j p : ℝ) : vertex a c j p (small a j) := Or.inl (Or.inl rfl)

theorem vertex_middle (a c j p : ℝ) : vertex a c j p (middle a c j p) := Or.inl (Or.inr (Or.inl rfl))

theorem vertex_large (a c j p : ℝ) : vertex a c j p (large a c j) := Or.inl (Or.inr (Or.inr rfl))

/-- The finite parameter range gives a strict uniform price floor. -/
theorem vertex_rebate_le {a c Y p : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2/5)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hy : 0 ≤ Y) (hy' : Y ≤ c/2) (hp : 0 ≤ p)
    (x : Piece) (hx : vertex a c (a^2*c*Y) p x) : x.rebate ≤ (9/10)*x.mass := by
  let j := a^2*c*Y
  let A := (large a c j).mass
  have hcy : c*Y ≤ 1/2 := by
    have h := mul_le_of_le_one_left hy hc'
    linarith
  have hS : (small a j).rebate ≤ (9/10)*a := by
    have h₁ : a*(2-a+1/2) ≤ 9/10 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ (21/10:ℝ)-a by linarith)]
    have h₂ := mul_le_mul_of_nonneg_left (show 2-a+c*Y ≤ 2-a+1/2 by linarith) ha
    dsimp [small,j]
    nlinarith only [h₂,mul_le_mul_of_nonneg_left h₁ ha]
  have hAa : a ≤ A := by dsimp [A,large]; nlinarith only [mul_nonneg ha hc]
  have hA : A ≤ 9/10 := by
    dsimp [A,large]
    have h := mul_le_mul_of_nonneg_right (show 1+c ≤ (2:ℝ) by linarith) ha
    linarith
  have hL : (large a c j).rebate ≤ (9/10)*A := by
    have hyc : Y ≤ c := by linarith
    have hcredit := mul_le_mul_of_nonneg_left hyc (mul_nonneg (sq_nonneg a) hc)
    have hsl := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hAa)
    dsimp [large,small,j,A] at hcredit hsl hS ⊢
    nlinarith only [hS,hcredit,hsl]
  rcases hx with h | ⟨hlo,_,hslope,_⟩
  · rcases h with rfl | rfl | rfl
    · exact hS
    · have hsl := mul_le_mul_of_nonneg_right hA (mul_nonneg ha hp)
      dsimp [middle,small,j,A,large] at hS hsl ⊢
      nlinarith only [hS,hsl]
    · exact hL
  · have h := mul_le_mul_of_nonneg_right (show a ≤ (9/10:ℝ) by linarith) (sub_nonneg.mpr hlo)
    linarith only [h,hL,hslope]

theorem vertex_saving_le {a c Y p : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c ≤ 1)
    (hY : 0 ≤ Y) (hYc : Y ≤ c) (hYsq : c*Y ≤ (1-a)^2)
    (hp : 0 ≤ p) (hpY : p ≤ Y) (hp₂ : 2*c*p-p^2 ≤ c*Y)
    (xs : List Piece) (hv : ∀ x ∈ xs, vertex a c (a^2*c*Y) p x) :
    saving xs ≤ 2*(a^2*(2-a))-a^2+3*(a^2*c*Y) := by
  let j := a^2*c*Y
  let z := a^2*(2-a)
  let A := (1+c)*a
  let cap := 2*z-a^2+3*j
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have haz : 0 ≤ a^2*(1-a) := mul_nonneg (sq_nonneg _) (by linarith)
  have hAa : a ≤ A := by dsimp [A]; nlinarith [mul_nonneg hc ha]
  have hAb : A ≤ 1-(1-a)^2 := by
    dsimp [A]; nlinarith [mul_nonneg ha (show 0 ≤ 1-a-c by linarith)]
  have hA1 : A ≤ 1 := by linarith [sq_nonneg (1-a)]
  have hcsq : j ≤ a^2*c^2 := by dsimp [j]; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg a) hc) (sub_nonneg.mpr hYc)]
  have hsmall : z+j ≤ cap := by dsimp [z,cap]; linarith only [hj,haz,show a^2*(2-a)-a^2 = a^2*(1-a) by ring]
  have hlarge : (large a c j).rebate ≤ cap := by
    dsimp [large,cap,z]; nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1-a-c by linarith)]
  have hmid : (middle a c j p).rebate ≤ (large a c j).rebate := by
    dsimp [large,middle,j]
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (hpY.trans hYc)),
      mul_nonneg (mul_nonneg (sq_nonneg a) hc) (sub_nonneg.mpr hpY)]
  have hcore (x : Piece) (hx : core a c j p x) :
      a ≤ x.mass ∧ x.mass ≤ A ∧ x.rebate ≤ z+j+A*(x.mass-a) ∧ x.rebate ≤ cap := by
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl,hAa,by simp [small,z],hsmall⟩
    · refine ⟨?_,?_,?_,hmid.trans hlarge⟩
      · dsimp [middle]; nlinarith [mul_nonneg ha hp]
      · dsimp [middle,A]; nlinarith [mul_nonneg ha (sub_nonneg.mpr (hpY.trans hYc))]
      · dsimp [middle,A,z]; apply le_of_eq; ring
    · exact ⟨hAa,le_rfl,by dsimp [large,A,z]; nlinarith only [hcsq],hlarge⟩
  have hpair (x y : Piece) (hx : core a c j p x) (hy : core a c j p y) :
      x.rebate+y.rebate-x.mass*y.mass ≤ cap := by
    have hpp : a^2*(2*c*p-p^2) ≤ j := by
      dsimp [j]; nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hp₂)]
    have hp₁ : a^2*c*p ≤ j := by
      dsimp [j]; exact mul_le_mul_of_nonneg_left hpY (mul_nonneg (sq_nonneg a) hc)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      dsimp [small,middle,large,cap,z] <;> nlinarith only [hj,hcsq,hpp,hp₁]
  -- Reduce a vertex above A to A whenever the other mass is at least a.
  have reduce (x y : Piece) (hx : vertex a c j p x) (hy : a ≤ y.mass) :
      ∃ t, core a c j p t ∧
        x.rebate+y.rebate-x.mass*y.mass ≤ t.rebate+y.rebate-t.mass*y.mass := by
    rcases hx with hh | ⟨hlo,_,hprice,_⟩
    · exact ⟨x,hh,le_rfl⟩
    · exact ⟨large a c j,Or.inr (Or.inr rfl),by
        nlinarith only [hprice,mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hy)]⟩
  have allBounds (x : Piece) (hx : vertex a c j p x) :
      a ≤ x.mass ∧ x.mass ≤ 1 ∧ x.rebate ≤ z+j+A*(x.mass-a) ∧ x.rebate ≤ cap := by
    rcases hx with h | ⟨hlo,hhi,hprice,hcap⟩
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hcore x h
      exact ⟨h₁,h₂.trans hA1,h₃,h₄⟩
    · have h := (hcore _ (Or.inr (Or.inr rfl) : core a c j p (large a c j))).2.2.1
      exact ⟨hAa.trans hlo,hhi,by
        nlinarith only [h,hprice,mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hAa)],hcap⟩
  apply saving_le_of_vertex_bounds (vertex a c j p) a A (z+j) cap ha (by linarith) hAb
  · dsimp [z,j]
    nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hYsq)]
  · have hza : 0 ≤ 2-a := by linarith
    exact (add_nonneg (mul_nonneg (sq_nonneg a) hza) hj).trans hsmall
  · dsimp [z,cap]; apply le_of_eq; ring
  · intro x hx
    obtain ⟨h₁,h₂,h₃,_⟩ := allBounds x hx
    exact ⟨h₁,h₂,h₃⟩
  · exact fun x hx => (allBounds x hx).2.2.2
  · intro x y hx hy
    obtain ⟨s,hs,hs'⟩ := reduce x y hx (allBounds y hy).1
    obtain ⟨t,ht,ht'⟩ := reduce y s hy (hcore s hs).1
    nlinarith only [hs',ht',hpair s t hs ht]
  · exact hv

end
end SubadditiveProphet.SliceProduct
