import SubadditiveProphet.SliceVertices

namespace SubadditiveProphet.SliceProduct
noncomputable section

def mix (t : ℝ) (x y : Piece) : Piece :=
  ⟨t*x.mass+(1-t)*y.mass, t*x.rebate+(1-t)*y.rebate⟩

/-- Any point of a linear segment between two allowed vertices is admissible.
The null piece is available at every date. -/
inductive Interpolated (P : Piece → Prop) : Piece → Prop where
  | zero : Interpolated P ⟨0,0⟩
  | point {x} : P x → Interpolated P x
  | segment {x y} (t : ℝ) : 0 ≤ t → t ≤ 1 → Interpolated P x → Interpolated P y →
      Interpolated P (mix t x y)

theorem interpolated_segment_at {P : Piece → Prop} {x y : Piece} {m : ℝ}
    (hx : Interpolated P x) (hy : Interpolated P y) (hlo : x.mass ≤ m) (hhi : m ≤ y.mass)
    (hgap : x.mass < y.mass) :
    Interpolated P ⟨m, x.rebate+(y.rebate-x.rebate)*(m-x.mass)/(y.mass-x.mass)⟩ := by
  let t := (y.mass-m)/(y.mass-x.mass)
  have hd : 0 < y.mass-x.mass := sub_pos.mpr hgap
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hhi) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (sub_le_sub_left hlo _)
  have h := Interpolated.segment t ht ht' hx hy
  have hmass : (mix t x y).mass = m := by
    dsimp [mix,t]
    field_simp [hd.ne']
    ring
  have hrebate : (mix t x y).rebate = x.rebate+(y.rebate-x.rebate)*(m-x.mass)/(y.mass-x.mass) := by
    dsimp [mix,t]
    field_simp [hd.ne']
    ring
  change Interpolated P ⟨(mix t x y).mass, (mix t x y).rebate⟩ at h
  rwa [hmass,hrebate] at h

theorem interpolated_rebate_le {P : Piece → Prop} {b : ℝ}
    (h : ∀ w, P w → w.rebate ≤ b*w.mass) {w : Piece} (hw : Interpolated P w) :
    w.rebate ≤ b*w.mass := by
  induction hw with
  | zero => simp
  | point hp => exact h _ hp
  | @segment x y t ht ht' _ _ hx hy =>
    change t*x.rebate+(1-t)*y.rebate ≤ b*(t*x.mass+(1-t)*y.mass)
    calc
      _ ≤ t*(b*x.mass)+(1-t)*(b*y.mass) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht'))
      _ = _ := by ring

/-- The normalized rebate evaluated along the affine segments and the capped
tail. The four parameters are the small mass, the overlap, the rebate bump,
and the relative displacement of the intermediate vertex. -/
def rebateAt (a c j p m : ℝ) : ℝ :=
  let s := small a j
  let v := middle a c j p
  let l := large a c j
  if m ≤ s.mass then m*s.rebate/s.mass
  else if m ≤ v.mass then s.rebate+l.mass*(m-s.mass)
  else if m ≤ l.mass then v.rebate+(l.rebate-v.rebate)*(m-v.mass)/(l.mass-v.mass)
  else min (2*(a^2*(2-a))-a^2+3*j) (l.rebate+a*(m-l.mass))

theorem rebateAt_interpolated {a c j p m : ℝ} (ha : 0 < a) (hp : p < c)
    (hm : 0 ≤ m) (hm' : m ≤ 1) :
    Interpolated (vertex a c j p) ⟨m, rebateAt a c j p m⟩ := by
  let s := small a j
  let v := middle a c j p
  let l := large a c j
  have hs : Interpolated (vertex a c j p) s := Interpolated.point (vertex_small ..)
  have hv : Interpolated (vertex a c j p) v := Interpolated.point (vertex_middle ..)
  have hl : Interpolated (vertex a c j p) l := Interpolated.point (vertex_large ..)
  have hvl : v.mass < l.mass := by
    change a*(1+p) < (1+c)*a
    rw [mul_comm a (1+p)]
    exact mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt le_rfl hp) ha
  change Interpolated _ ⟨m, if m ≤ s.mass then m*s.rebate/s.mass
    else if m ≤ v.mass then s.rebate+l.mass*(m-s.mass)
    else if m ≤ l.mass then v.rebate+(l.rebate-v.rebate)*(m-v.mass)/(l.mass-v.mass)
    else min (2*(a^2*(2-a))-a^2+3*j) (l.rebate+a*(m-l.mass))⟩
  split_ifs with h₁ h₂ h₃
  · have h := interpolated_segment_at (x := ⟨0,0⟩) Interpolated.zero hs hm h₁ ha
    simpa only [sub_zero, zero_add, mul_comm m] using h
  · have hgap := (lt_of_not_ge h₁).trans_le h₂
    have h := interpolated_segment_at hs hv (le_of_lt (lt_of_not_ge h₁)) h₂ hgap
    have he : v.rebate-s.rebate = l.mass*(v.mass-s.mass) := by
      dsimp [v,l,s,middle,large,small]
      ring
    rw [he, mul_right_comm l.mass (v.mass-s.mass), mul_div_cancel_right₀ _ (sub_pos.mpr hgap).ne'] at h
    exact h
  · exact interpolated_segment_at hv hl (le_of_lt (lt_of_not_ge h₂)) h₃ hvl
  · exact Interpolated.point (Or.inr ⟨le_of_lt (lt_of_not_ge h₃), hm', min_le_right .., min_le_left ..⟩)

private theorem mix_identity (pre tail : List Piece) (x y : Piece) (t : ℝ) :
    saving (pre++mix t x y :: tail) =
      t*saving (pre++x::tail)+(1-t)*saving (pre++y::tail) := by
  simp [saving,miss,mix,List.sum_append,List.prod_append]; ring

private theorem zero_identity (pre tail : List Piece) :
    saving (pre++⟨0,0⟩::tail) = saving (pre++tail) := by
  simp [saving,miss,List.sum_append,List.prod_append]

theorem interpolation_preserves_cap {P : Piece → Prop} {cap : ℝ}
    (hcp : ∀ xs : List Piece, (∀ x ∈ xs, P x) → saving xs ≤ cap)
    (xs : List Piece) (hx : ∀ x ∈ xs, Interpolated P x) : saving xs ≤ cap := by
  suffices ∀ pre : List Piece, (∀ w ∈ pre, P w) → saving (pre++xs) ≤ cap by
    simpa using this [] (by simp)
  induction xs with
  | nil => simpa using hcp
  | cons x tail ih =>
    intro pre hpre
    have ht := ih (fun w hw => hx w (List.mem_cons_of_mem _ hw))
    have extend (v : Piece) (hv : Interpolated P v) : saving (pre++v::tail) ≤ cap := by
      induction hv with
      | zero => rw [zero_identity]; exact ht pre hpre
      | @point w hw =>
        have h := ht (pre++[w]) (by
          intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hpre q hq
          · simpa [List.mem_singleton.mp hq] using hw)
        simpa using h
      | @segment v w t ht₀ ht₁ _ _ h₁ h₂ =>
        rw [mix_identity]
        calc
          _ ≤ t*cap+(1-t)*cap := add_le_add (mul_le_mul_of_nonneg_left h₁ ht₀)
            (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht₁))
          _ = _ := by ring
    exact extend x (hx x (by simp))

/-- Full-slice product bound, including an arbitrary finite number of pieces,
linear interpolation, null pieces and the additional vertex B₁. -/
theorem full_slice_product {a c Y p : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a+c ≤ 1)
    (hY : 0 ≤ Y) (hYc : Y ≤ c) (hYsq : c*Y ≤ (1-a)^2)
    (hp : 0 ≤ p) (hpY : p ≤ Y) (hp₂ : 2*c*p-p^2 ≤ c*Y)
    (xs : List Piece) (h : ∀ x ∈ xs, Interpolated (vertex a c (a^2*c*Y) p) x) :
    saving xs ≤ 2*(a^2*(2-a))-a^2+3*(a^2*c*Y) :=
  interpolation_preserves_cap (vertex_saving_le ha hc hac hY hYc hYsq hp hpY hp₂) xs h

end
end SubadditiveProphet.SliceProduct
