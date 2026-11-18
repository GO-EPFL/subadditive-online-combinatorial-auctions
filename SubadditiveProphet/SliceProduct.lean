import Mathlib.Tactic

/-! The product-overlap expression for a full slice. All rebates are expressed
in units of lambda. Three positive vertices suffice to bound arbitrary lists. -/
namespace SubadditiveProphet.SliceProduct

structure Piece where
  mass : ℝ
  rebate : ℝ

def miss (xs : List Piece) : ℝ := (xs.map fun x => 1-x.mass).prod

def saving (xs : List Piece) : ℝ :=
  (xs.map Piece.rebate).sum - ((xs.map Piece.mass).sum - 1 + miss xs)

private theorem saving_cons (x : Piece) (xs : List Piece) :
    saving (x::xs) = saving xs + x.rebate - x.mass*(1-miss xs) := by
  simp [saving,miss]; ring

/-- A piece enlarged above the smallest vertex cannot help when the
other two masses already generate enough overlap. -/
private theorem triple_bound (a A base : ℝ) (x y z : Piece)
    (h : ∀ w ∈ [x,y,z], a ≤ w.mass ∧ w.mass ≤ 1 ∧ w.rebate ≤ base+A*(w.mass-a))
    (ha : a ≤ 1) (hA : A ≤ 1-(1-a)^2) :
    saving [x,y,z] ≤ 3*base-(3*a^2-a^3) := by
  have hx := h x (by simp)
  have hy := h y (by simp)
  have hz := h z (by simp)
  have overlap (b c : ℝ) (hb : a ≤ b) (hc : a ≤ c) (hb' : b ≤ 1) (hc' : c ≤ 1) :
      A ≤ 1-(1-b)*(1-c) := by
    have hm : (1-b)*(1-c) ≤ (1-a)*(1-a) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr (overlap _ _ hy.1 hz.1 hy.2.1 hz.2.1))
  have h₂ := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr (overlap _ _ le_rfl hz.1 ha hz.2.1))
  have h₃ := mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr (overlap _ _ le_rfl le_rfl ha ha))
  simp [saving,miss]
  nlinarith only [h₁,h₂,h₃,hx.2.2,hy.2.2,hz.2.2]

private theorem miss_le_one (xs : List Piece)
    (h : ∀ x ∈ xs, 0 ≤ x.mass ∧ x.mass ≤ 1) : 0 ≤ miss xs ∧ miss xs ≤ 1 := by
  induction xs with
  | nil => simp [miss]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    change 0 ≤ (1-x.mass)*miss xs ∧ (1-x.mass)*miss xs ≤ 1
    refine ⟨mul_nonneg (by linarith) ht.1,?_⟩
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-x.mass ≤ 1) ht.1).trans (by simpa using ht.2)

/-- The three-vertex test for the full-slice saving bound. It suffices to
bound the singleton and pair savings and the three-small-piece expression.
The slope condition controls the additional vertices after these tests. -/
theorem saving_le_of_vertex_bounds (allowed : Piece → Prop) (a A base cap : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hA : A ≤ 1-(1-a)^2)
    (hbase : base ≤ a*(1-(1-a)^3)) (hcap : 0 ≤ cap)
    (hthree : 3*base-(3*a^2-a^3) ≤ cap)
    (hpiece : ∀ x, allowed x → a ≤ x.mass ∧ x.mass ≤ 1 ∧ x.rebate ≤ base+A*(x.mass-a))
    (hsingle : ∀ x, allowed x → x.rebate ≤ cap)
    (hpair : ∀ x y, allowed x → allowed y → x.rebate+y.rebate-x.mass*y.mass ≤ cap)
    (xs : List Piece) (hxs : ∀ w ∈ xs, allowed w) : saving xs ≤ cap := by
  induction xs with
  | nil => simpa [saving,miss] using hcap
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have ht (v) (hv : v ∈ xs) := hxs v (List.mem_cons_of_mem _ hv)
    have tailcap := ih ht
    rcases xs with _ | ⟨y,xs⟩
    · simpa [saving,miss] using hsingle x hx
    have hy := ht y (by simp)
    rcases xs with _ | ⟨z,xs⟩
    · simpa [saving,miss] using (show saving [x,y] ≤ cap by
        have hh := hpair x y hx hy
        simp [saving,miss]; linarith only [hh,show (1-x.mass)*(1-y.mass) =
          1-x.mass-y.mass+x.mass*y.mass by ring])
    have hz := ht z (by simp)
    rcases xs with _ | ⟨v,xs⟩
    · exact (triple_bound a A base x y z (fun w hw => hpiece _ (hxs w hw)) ha' hA).trans hthree
    have hv := ht v (by simp)
    have bounds (w) (hw : allowed w) := hpiece w hw
    have hm := miss_le_one xs (fun w hw => by
      have h := bounds w (ht w (by simp [hw]))
      exact ⟨ha.trans h.1,h.2.1⟩)
    have hsurv (w) (hw : allowed w) : 0 ≤ 1-w.mass ∧ 1-w.mass ≤ 1-a := by
      have h := bounds w hw
      exact ⟨sub_nonneg.mpr h.2.1,sub_le_sub_left h.1 _⟩
    have h₀ : miss (y::z::v::xs) ≤ (1-a)^3 := by
      change (1-y.mass)*((1-z.mass)*((1-v.mass)*miss xs)) ≤ _
      calc
        _ ≤ (1-a)*((1-a)*((1-a)*1)) := by
          have na := sub_nonneg.mpr ha'
          have iz := hsurv _ hz
          have iv := hsurv _ hv
          have iy := hsurv _ hy
          exact mul_le_mul iy.2 (mul_le_mul iz.2
            (mul_le_mul iv.2 hm.2 hm.1 na) (mul_nonneg iv.1 hm.1) na)
            (mul_nonneg iz.1 (mul_nonneg iv.1 hm.1)) na
        _ = _ := by ring
    have hA' : A ≤ 1-(1-a)^3 := by
      have := mul_nonneg (sq_nonneg (1-a)) ha
      nlinarith
    have hb := bounds x hx
    have hmarg := mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hA')
    have hent := mul_nonneg (ha.trans hb.1) (sub_nonneg.mpr h₀)
    rw [saving_cons]
    linarith only [tailcap,hbase,hb.2.2,hmarg,hent,
      show (x.mass-a)*(1-(1-a)^3-A)+a*(1-(1-a)^3)+A*(x.mass-a) =
        x.mass*(1-(1-a)^3) by ring,
      show x.mass*((1-a)^3-miss (y::z::v::xs)) + x.mass*(1-(1-a)^3) =
        x.mass*(1-miss (y::z::v::xs)) by ring]

end SubadditiveProphet.SliceProduct
