import Mathlib.Tactic

/-! Positive association on a finite product of independent Bernoulli bits. -/
namespace SubadditiveProphet.Bits

abbrev Probability := {p : ℚ // 0 ≤ p ∧ p ≤ 1}

def Cube : List Probability → Type
  | [] => Unit
  | _ :: ps => Bool × Cube ps

def mean : (ps : List Probability) → (Cube ps → ℚ) → ℚ
  | [], f => f ()
  | p :: ps, f => (1-p.val)*mean ps (fun a => f (false,a)) +
    p.val*mean ps (fun a => f (true,a))

def Increasing : (ps : List Probability) → (Cube ps → ℚ) → Prop
  | [], _ => True
  | _ :: ps, f => (∀ a, f (false,a) ≤ f (true,a)) ∧
      Increasing ps (fun a => f (false,a)) ∧ Increasing ps (fun a => f (true,a))

theorem mean_mono (ps) (f g : Cube ps → ℚ) (h : ∀ a, f a ≤ g a) :
    mean ps f ≤ mean ps g := by
  induction ps with
  | nil => exact h ()
  | cons p ps ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun a => h (false,a)) (sub_nonneg.mpr p.2.2))
      (mul_le_mul_of_nonneg_left (ih _ _ fun a => h (true,a)) p.2.1)

private theorem two_point {p a b c d : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : a ≤ b) (hc : c ≤ d) :
    ((1-p)*a+p*b)*((1-p)*c+p*d) ≤ (1-p)*(a*c)+p*(b*d) := by
  nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc))]

/-- Harris's inequality with possibly distinct rational bit probabilities. -/
theorem harris (ps) (f g : Cube ps → ℚ) (hf : Increasing ps f) (hg : Increasing ps g) :
    mean ps f * mean ps g ≤ mean ps (fun a => f a*g a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h₀ := ih _ _ hf.2.1 hg.2.1
    have h₁ := ih _ _ hf.2.2 hg.2.2
    exact (two_point p.2.1 p.2.2 (mean_mono ps _ _ hf.1) (mean_mono ps _ _ hg.1)).trans
      (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr p.2.2))
        (mul_le_mul_of_nonneg_left h₁ p.2.1))

theorem mean_neg (ps) (f : Cube ps → ℚ) : mean ps (fun a => -f a) = -mean ps f := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [mean, ih]; ring

/-- Applied to indicators, this gives the product bound on simultaneous misses. -/
theorem harris_decreasing (ps) (f g : Cube ps → ℚ)
    (hf : Increasing ps (fun a => -f a)) (hg : Increasing ps (fun a => -g a)) :
    mean ps f * mean ps g ≤ mean ps (fun a => f a*g a) := by
  simpa only [mean_neg, neg_mul_neg] using harris ps _ _ hf hg

private theorem decreasing_mul (ps) (f g : Cube ps → ℚ)
    (hf₀ : ∀ a, 0 ≤ f a) (hg₀ : ∀ a, 0 ≤ g a)
    (hf : Increasing ps (fun a => -f a)) (hg : Increasing ps (fun a => -g a)) :
    Increasing ps (fun a => -(f a * g a)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨fun a => neg_le_neg (mul_le_mul (neg_le_neg_iff.mp (hf.1 a))
      (neg_le_neg_iff.mp (hg.1 a)) (hg₀ (true, a)) (hf₀ (false, a))),
      ih _ _ (fun a => hf₀ (false, a)) (fun a => hg₀ (false, a)) hf.2.1 hg.2.1,
      ih _ _ (fun a => hf₀ (true, a)) (fun a => hg₀ (true, a)) hf.2.2 hg.2.2⟩

private theorem decreasing_prod (ps) (fs : List (Cube ps → ℚ))
    (h : ∀ f ∈ fs, (∀ a, 0 ≤ f a) ∧ Increasing ps (fun a => -f a)) :
    (∀ a, 0 ≤ (fs.map fun f => f a).prod) ∧
      Increasing ps (fun a => -(fs.map fun f => f a).prod) := by
  induction fs with
  | nil =>
    clear h
    refine ⟨by simp, ?_⟩
    simp only [List.map_nil, List.prod_nil]
    induction ps with
    | nil => trivial
    | cons p ps ih => exact ⟨fun _ => le_rfl, ih, ih⟩
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hg := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    exact ⟨fun a => mul_nonneg (hf.1 a) (hg.1 a), decreasing_mul ps _ _ hf.1 hg.1 hf.2 hg.2⟩

private theorem mean_const (ps) (u : ℚ) : mean ps (fun _ => u) = u := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [mean, ih]; ring

/-- For a finite family of decreasing events, their joint probability is at
least the product of the marginal probabilities. The inequality also holds for
nonnegative rational functions decreasing in each bit. -/
theorem harris_product_decreasing (ps) (fs : List (Cube ps → ℚ))
    (h : ∀ f ∈ fs, (∀ a, 0 ≤ f a) ∧ Increasing ps (fun a => -f a)) :
    (fs.map (mean ps)).prod ≤ mean ps (fun a => (fs.map fun f => f a).prod) := by
  induction fs with
  | nil => simp [mean_const]
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have ht (g) (hg : g ∈ fs) := h g (List.mem_cons_of_mem _ hg)
    have hg := (decreasing_prod ps fs ht).2
    have h₀ : 0 ≤ mean ps f := by
      rw [← mean_const ps 0]
      exact mean_mono ps _ _ hf.1
    exact (mul_le_mul_of_nonneg_left (ih ht) h₀).trans (harris_decreasing ps _ _ hf.2 hg)

end SubadditiveProphet.Bits
