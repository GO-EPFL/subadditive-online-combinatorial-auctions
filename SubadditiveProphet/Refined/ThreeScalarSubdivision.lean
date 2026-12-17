import SubadditiveProphet.Refined.ThreeScalarReplay

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

def Bounds.has (B : Bounds) (x y : ℝ) : Prop :=
  (value B.x0:ℚ) ≤ x ∧ x ≤ (value B.x1:ℚ) ∧
    (value B.y0:ℚ) ≤ y ∧ y ≤ (value B.y1:ℚ)

def Bounds.left (B : Bounds) : Bounds :=
  if B.y1-B.y0 ≤ B.x1-B.x0 then {B with x1 := (B.x0+B.x1)/2}
  else {B with y1 := (B.y0+B.y1)/2}

def Bounds.right (B : Bounds) : Bounds :=
  if B.y1-B.y0 ≤ B.x1-B.x0 then {B with x0 := (B.x0+B.x1)/2}
  else {B with y0 := (B.y0+B.y1)/2}

theorem Bounds.half_cover (B : Bounds) {x y : ℝ} (h : B.has x y) :
    B.left.has x y ∨ B.right.has x y := by
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := h
  unfold left right
  split_ifs with hdir
  · rcases le_total x (value ((B.x0+B.x1)/2):ℚ) with h | h
    · exact Or.inl ⟨hx₀,h,hy₀,hy₁⟩
    · exact Or.inr ⟨h,hx₁,hy₀,hy₁⟩
  · rcases le_total y (value ((B.y0+B.y1)/2):ℚ) with h | h
    · exact Or.inl ⟨hx₀,hx₁,hy₀,h⟩
    · exact Or.inr ⟨hx₀,hx₁,h,hy₁⟩

def Bounds.atPath : Bounds → List Bool → Bounds
  | B, [] => B
  | B, false :: bs => B.left.atPath bs
  | B, true :: bs => B.right.atPath bs

def domain : Bounds := ⟨0,unit,0,unit⟩

theorem domain_has {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    domain.has x y := by
  simpa [domain,Bounds.has,value,unit] using (show 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 from
    ⟨hx.1,hx.2,hy.1,hy.2⟩)

/-- A proposed dyadic tree. Its two children share a splitting boundary;
all terminal comparisons are checked independently. -/
inductive ProposedSubdivision where
  | leaf (n : ℕ) (policy : Policy) (thresholds : Thresholds)
  | split (left right : ProposedSubdivision)

def ProposedSubdivision.Valid (grid : ℕ → Grid) : ProposedSubdivision → Bounds → Prop
  | .leaf n p T, B => passes B (grid n) p T = true
  | .split l r, B => l.Valid grid B.left ∧ r.Valid grid B.right

theorem ProposedSubdivision.covers (grid : ℕ → Grid) (tree : ProposedSubdivision) (B : Bounds)
    (h : tree.Valid grid B) (P : ℝ → ℝ → Prop)
    (sound : ∀ Q n p T, passes Q (grid n) p T = true → ∀ x y, Q.has x y → P x y)
    {x y : ℝ} (hPoint : B.has x y) : P x y := by
  induction tree generalizing B with
  | leaf n p T => exact sound B n p T h x y hPoint
  | split l r hl hr =>
    rcases B.half_cover hPoint with hleft | hright
    · exact hl B.left h.1 hleft
    · exact hr B.right h.2 hright


/-- Kernel replay can check each subtree independently. The trusted
boundaries still come from recursively splitting the parent rectangle. -/
def ProposedSubdivision.checks (grid : ℕ → Grid) : ProposedSubdivision → Bounds → Bool
  | .leaf n p T, B => passes B (grid n) p T
  | .split l r, B => l.checks grid B.left && r.checks grid B.right

theorem ProposedSubdivision.checks_iff_valid (grid : ℕ → Grid) (tree : ProposedSubdivision) (B : Bounds) :
    tree.checks grid B = true ↔ tree.Valid grid B := by
  induction tree generalizing B with
  | leaf n p T => rfl
  | split l r hl hr =>
    rw [checks,Valid,Bool.and_eq_true_iff,hl,hr]


/-- Each child inherits the nonnegative rectangle contained in the unit
square. Ordered endpoints also hold on shared boundaries. -/
def Bounds.WellFormed (B : Bounds) : Prop :=
  0 ≤ B.x0 ∧ B.x0 ≤ B.x1 ∧ B.x1 ≤ unit ∧ 0 ≤ B.y0 ∧ B.y0 ≤ B.y1 ∧ B.y1 ≤ unit

theorem domain_wellFormed : domain.WellFormed := by norm_num [domain,Bounds.WellFormed,unit]

theorem Bounds.wellFormed_children (B : Bounds) (h : B.WellFormed) :
    B.left.WellFormed ∧ B.right.WellFormed := by
  obtain ⟨h0,hx,h1,h2,hy,h3⟩ := h
  have hm₁ : B.x0 ≤ (B.x0+B.x1)/2 ∧ (B.x0+B.x1)/2 ≤ B.x1 := by omega
  have hm₂ : B.y0 ≤ (B.y0+B.y1)/2 ∧ (B.y0+B.y1)/2 ≤ B.y1 := by omega
  unfold left right WellFormed
  split_ifs
  · exact ⟨⟨h0,hm₁.1,hm₁.2.trans h1,h2,hy,h3⟩,⟨h0.trans hm₁.1,hm₁.2,h1,h2,hy,h3⟩⟩
  · exact ⟨⟨h0,hx,h1,h2,hm₂.1,hm₂.2.trans h3⟩,⟨h0,hx,h1,h2.trans hm₂.1,hm₂.2,h3⟩⟩

/-- The mesh aligns the early breakpoint and divides the common dyadic mesh. -/
def MeshSupported (n : ℕ) : Prop := 16 ∣ n ∧ n ∣ 2048

theorem MeshSupported.parameters {n : ℕ} (h : MeshSupported n) :
    0 < n ∧ 16 ∣ n ∧ n ∣ 6144 ∧ (n:ℤ) ∣ ThreeDyadic.unit := by
  have hUnit : n ∣ (1099511627776:ℕ) := h.2.trans (by decide)
  refine ⟨?_,h.1,h.2.trans (by decide),?_⟩
  · by_contra! hn
    have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
    exact (by decide : ¬ (0:ℕ) ∣ 2048) (hn' ▸ h.2)
  · change (n:ℤ) ∣ (1099511627776:ℤ)
    exact_mod_cast hUnit

def ProposedSubdivision.supported : ProposedSubdivision → Prop
  | .leaf n _ _ => MeshSupported n
  | .split l r => l.supported ∧ r.supported

/-- A valid tree produces a passing rectangle and a supported aligned mesh
for every point of its root rectangle. -/
theorem ProposedSubdivision.accepted_rectangle (tree : ProposedSubdivision)
    (B : Bounds) (hB : B.WellFormed) (hs : tree.supported) (h : tree.Valid makeGrid B)
    {x y : ℝ} (hp : B.has x y) :
    ∃ (Q : Bounds) (n : ℕ) (policy : Policy) (T : Thresholds),
      Q.WellFormed ∧ Q.has x y ∧ MeshSupported n ∧ passes Q (makeGrid n) policy T=true := by
  induction tree generalizing B with
  | leaf n policy T => exact ⟨B,n,policy,T,hB,hp,hs,h⟩
  | split l r hl hr =>
    have hw := B.wellFormed_children hB
    rcases B.half_cover hp with hp | hp
    · exact hl B.left hw.1 hs.1 h.1 hp
    · exact hr B.right hw.2 hs.2 h.2 hp

end SubadditiveProphet.Refined.ThreeScalarReplay
