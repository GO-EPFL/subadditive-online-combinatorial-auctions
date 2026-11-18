import SubadditiveProphet.Construction.Market

namespace SubadditiveProphet.Construction
open Finset CommonPartition
noncomputable section

abbrev TestOracle (k q : ℕ) := Column k q → Fin k → Prop

def missesIn {k q} (r : Path k q) (H : TestOracle k q) : Prop := ∀ h, ¬H (r h) h

def soleIn {k q} (r : Path k q) (d : Fin k) (H : TestOracle k q) : Prop :=
  ∀ h, H (r h) h ↔ h = d

private theorem soleIn_mono {k q} (r : Path k q) (d : Fin k) {X Y : TestOracle k q}
    (h : ∀ l j, X l j → Y l j) (hy : soleIn r d Y) : missesIn r X ∨ soleIn r d X := by
  by_cases hd : X (r d) d
  · right
    intro j
    exact ⟨fun hj => (hy j).mp (h _ _ hj), fun e => e ▸ hd⟩
  · left
    intro j hj
    have e := (hy j).mp (h _ _ hj)
    exact hd (e ▸ hj)

namespace RivalPiece

variable {k q : ℕ}

def paths : RivalPiece k q → List (Path k q)
  | .one r => [r]
  | .two r t => [r,t]
  | .synchronous r t => [r,t]
  | .oneDate r _ => [r]
  | .twoDates r t _ => [r,t]

theorem paths_length_le (p : RivalPiece k q) : p.paths.length ≤ 2 := by
  cases p <;> simp [paths]

def acceptsIn (i : Fin k) (H : TestOracle k q) : RivalPiece k q → Prop
  | .one r => missesIn r H
  | .two r t => missesIn r H ∨ missesIn t H
  | .synchronous r t => ∀ h, h ≠ i → ¬H (r h) h ∧ ¬H (t h) h
  | .oneDate r J => missesIn r H ∨ ∃ h ∈ J, soleIn r h H
  | .twoDates r t J => missesIn r H ∨ missesIn t H ∨ ∃ d ∈ J, soleIn r d.1 H ∧ soleIn t d.2 H

theorem acceptsIn_word (p : RivalPiece k q) (i : Fin k) (x : Good k q) :
    acceptsIn i (fun l h => x l = h) p ↔ p.accepts i x := by
  cases p <;> rfl

theorem acceptsIn_congr (p : RivalPiece k q) (i : Fin k) {X Y : TestOracle k q}
    (h : ∀ r ∈ p.paths, ∀ j, X (r j) j ↔ Y (r j) j) : acceptsIn i X p ↔ acceptsIn i Y p := by
  have missEq (r) (hr : r ∈ p.paths) : missesIn r X ↔ missesIn r Y := by
    simp only [missesIn, h r hr]
  have soleEq (r) (hr : r ∈ p.paths) (d) : soleIn r d X ↔ soleIn r d Y := by
    simp only [soleIn, h r hr]
  cases p with
  | one r => exact missEq r (by simp [paths])
  | two r t => exact or_congr (missEq r (by simp [paths])) (missEq t (by simp [paths]))
  | synchronous r t =>
    simp only [acceptsIn, h r (by simp [paths]), h t (by simp [paths])]
  | oneDate r J =>
    simp only [acceptsIn, missEq r (by simp [paths]), soleEq r (by simp [paths])]
  | twoDates r t J =>
    simp only [acceptsIn, missEq r (by simp [paths]), missEq t (by simp [paths]),
      soleEq r (by simp [paths]), soleEq t (by simp [paths])]

theorem acceptsIn_antitone (p : RivalPiece k q) (i : Fin k) {X Y : TestOracle k q}
    (h : ∀ l j, X l j → Y l j) (hy : acceptsIn i Y p) : acceptsIn i X p := by
  have miss (r : Path k q) (hr : missesIn r Y) : missesIn r X := fun j hj => hr j (h _ _ hj)
  cases p with
  | one r => exact miss r hy
  | two r t => exact hy.imp (miss r) (miss t)
  | synchronous r t =>
    intro j hj
    exact ⟨fun hx => (hy j hj).1 (h _ _ hx), fun hx => (hy j hj).2 (h _ _ hx)⟩
  | oneDate r J =>
    rcases hy with hr | ⟨d,hd,hsole⟩
    · exact Or.inl (miss r hr)
    · exact (soleIn_mono r d h hsole).imp id (fun ht => ⟨d,hd,ht⟩)
  | twoDates r t J =>
    rcases hy with hr | ht | ⟨d,hd,hsr,hst⟩
    · exact Or.inl (miss r hr)
    · exact Or.inr (Or.inl (miss t ht))
    · rcases soleIn_mono r d.1 h hsr with hr | hsr
      · exact Or.inl hr
      · rcases soleIn_mono t d.2 h hst with ht | hst
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ⟨d,hd,hsr,hst⟩)

/-- All off-column tests are misses on the slice with its symbol fixed. -/
theorem acceptsIn_only_fixed (p : RivalPiece k q) (i : Fin k) (col : Column k q)
    (hp : p.admissible i col) : acceptsIn i (fun l h => l = col ∧ h = i) p := by
  have miss (r : Path k q) (hr : r i ≠ col) : missesIn r (fun l h => l = col ∧ h = i) := by
    rintro j ⟨he,rfl⟩
    exact hr he
  cases p with
  | one r => exact miss r hp
  | two r t => exact Or.inl (miss r hp.1)
  | synchronous r t => exact fun _ hj => ⟨fun h => hj h.2, fun h => hj h.2⟩
  | oneDate r J => exact Or.inl (miss r hp.1)
  | twoDates r t J => exact Or.inl (miss r hp.1)

end RivalPiece

def pathLabels {k q : ℕ} (r : Path k q) (col : Column k q) : Finset (Fin k) :=
  univ.filter fun i => r i = col

@[simp]
theorem mem_pathLabels {k q : ℕ} (r : Path k q) (col : Column k q) (i : Fin k) :
    i ∈ pathLabels r col ↔ r i = col := by simp [pathLabels]

theorem pathLabels_card_le_one {k q : ℕ} (r : Path k q) (col : Column k q) :
    (pathLabels r col).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact r.injective ((mem_pathLabels ..).mp ha |>.trans ((mem_pathLabels ..).mp hb).symm)

theorem sum_pathLabels_card {k q : ℕ} (r : Path k q) : ∑ col, (pathLabels r col).card = k := by
  calc
    _ = ∑ col, ∑ i : Fin k, if r i = col then (1:ℕ) else 0 := by
      simp only [pathLabels, card_eq_sum_ones, sum_filter]
    _ = ∑ i : Fin k, ∑ col, if r i = col then (1:ℕ) else 0 := sum_comm
    _ = _ := by simp

def activeLabels {k q : ℕ} (fixed : Column k q) (ps : Finset (Path k q)) (col : Column k q) : Finset (Fin k) :=
  if col = fixed then ∅ else ps.biUnion fun r => pathLabels r col

theorem mem_activeLabels {k q : ℕ} {fixed : Column k q} {ps : Finset (Path k q)}
    {r : Path k q} (hr : r ∈ ps) {i : Fin k} (hi : r i ≠ fixed) : i ∈ activeLabels fixed ps (r i) := by
  rw [activeLabels, if_neg hi]
  exact mem_biUnion.mpr ⟨r,hr, (mem_pathLabels ..).mpr rfl⟩

theorem activeLabels_card_le {k q : ℕ} (fixed : Column k q) (ps : Finset (Path k q)) (col : Column k q) :
    (activeLabels fixed ps col).card ≤ ps.card := by
  unfold activeLabels
  split_ifs
  · simp
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _r ∈ ps, 1 := sum_le_sum fun r _ => pathLabels_card_le_one r col
      _ = _ := by simp

theorem activeLabels_card_sum_le {k q : ℕ} (fixed : Column k q) (ps : Finset (Path k q)) :
    ∑ col, (activeLabels fixed ps col).card ≤ k*ps.card := by
  have h (col : Column k q) : (activeLabels fixed ps col).card ≤ ∑ r ∈ ps, (pathLabels r col).card := by
    unfold activeLabels
    split_ifs
    · simp
    · exact card_biUnion_le
  calc
    _ ≤ ∑ col, ∑ r ∈ ps, (pathLabels r col).card := sum_le_sum (fun col _ => h col)
    _ = _ := by rw [sum_comm]; simp [sum_pathLabels_card, Nat.mul_comm]

end
end SubadditiveProphet.Construction
