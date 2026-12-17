import SubadditiveProphet.Construction.SliceProbability
import SubadditiveProphet.Refined.Market

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (Path TestOracle SliceTest missesIn soleIn)
variable {k q : ℕ}

namespace RivalPiece

def paths : RivalPiece k q → List (Construction.Path k q)
  | .one r | .oneDate r _ => [r]
  | .two r t | .sameColumn r t | .twoDates r t _ | .sharedAndOneDate r t _ => [r,t]
  | .three r t u => [r,t,u]

theorem paths_length_le (piece : RivalPiece k q) : piece.paths.length ≤ 3 := by
  cases piece <;> simp [paths]

def acceptsIn (i : Fin k) (H : TestOracle k q) : RivalPiece k q → Prop
  | .one r => missesIn r H
  | .two r t => missesIn r H ∨ missesIn t H
  | .three r t u => missesIn r H ∨ missesIn t H ∨ missesIn u H
  | .sameColumn r t => ∀ j, j ≠ i → ¬H (r j) j ∧ ¬H (t j) j
  | .oneDate r dates => missesIn r H ∨ ∃ j ∈ dates, soleIn r j H
  | .twoDates r t dates => missesIn r H ∨ missesIn t H ∨ ∃ d ∈ dates, soleIn r d.1 H ∧ soleIn t d.2 H
  | .sharedAndOneDate r t dates =>
    missesIn t H ∨ ((∀ j, j ≠ i → ¬H (r j) j) ∧ ∃ d ∈ dates, soleIn t d H)

theorem acceptsIn_word (piece : RivalPiece k q) (i : Fin k) (x : Good k q) :
    acceptsIn i (fun l j => x l = j) piece ↔ piece.accepts i x := by
  cases piece <;> rfl

theorem acceptsIn_congr (piece : RivalPiece k q) (i : Fin k) {X Y : TestOracle k q}
    (h : ∀ p ∈ piece.paths, ∀ j, X (p j) j ↔ Y (p j) j) :
    piece.acceptsIn i X ↔ piece.acceptsIn i Y := by
  have hm (p) (hp : p ∈ piece.paths) : missesIn p X ↔ missesIn p Y := by
    simp only [missesIn, h p hp]
  have hs (p) (hp : p ∈ piece.paths) (d) : soleIn p d X ↔ soleIn p d Y := by
    simp only [soleIn, h p hp]
  cases piece with
  | one r => exact hm r (by simp [paths])
  | two r t => exact or_congr (hm r (by simp [paths])) (hm t (by simp [paths]))
  | three r t u =>
    exact or_congr (hm r (by simp [paths])) (or_congr (hm t (by simp [paths])) (hm u (by simp [paths])))
  | sameColumn r t => simp only [acceptsIn, h r (by simp [paths]), h t (by simp [paths])]
  | oneDate r dates => simp only [acceptsIn, hm r (by simp [paths]), hs r (by simp [paths])]
  | twoDates r t dates => simp only [acceptsIn, hm r (by simp [paths]), hm t (by simp [paths]),
      hs r (by simp [paths]), hs t (by simp [paths])]
  | sharedAndOneDate r t dates =>
    simp only [acceptsIn, hm t (by simp [paths]), h r (by simp [paths]), hs t (by simp [paths])]

private theorem soleIn_of_deleting_hits (p : Construction.Path k q) (d : Fin k) {X Y : TestOracle k q}
    (h : ∀ l j, X l j → Y l j) (hy : soleIn p d Y) : missesIn p X ∨ soleIn p d X := by
  by_cases hd : X (p d) d
  · exact Or.inr fun j => ⟨fun hj => (hy j).mp (h _ _ hj), fun e => e ▸ hd⟩
  · exact Or.inl fun j hj => hd (((hy j).mp (h _ _ hj)) ▸ hj)

theorem acceptsIn_antitone (piece : RivalPiece k q) (i : Fin k) {X Y : TestOracle k q}
    (h : ∀ l j, X l j → Y l j) (hy : piece.acceptsIn i Y) : piece.acceptsIn i X := by
  have miss (p : Construction.Path k q) (hp : missesIn p Y) : missesIn p X := fun j hj => hp j (h _ _ hj)
  cases piece with
  | one r => exact miss r hy
  | two r t => exact hy.imp (miss r) (miss t)
  | three r t u => exact hy.imp (miss r) (fun z => z.imp (miss t) (miss u))
  | sameColumn r t =>
    intro j hj
    exact ⟨fun hx => (hy j hj).1 (h _ _ hx), fun hx => (hy j hj).2 (h _ _ hx)⟩
  | oneDate r dates =>
    rcases hy with hr | ⟨d, hd, hsole⟩
    · exact Or.inl (miss r hr)
    · exact (soleIn_of_deleting_hits r d h hsole).imp id (fun ht => ⟨d,hd,ht⟩)
  | twoDates r t dates =>
    rcases hy with hr | ht | ⟨d,hd,hsr,hst⟩
    · exact Or.inl (miss r hr)
    · exact Or.inr (Or.inl (miss t ht))
    · rcases soleIn_of_deleting_hits r d.1 h hsr with hr | hsr
      · exact Or.inl hr
      · rcases soleIn_of_deleting_hits t d.2 h hst with ht | hst
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ⟨d,hd,hsr,hst⟩)
  | sharedAndOneDate r t dates =>
    rcases hy with ht | ⟨hr,d,hd,hsole⟩
    · exact Or.inl (miss t ht)
    · exact (soleIn_of_deleting_hits t d h hsole).imp id (fun ht =>
        ⟨fun j hj hx => hr j hj (h _ _ hx), d, hd, ht⟩)

theorem acceptsIn_only_fixed (piece : RivalPiece k q) (i : Fin k) (col : Column k q)
    (hp : piece.admissible i col) : piece.acceptsIn i (fun l j => l = col ∧ j = i) := by
  have miss (p : Construction.Path k q) (h : p i ≠ col) : missesIn p (fun l j => l = col ∧ j = i) := by
    rintro j ⟨he,rfl⟩
    exact h he
  cases piece with
  | one r => exact miss r hp
  | two r t => exact Or.inl (miss r hp.1)
  | three r t u => exact Or.inl (miss r hp.1)
  | sameColumn r t => exact fun _ hj => ⟨fun h => hj h.2, fun h => hj h.2⟩
  | oneDate r dates => exact Or.inl (miss r hp.1)
  | twoDates r t dates => exact Or.inl (miss r hp.1)
  | sharedAndOneDate r t dates => exact Or.inl (miss t hp.2.1)

end RivalPiece

theorem rival_test {i : Fin k} {col : Column k q} {B : Finset (Good k q)}
    (s : Construction.Path k q) (p : RivalPiece k q) (hp : p.admissible i col)
    (h : ∀ x, x ∈ B ↔ x col = i ∧ Construction.predecessors s i x ∧ p.accepts i x) :
    ∃ d : SliceTest i col 4, s ∈ d.paths ∧ d.realizes B := by
  have hp' := p.paths_length_le
  let d : SliceTest i col 4 := {
    paths := s :: p.paths
    paths_length := by simp only [List.length_cons]; omega
    accepts := fun X => (∀ j < i, ¬ X (s j) j) ∧ p.acceptsIn i X
    accepts_congr := by
      intro X Y hXY
      simp only [hXY s List.mem_cons_self]
      exact and_congr_right fun _ =>
        p.acceptsIn_congr i (fun r hr => hXY r (List.mem_cons_of_mem _ hr))
    accepts_antitone := fun hx hy =>
      ⟨fun j hj hHit => hy.1 j hj (hx _ _ hHit), p.acceptsIn_antitone i hx hy.2⟩
    accepts_only_fixed :=
      ⟨fun _ hj hx => hj.ne hx.2, p.acceptsIn_only_fixed i col hp⟩
  }
  refine ⟨d, by simp [d], ?_⟩
  intro x
  exact (h x).trans (by simp only [d, Construction.predecessors, RivalPiece.acceptsIn_word])

theorem offered_test {i : Fin k} {col : Column k q} {B : Finset (Good k q)}
    (hB : offered i col B) : ∃ d : SliceTest i col 4, d.realizes B := by
  obtain ⟨s,p,_,hp,h⟩ := hB
  obtain ⟨d,_,hRealize⟩ := rival_test s p hp h
  exact ⟨d,hRealize⟩

end SubadditiveProphet.Refined
