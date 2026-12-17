import SubadditiveProphet.Construction.ThreeDateMass

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition
open scoped BigOperators
open Construction

variable {k q : ℕ}

def sharedPairDates (i : Fin k) : Fin 3 → Finset (Fin k) :=
  ![Iio i, univ.erase i, univ]

/-- Local extra piece for a record whose current test is shared with one rival.
The singleton rival has exactly one hit at an eligible clean date. -/
noncomputable def sharedPairAdded (own shared other : Construction.Path k q) (i : Fin k)
    (F : Finset (Fin k)) : Finset (Good k q) := by
  classical
  exact (slice (own i) i).filter fun x =>
    predecessors own i x ∧ (∀ h, h ≠ i → x (shared h) ≠ h) ∧ ∃ d ∈ F, sole other d x

/-- The extra event is a disjoint union of single-positive-test patterns on
the current slice. Duplicate misses remain identified. -/
theorem sharedPair_added_mass_approx (own shared other : Construction.Path k q)
    (i : Fin k) (F : Finset (Fin k)) (hother : other i ≠ own i)
    (hclean : ∀ d ∈ F, Function.Injective (fun j : Fin 3 => (![own,shared,other] j) d)) :
    |sliceMass i (own i) (sharedPairAdded own shared other i F) -
      (F.card:ℚ)*(1/(k:ℚ))*(SubadditiveProphet.Schedule.w k)^
        (maskedTestCount univ ![own,shared,other] (sharedPairDates i)-1)| ≤ 12/(k:ℚ) := by
  classical
  let J : Finset (Fin 3) := univ
  let W : Fin 3 → Construction.Path k q := ![own,shared,other]
  let dates := sharedPairDates i
  let pat (d : F) : MaskPattern J W dates :=
    ⟨{(2,d.val)}, by simp [J,dates,sharedPairDates], by
      intro a ha j _ _ he
      rw [mem_singleton.mp ha] at he ⊢
      exact (hclean d.val d.property) he⟩
  have hinj : Function.Injective (fun d : F => (pat d).tag) := by
    intro d e h
    have hp := congrArg MaskPattern.hits (MaskPattern.tag_injective h)
    change ({(2,d.val)} : Finset (Fin 3 × Fin k)) = {(2,e.val)} at hp
    exact Subtype.ext (congrArg Prod.snd (singleton_injective hp))
  have hcount (d : F) : (pat d).tag.card = 1 := by
    rw [MaskPattern.tag_card]
    exact card_singleton _
  have hfix : i ∉ maskedLabels J W dates (own i) := by
    intro hh
    obtain ⟨j,_,hcol,hj⟩ := mem_maskedLabels.mp hh
    fin_cases j
    · simp [dates, sharedPairDates] at hj
    · simp [dates, sharedPairDates] at hj
    · exact hother hcol
  have ha (d : F) (x : Good k q) : (pat d).Matches x ↔
      predecessors own i x ∧ (∀ h, h ≠ i → x (shared h) ≠ h) ∧ sole other d.val x := by
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have hh := h 0 (mem_univ _) j (mem_Iio.mpr hj)
        simpa [W,pat] using hh
      · intro j hj
        have hh := h 1 (mem_univ _) j (by simp [dates,sharedPairDates,hj])
        simpa [W,pat] using hh
      · intro j
        simpa [W,pat] using h 2 (mem_univ _) j (mem_univ j)
    · intro h j _ d' hd
      fin_cases j
      · simpa [W,pat] using (iff_false_intro (h.1 d' (mem_Iio.mp hd)))
      · have hne : d' ≠ i := by simpa [dates,sharedPairDates] using hd
        simpa [W,pat] using (iff_false_intro (h.2.1 d' hne))
      · simpa [W,pat] using h.2.2 d'
  have he : ((slice (own i) i).filter fun x => hitReport (maskedLabels J W dates) x ∈
      (univ : Finset F).image (fun d => (pat d).tag)) = sharedPairAdded own shared other i F := by
    ext x
    simp only [sharedPairAdded,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨hx,d,hd⟩
      have hh := (ha d x).mp ((MaskPattern.hitReport_eq_tag (pat d) x).mp hd.symm)
      exact ⟨hx,hh.1,hh.2.1,d.val,d.property,hh.2.2⟩
    · rintro ⟨hx,hp,hs,d,hm,hs₁⟩
      exact ⟨hx,⟨d,hm⟩,((MaskPattern.hitReport_eq_tag (pat ⟨d,hm⟩) x).mpr
        ((ha ⟨d,hm⟩ x).mpr ⟨hp,hs,hs₁⟩)).symm⟩
  have h := masked_pattern_union_slice_approx J W dates (own i) i (univ : Finset F)
    (fun d => (pat d).tag) 1 hinj.injOn (fun d _ => hcount d) hfix
  dsimp only at h
  rw [he] at h
  simpa [J,W,dates,show (3:ℚ)^2+3=12 by norm_num] using h


/-- The common returned event uses a single physical shared hit, and one
hit of the third record. -/
noncomputable def sharedPairReturn (own shared other : Construction.Path k q) (i : Fin k)
    (F : Finset (Fin k)) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => sole own i x ∧ sole shared i x ∧ ∃ d ∈ F, sole other d x

private theorem hitAtom_ext {A : Column k q → Finset (Fin k)} {x y : Σ l,A l}
    (hL : x.1=y.1) (hV : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨l,x⟩
  rcases y with ⟨m,y⟩
  dsimp at hL hV
  subst m
  rw [Subtype.ext hV]

/-- Aggregate all pair-only return dates in one categorical comparison.
Charging a per-slice comparison error at each date would lose a constant. -/
theorem sharedPair_returns_mass_approx (hk : 0 < k) (own shared other : Construction.Path k q)
    (I F : Finset (Fin k)) (hshared : ∀ i ∈ I, shared i = own i)
    (hother : ∀ i ∈ I, other i ≠ own i)
    (hclean : ∀ d ∈ F, Function.Injective (fun j : Fin 3 => (![own,shared,other] j) d)) :
    |inventoryMass (I.biUnion (fun i => sharedPairReturn own shared other i F)) -
      (I.card:ℚ)*(F.card:ℚ)*(1/(k:ℚ))^2*(SubadditiveProphet.Schedule.w k)^
        (overlapTestCount univ ![own,shared,other]-2)| ≤ 9/(k:ℚ) := by
  classical
  let J : Finset (Fin 3) := univ
  let W : Fin 3 → Construction.Path k q := ![own,shared,other]
  let dates (_ : Fin 3) : Finset (Fin k) := univ
  let A := maskedLabels J W dates
  let atom (j : Fin 3) (h : Fin k) : Σ l, A l := MaskPattern.atom (j,h) (by simp [J,dates])
  have atom_compare (j l : Fin 3) (h t : Fin k) :
      atom j h = atom l t ↔ h=t ∧ W j h=W l t := by
    constructor
    · intro he
      exact ⟨congrArg (fun u : Σ l, A l => u.2.val) he,congrArg Sigma.fst he⟩
    · rintro ⟨rfl,he⟩
      exact hitAtom_ext he rfl
  have hown (i : I) (j : Fin 3) (h : Fin k) :
      atom j h = atom 0 i.val ↔ h=i.val ∧ j ≠ 2 := by
    rw [atom_compare]
    constructor
    · rintro ⟨rfl,he⟩
      refine ⟨rfl,?_⟩
      rintro rfl
      exact hother i.val i.property he
    · rintro ⟨rfl,hj⟩
      refine ⟨rfl,?_⟩
      fin_cases j
      · rfl
      · exact hshared i.val i.property
      · exact False.elim (hj rfl)
  have hthird (j : Fin 3) (h : Fin k) (d : F) :
      atom j h = atom 2 d.val ↔ h=d.val ∧ j=2 := by
    rw [atom_compare]
    constructor
    · rintro ⟨rfl,he⟩
      exact ⟨rfl,(hclean d.val d.property) he⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
  let tag (p : I × F) : Finset (Σ l, A l) := {atom 0 p.1.val,atom 2 p.2.val}
  have htag (p : I × F) (j : Fin 3) (h : Fin k) :
      atom j h ∈ tag p ↔ (h=p.1.val ∧ j ≠ 2) ∨ (h=p.2.val ∧ j=2) := by
    simp only [tag,mem_insert,mem_singleton,hown,hthird]
  have hcount (p : I × F) : (tag p).card = 2 :=
    card_pair fun h => (by decide : ¬ (0:Fin 3)=(2:Fin 3)) ((hthird 0 p.1.val p.2).mp h).2
  have hinj : Function.Injective tag := by
    intro d e h
    have hm₀ : atom 0 d.1.val ∈ tag e := by rw [←h]; exact mem_insert_self _ _
    have hm₂ : atom 2 d.2.val ∈ tag e := by rw [←h]; exact mem_insert_of_mem (mem_singleton_self _)
    have he₀ := ((htag e 0 d.1.val).mp hm₀).elim And.left (fun h => False.elim ((by decide : (0:Fin 3)≠2) h.2))
    have he₂ := ((htag e 2 d.2.val).mp hm₂).elim (fun h => False.elim (h.2 rfl)) And.left
    exact Prod.ext (Subtype.ext he₀) (Subtype.ext he₂)
  have hmatch (p : I × F) (x : Good k q) :
      hitReport A x = tag p ↔ sole own p.1.val x ∧ sole shared p.1.val x ∧ sole other p.2.val x := by
    constructor
    · intro h
      have hf (j : Fin 3) (t : Fin k) : x (W j t) = t ↔ (t=p.1.val ∧ j ≠ 2) ∨ (t=p.2.val ∧ j=2) := by
        change x (atom j t).1 = (atom j t).2.val ↔ _
        rw [← mem_hitReport,h,htag]
      refine ⟨?_,?_,?_⟩
      · intro t
        simpa [W] using hf 0 t
      · intro t
        simpa [W] using hf 1 t
      · intro t
        simpa [W] using hf 2 t
    · rintro ⟨h₀,h₁,h₂⟩
      ext u
      obtain ⟨j,_,hcol,_⟩ := mem_maskedLabels.mp u.2.property
      have hu : u = atom j u.2.val := hitAtom_ext hcol.symm rfl
      rw [hu,mem_hitReport,htag]
      change x (W j u.2.val) = u.2.val ↔ _
      fin_cases j
      · simpa [W] using h₀ u.2.val
      · simpa [W] using h₁ u.2.val
      · simpa [W] using h₂ u.2.val
  have he : (univ.filter fun x => hitReport A x ∈ (univ : Finset (I × F)).image tag) =
      I.biUnion (fun i => sharedPairReturn own shared other i F) := by
    ext x
    simp only [sharedPairReturn,mem_biUnion,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨p,hp⟩
      obtain ⟨h₀,h₁,h₂⟩ := (hmatch p x).mp hp.symm
      exact ⟨p.1.val,p.1.property,h₀,h₁,p.2.val,p.2.property,h₂⟩
    · rintro ⟨i,hi,h₀,h₁,d,hd,h₂⟩
      exact ⟨(⟨i,hi⟩,⟨d,hd⟩),((hmatch (⟨i,hi⟩,⟨d,hd⟩) x).mpr ⟨h₀,h₁,h₂⟩).symm⟩
  have h := masked_pattern_union_approx hk J W dates (univ : Finset (I × F)) tag 2
    hinj.injOn (fun p _ => hcount p)
  change |inventoryMass (univ.filter fun x => hitReport A x ∈ (univ : Finset (I × F)).image tag) - _| ≤ _ at h
  rw [he] at h
  simpa [J,W,dates,maskedTestCount,overlapTestCount,Fintype.card_prod,
    show (3:ℚ)^2=9 by norm_num] using h

/-- The two positive hits at a single shared return date use two physical tests. -/
theorem sharedPair_return_mass_approx (own shared other : Construction.Path k q)
    (i : Fin k) (F : Finset (Fin k)) (hshared : shared i = own i) (hother : other i ≠ own i)
    (hclean : ∀ d ∈ F, Function.Injective (fun j : Fin 3 => (![own,shared,other] j) d)) :
    |inventoryMass (sharedPairReturn own shared other i F) -
      (F.card:ℚ)*(1/(k:ℚ))^2*(SubadditiveProphet.Schedule.w k)^
        (overlapTestCount univ ![own,shared,other]-2)| ≤ 9/(k:ℚ) := by
  have hk := Nat.zero_lt_of_lt i.isLt
  simpa using sharedPair_returns_mass_approx hk own shared other {i} F
    (by simpa using hshared) (by simpa using hother) hclean

end SubadditiveProphet.Refined.ThreeRecords
