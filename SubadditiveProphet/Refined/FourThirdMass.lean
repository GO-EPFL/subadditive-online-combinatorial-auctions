import SubadditiveProphet.Refined.FourThirdRate
import SubadditiveProphet.Construction.MaskedCounts

namespace SubadditiveProphet.Refined
open Finset CommonPartition Construction Filter Topology
open scoped BigOperators

variable {k q : ℕ}

noncomputable section

private def testEmbedding (r : Construction.Path k q) : Fin k ↪ (Column k q × Fin k) :=
  ⟨fun j => (r j,j), fun _ _ h => congrArg Prod.snd h⟩

private def pathTests (r : Construction.Path k q) (dates : Finset (Fin k)) :
    Finset (Column k q × Fin k) :=
  dates.map (testEmbedding r)

private theorem mem_pathTests (r : Construction.Path k q) (dates : Finset (Fin k)) (x : Column k q × Fin k) :
    x ∈ pathTests r dates ↔ x.2 ∈ dates ∧ r x.2 = x.1 := by
  rcases x with ⟨a,j⟩
  simp only [pathTests,Finset.mem_map,testEmbedding,Function.Embedding.coeFn_mk,Prod.mk.injEq]
  exact ⟨fun ⟨d,hd,ha,he⟩ => he ▸ ⟨hd,ha⟩,fun ⟨hj,ha⟩ => ⟨j,hj,ha,rfl⟩⟩

private theorem pathTests_card (r : Construction.Path k q) (dates : Finset (Fin k)) :
    (pathTests r dates).card = dates.card := card_map _

@[simp] private theorem pathTests_empty (r : Construction.Path k q) :
    pathTests r ∅ = ∅ := by simp [pathTests]

private theorem pathTests_inter_card (r s : Construction.Path k q) (D E : Finset (Fin k)) :
    (pathTests r D ∩ pathTests s E).card =
      pairCoincidenceCount r s (D ∩ E) := by
  classical
  unfold pairCoincidenceCount
  have h : pathTests r D ∩ pathTests s E =
      pathTests r ((D ∩ E).filter (fun j => r j = s j)) := by
    ext ⟨l,j⟩
    simp only [mem_inter,mem_pathTests,mem_filter]
    constructor
    · exact fun ⟨⟨hD,hr⟩,⟨hE,hs⟩⟩ => ⟨⟨⟨hD,hE⟩,hr.trans hs.symm⟩,hr⟩
    · exact fun ⟨⟨⟨hD,hE⟩,hEq⟩,hr⟩ => ⟨⟨hD,hr⟩,⟨hE,hEq.symm.trans hr⟩⟩
  rw [h,pathTests_card]

private def maskedTests {ι : Type} (J : Finset ι) (W : ι → Construction.Path k q)
    (dates : ι → Finset (Fin k)) : Finset (Column k q × Fin k) :=
  J.biUnion fun j => pathTests (W j) (dates j)

private theorem maskedTests_card {ι : Type} (J : Finset ι) (W : ι → Construction.Path k q)
    (dates : ι → Finset (Fin k)) : (maskedTests J W dates).card = maskedTestCount J W dates := by
  classical
  let fiber (h : Fin k) := ((J.filter fun j => h ∈ dates j).image (fun j => W j h)).map
    (show Column k q ↪ Column k q × Fin k from ⟨fun l => (l,h),fun _ _ e => congrArg Prod.fst e⟩)
  have hF (h : Fin k) (x : Column k q × Fin k) :
      x ∈ fiber h ↔ x.2 = h ∧ x ∈ maskedTests J W dates := by
    rcases x with ⟨l,i⟩
    simp only [fiber,Finset.mem_map,Function.Embedding.coeFn_mk,Prod.mk.injEq,maskedTests,
      mem_biUnion,mem_pathTests,mem_image,mem_filter]
    constructor
    · rintro ⟨c,⟨j,⟨hj,hd⟩,rfl⟩,hl,rfl⟩
      exact ⟨rfl,j,hj,hd,hl⟩
    · rintro ⟨rfl,j,hj,hd,hl⟩
      exact ⟨W j i,⟨j,⟨hj,hd⟩,rfl⟩,hl,rfl⟩
  have hb : univ.biUnion fiber = maskedTests J W dates := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,hF]
    exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨x.2,rfl,h⟩⟩
  rw [← hb,card_biUnion]
  · simp [fiber, maskedTestCount]
  · intro a _ b _ hab
    exact disjoint_left.mpr fun x hx hy => hab (((hF _ _).mp hx).1.symm.trans ((hF _ _).mp hy).1)

private def thirdMasks (i : Fin k) (left right : Bool) : Fin 4 → Finset (Fin k) :=
  ![Iio i, (if left then univ else ∅), (if right then univ else ∅), univ]

private def thirdMaskEvents (own r s t : Construction.Path k q) (i : Fin k) (left right : Bool) :
    Finset (Good k q) :=
  maskedMissOnSlice (univ : Finset (Fin 4)) ![own,r,s,t] (thirdMasks i left right) (own i) i

private theorem mem_thirdMaskEvents (own r s t : Construction.Path k q) (i : Fin k) (left right : Bool)
    (x : Good k q) :
    x ∈ thirdMaskEvents own r s t i left right ↔
      x (own i) = i ∧ predecessors own i x ∧ misses t x ∧
        (left = true → misses r x) ∧ (right = true → misses s x) := by
  unfold thirdMaskEvents
  simp only [maskedMissOnSlice,mem_filter,mem_slice]
  apply and_congr_right
  intro _
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      exact h 0 (mem_univ _) j (by simpa [thirdMasks] using hj)
    · intro j
      exact h 3 (mem_univ _) j (by simp [thirdMasks])
    · intro hl j
      exact h 1 (mem_univ _) j (by simp [thirdMasks,hl])
    · intro hr j
      exact h 2 (mem_univ _) j (by simp [thirdMasks,hr])
  · rintro ⟨h₀,ht,hl,hr⟩ j _ d hd
    fin_cases j
    · exact h₀ d (by simpa [thirdMasks] using hd)
    · cases left
      · simp [thirdMasks] at hd
      · exact hl rfl d
    · cases right
      · simp [thirdMasks] at hd
      · exact hr rfl d
    · exact ht d

/-- Goods gained by adding a third rival to a two-rival menu piece. -/
def thirdRivalIncrement (own r s t : Construction.Path k q) (i : Fin k) : Finset (Good k q) :=
  (thirdMaskEvents own r s t i false false) \
    (thirdMaskEvents own r s t i true false ∪ thirdMaskEvents own r s t i false true)

theorem mem_thirdRivalIncrement (own r s t : Construction.Path k q) (i : Fin k) (x : Good k q) :
    x ∈ thirdRivalIncrement own r s t i ↔
      x (own i) = i ∧ predecessors own i x ∧ misses t x ∧ ¬ misses r x ∧ ¬ misses s x := by
  simp [thirdRivalIncrement,mem_thirdMaskEvents]
  tauto

private theorem thirdIncrement_card_formula (own r s t : Construction.Path k q) (i : Fin k) :
    (sliceMass i (own i) (thirdRivalIncrement own r s t i) : ℝ) =
      (sliceMass i (own i) (thirdMaskEvents own r s t i false false) : ℝ) -
      (sliceMass i (own i) (thirdMaskEvents own r s t i true false) : ℝ) -
      (sliceMass i (own i) (thirdMaskEvents own r s t i false true) : ℝ) +
      (sliceMass i (own i) (thirdMaskEvents own r s t i true true) : ℝ) := by
  classical
  let A := thirdMaskEvents own r s t i false false
  let B := thirdMaskEvents own r s t i true false
  let C := thirdMaskEvents own r s t i false true
  have hsub : B ∪ C ⊆ A := by
    intro x hx
    simp [A,B,C,mem_thirdMaskEvents] at hx ⊢
    tauto
  have hEq : B ∩ C = thirdMaskEvents own r s t i true true := by
    ext x
    simp [B,C,mem_thirdMaskEvents]
    tauto
  have hcard := card_sdiff_add_card_eq_card hsub
  have hmerge := card_union_add_card_inter B C
  rw [hEq] at hmerge
  unfold thirdRivalIncrement sliceMass
  push_cast
  have hc : ((A \ (B ∪ C)).card:ℝ) + ((B ∪ C).card:ℝ) = A.card := by exact_mod_cast hcard
  have hb : ((B ∪ C).card:ℝ) + ((thirdMaskEvents own r s t i true true).card:ℝ) = B.card+C.card := by
    exact_mod_cast hmerge
  rw [← sub_div,← sub_div,← add_div]
  congr 1
  change ((A \ (B ∪ C)).card:ℝ) = (A.card:ℝ)-B.card-C.card+(thirdMaskEvents own r s t i true true).card
  linarith only [hc,hb]

private theorem maskTests_formula (own r s t : Construction.Path k q) (i : Fin k) (left right : Bool) :
    maskedTests (univ : Finset (Fin 4)) ![own,r,s,t] (thirdMasks i left right) =
      (pathTests own (Iio i) ∪ pathTests t univ) ∪
        (if left then pathTests r univ else ∅) ∪ (if right then pathTests s univ else ∅) := by
  classical
  ext x
  simp only [maskedTests,mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j <;> cases left <;> cases right <;> simp_all [thirdMasks]
  · intro h
    rcases h with (h | h) | h
    · rcases h with h|h
      · exact ⟨0,by simpa [thirdMasks] using h⟩
      · exact ⟨3,by simpa [thirdMasks] using h⟩
    · cases left
      · simp at h
      · exact ⟨1,by simpa [thirdMasks] using h⟩
    · cases right
      · simp at h
      · exact ⟨2,by simpa [thirdMasks] using h⟩

private theorem remainingTests_lower (own r t : Construction.Path k q) (i : Fin k) :
    k ≤ (pathTests r univ \ (pathTests own (Iio i) ∪ pathTests t univ)).card +
      pairCoincidenceCount r own univ + pairCoincidenceCount r t univ := by
  classical
  let A := pathTests r univ
  let B := pathTests own (Iio i)
  let C := pathTests t univ
  have hA : A.card = k := by simp [A,pathTests_card]
  have hcap : (A ∩ (B ∪ C)).card ≤ (A ∩ B).card + (A ∩ C).card := by
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  have hini : (A ∩ B).card ≤ pairCoincidenceCount r own univ := by
    have h := card_le_card (show A ∩ B ⊆ A ∩ pathTests own univ by
      intro x hx
      refine mem_inter.mpr ⟨(mem_inter.mp hx).1,?_⟩
      have hB := (mem_pathTests own _ x).mp (mem_inter.mp hx).2
      exact (mem_pathTests own _ x).mpr ⟨mem_univ _,hB.2⟩)
    simpa [A,pathTests_inter_card] using h
  have hfor : (A ∩ C).card = pairCoincidenceCount r t univ := by
    simp [A,C,pathTests_inter_card]
  have h := card_sdiff_add_card_inter A (B ∪ C)
  change k ≤ (A \ (B ∪ C)).card + pairCoincidenceCount r own univ + pairCoincidenceCount r t univ
  omega

private theorem analytic_gain {A B C U k : ℕ} (hk : (0:ℝ) < k)
    {z s : ℝ} (hA : (A:ℝ)/k ≤ 1+s)
    (hB : 1-2*z ≤ (B:ℝ)/k) (hC : 1-2*z ≤ (C:ℝ)/k) (hU : U ≤ A+B+C) :
    r*Real.exp (-s)*thirdMass z ≤
      Real.exp (-(A:ℝ)/k) - Real.exp (-((A+B:ℕ):ℝ)/k) -
        Real.exp (-((A+C:ℕ):ℝ)/k) + Real.exp (-(U:ℝ)/k) := by
  let a := Real.exp (-(A:ℝ)/k)
  let b := Real.exp (-(B:ℝ)/k)
  let c := Real.exp (-(C:ℝ)/k)
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hk.le)
  have hc : c ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hk.le)
  have hab : Real.exp (-((A+B:ℕ):ℝ)/k) = a*b := by
    simp only [a,b,Nat.cast_add]
    rw [← Real.exp_add]
    congr 1
    ring
  have hac : Real.exp (-((A+C:ℕ):ℝ)/k) = a*c := by
    simp only [a,c,Nat.cast_add]
    rw [← Real.exp_add]
    congr 1
    ring
  have habc : a*b*c ≤ Real.exp (-(U:ℝ)/k) := by
    simp only [a,b,c,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hU' : (U:ℝ) ≤ (A:ℝ)+B+C := by exact_mod_cast hU
    have h := div_le_div_of_nonneg_right (neg_le_neg hU') hk.le
    simpa only [neg_add,add_div] using h
  have ha : r*Real.exp (-s) ≤ a := by
    unfold a r
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hA])
  have hB' : b ≤ Real.exp (2*z-1) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hC' : c ≤ Real.exp (2*z-1) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  let v := max 0 (1-Real.exp (2*z-1))
  have hbl : v ≤ 1-b := max_le (sub_nonneg.mpr hb) (sub_le_sub_left hB' _)
  have hcl : v ≤ 1-c := max_le (sub_nonneg.mpr hc) (sub_le_sub_left hC' _)
  have hmul := mul_le_mul hbl hcl (le_max_left _ _) (sub_nonneg.mpr hb)
  unfold thirdMass
  change r*Real.exp (-s)*v^2 ≤ _
  rw [pow_two,hab,hac]
  calc
    _ ≤ a*((1-b)*(1-c)) := mul_le_mul ha hmul (mul_nonneg (le_max_left _ _) (le_max_left _ _))
      (Real.exp_pos _).le
    _ ≤ a-a*b-a*c+Real.exp (-(U:ℝ)/k) := by linarith only [habc,show a*((1-b)*(1-c)) = a-a*b-a*c+a*b*c by ring]

/-- A uniform finite-market estimate for the extra mass from the third rival.
Only four masked all-miss comparisons are needed. -/
theorem uniform_thirdRivalIncrement_lower :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (q : ℕ) (own r₁ r₂ r₃ : Construction.Path k q) (i : Fin k)
        (z : ℝ), r₁ i ≠ own i → r₂ i ≠ own i → r₃ i ≠ own i →
        ∀ (_ : (pairCoincidenceCount r₁ own univ : ℝ)/k ≤ z)
          (_ : (pairCoincidenceCount r₂ own univ : ℝ)/k ≤ z)
          (_ : (pairCoincidenceCount r₁ r₃ univ : ℝ)/k ≤ z)
          (_ : (pairCoincidenceCount r₂ r₃ univ : ℝ)/k ≤ z),
        r*Real.exp (-(i.val:ℝ)/k)*thirdMass z-e k ≤
          (sliceMass i (own i) (thirdRivalIncrement own r₁ r₂ r₃ i) : ℝ) := by
  classical
  obtain ⟨err,herr,hUniform⟩ := uniform_maskedMissOnSlice_limit (ι := Fin 4) 4
  refine ⟨fun k => 4*err k,by simpa using herr.const_mul 4,?_⟩
  filter_upwards [hUniform] with k hk q own r₁ r₂ r₃ i z hr₁ hr₂ hr₃ h₁ h₂ h₃ h₄
  let tests := (pathTests own (Iio i) ∪ pathTests r₃ univ)
  let res₁ := pathTests r₁ univ \ tests
  let res₂ := pathTests r₂ univ \ tests
  have hkpos : (0:ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hbound (l b : Bool) :
      |(sliceMass i (own i) (thirdMaskEvents own r₁ r₂ r₃ i l b) : ℝ) -
       Real.exp (-(maskedTestCount (univ : Finset (Fin 4)) ![own,r₁,r₂,r₃] (thirdMasks i l b):ℝ)/k)| ≤
         err k := by
    apply hk q _ _ _ _ _ (by simp)
    intro j _
    fin_cases j
    · simp [thirdMasks]
    · simp [thirdMasks,hr₁]
    · simp [thirdMasks,hr₂]
    · simp [thirdMasks,hr₃]
  have hrepr₀ : maskedTestCount (univ : Finset (Fin 4)) ![own,r₁,r₂,r₃] (thirdMasks i false false) =
      tests.card := by
    rw [← maskedTests_card,maskTests_formula]
    simp [tests]
  have hrepr₁ : maskedTestCount (univ : Finset (Fin 4)) ![own,r₁,r₂,r₃] (thirdMasks i true false) =
      tests.card+res₁.card := by
    rw [← maskedTests_card,maskTests_formula]
    have h := card_sdiff_add_card_eq_card (show (tests : Finset (Column k q × Fin k)) ⊆ tests ∪ pathTests r₁ univ from subset_union_left)
    have he : (tests ∪ pathTests r₁ univ) \ tests = res₁ := by
      ext x
      simp only [res₁,Finset.mem_sdiff,mem_union]
      tauto
    rw [he] at h
    simpa [tests,add_comm res₁.card tests.card] using h.symm
  have hrepr₂ : maskedTestCount (univ : Finset (Fin 4)) ![own,r₁,r₂,r₃] (thirdMasks i false true) =
      tests.card+res₂.card := by
    rw [← maskedTests_card,maskTests_formula]
    have h := card_sdiff_add_card_eq_card (show (tests : Finset (Column k q × Fin k)) ⊆ tests ∪ pathTests r₂ univ from subset_union_left)
    have he : (tests ∪ pathTests r₂ univ) \ tests = res₂ := by
      ext x
      simp only [res₂,Finset.mem_sdiff,mem_union]
      tauto
    rw [he] at h
    simpa [tests,add_comm res₂.card tests.card] using h.symm
  have hU : maskedTestCount (univ : Finset (Fin 4)) ![own,r₁,r₂,r₃] (thirdMasks i true true) ≤
      tests.card+res₁.card+res₂.card := by
    rw [← maskedTests_card,maskTests_formula]
    have hEq : tests ∪ pathTests r₁ univ ∪ pathTests r₂ univ = tests ∪ res₁ ∪ res₂ := by
      ext x
      simp only [res₁,res₂,mem_union,Finset.mem_sdiff]
      tauto
    simp only [if_true,tests] at hEq ⊢
    rw [hEq]
    exact (card_union_le _ _).trans (add_le_add_left (card_union_le _ _) _)
  have hA : (tests.card:ℝ)/k ≤ 1+(i.val:ℝ)/k := by
    rw [← div_self hkpos.ne',← add_div]
    apply div_le_div_of_nonneg_right _ hkpos.le
    have h := card_union_le (pathTests own (Iio i)) (pathTests r₃ univ)
    simp only [pathTests_card,Fin.card_Iio,card_univ,Fintype.card_fin] at h
    simpa only [tests,Nat.cast_add,add_comm (k:ℝ)] using (Nat.cast_le (α := ℝ)).mpr h
  have hRemaining (r : Construction.Path k q)
      (h₁ : (pairCoincidenceCount r own univ : ℝ)/k ≤ z)
      (h₃ : (pairCoincidenceCount r r₃ univ : ℝ)/k ≤ z) :
      1-2*z ≤ ((pathTests r univ \ tests).card:ℝ)/k := by
    have h := remainingTests_lower own r r₃ i
    have hn : (k:ℝ) ≤ ((pathTests r univ \ tests).card:ℝ)+
      (pairCoincidenceCount r own univ : ℝ)+(pairCoincidenceCount r r₃ univ : ℝ) := by exact_mod_cast h
    have hd := div_le_div_of_nonneg_right hn hkpos.le
    rw [div_self hkpos.ne',add_div,add_div] at hd
    linarith only [hd,h₁,h₃]
  have hgain := analytic_gain hkpos hA (hRemaining r₁ h₁ h₃) (hRemaining r₂ h₂ h₄) hU
  have h0 := (abs_le.mp (hbound false false)).1
  have h1 := (abs_le.mp (hbound true false)).2
  have h2 := (abs_le.mp (hbound false true)).2
  have h3 := (abs_le.mp (hbound true true)).1
  rw [hrepr₀] at h0
  rw [hrepr₁] at h1
  rw [hrepr₂] at h2
  rw [thirdIncrement_card_formula]
  dsimp only [res₁,res₂] at h1 h2
  simp only [neg_div] at hgain h0 h1 h2 h3 ⊢
  linarith only [hgain,h0,h1,h2,h3]

end
end SubadditiveProphet.Refined
