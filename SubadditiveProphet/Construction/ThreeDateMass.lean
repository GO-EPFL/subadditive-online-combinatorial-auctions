import SubadditiveProphet.Construction.MaskedOverlap
import SubadditiveProphet.Construction.MaskedCounts
import SubadditiveProphet.Construction.OverlapEvents

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests
open scoped BigOperators
noncomputable section

variable {k q : ℕ} {ι γ : Type}

def hitReport (A : Column k q → Finset (Fin k)) (x : Good k q) : Finset (Σ l, A l) :=
  sigmaHitsEquiv (fun l => observedHits (A l) (x l))

@[simp] theorem mem_hitReport (A : Column k q → Finset (Fin k)) (x : Good k q)
    (a : Σ l, A l) : a ∈ hitReport A x ↔ x a.1 = a.2.val := by
  simp [hitReport,sigmaHitsEquiv,mem_sigma,eq_comm]

private theorem expect_patternIndicator (S : Finset (Good k q)) :
    (𝔼 x, saleIndicator S x) = inventoryMass S := by
  simp only [Fintype.expect_eq_sum_div_card,saleIndicator_sum,inventoryMass]

private theorem pattern_expectation {α : Type} [Fintype α] [DecidableEq α] (p : ℚ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (P : Finset γ) (tag : γ → Finset α) (b : ℕ)
    (hinj : Set.InjOn tag P) (hcard : ∀ j ∈ P, (tag j).card=b) :
    (independentHits p hp hp').expect (fun x => if x ∈ P.image tag then (1:ℚ) else 0) =
      (P.card:ℚ)*p^b*(1-p)^(Fintype.card α-b) := by
  classical
  unfold Law.expect
  simp only [mul_ite,mul_one,mul_zero]
  rw [sum_ite_mem,univ_inter]
  calc
    _ = ∑ _ ∈ P.image tag, p^b*(1-p)^(Fintype.card α-b) := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      simp [independentHits,independent,hcard j hj]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_image_of_injOn hinj]; ring

/-- All patterns are compared in one categorical-to-independent replacement.
The error depends on the number of paths, irrespective of how many date
tuples are selected. -/
theorem masked_pattern_union_approx (hk : 0 < k) (J : Finset ι) (W : ι → Path k q)
    (dates : ι → Finset (Fin k)) (P : Finset γ)
    (tag : γ → Finset (Σ l, maskedLabels J W dates l)) (b : ℕ)
    (hinj : Set.InjOn tag P) (hcard : ∀ j ∈ P, (tag j).card=b) :
    let A := maskedLabels J W dates
    let goods := univ.filter fun x : Good k q => hitReport A x ∈ P.image tag
    |inventoryMass goods-(P.card:ℚ)*(1/(k:ℚ))^b*(Schedule.w k)^(maskedTestCount J W dates-b)| ≤
      (J.card:ℚ)^2/k := by
  classical
  let A := maskedLabels J W dates
  let goods := univ.filter fun x : Good k q => hitReport A x ∈ P.image tag
  let f (t : Finset (Σ l, A l)) : ℚ := if t ∈ P.image tag then 1 else 0
  have hf x : f x ∈ Set.Icc 0 1 := by unfold f; split_ifs <;> norm_num
  have he := categorical_columns_expect_error hk A f hf
  have hn : Fintype.card (Σ l, A l) = maskedTestCount J W dates := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_coe] using sum_maskedLabels_card J W dates
  have hC : (categoricalColumns hk A).expect f = inventoryMass goods := by
    unfold categoricalColumns
    rw [Law.expect_pushforward,uniform_columns_expect,← expect_patternIndicator]
    apply expect_congr rfl
    intro x _
    simp [f,goods,saleIndicator,hitReport]
  have hP : ∀ (hp : 0 ≤ 1/(k:ℚ)) (hp' : 1/(k:ℚ) ≤ 1),
      (independentHits (1/(k:ℚ)) hp hp').expect f =
        (P.card:ℚ)*(1/(k:ℚ))^b*(Schedule.w k)^(maskedTestCount J W dates-b) := by
    intro hp hp'
    rw [show f=(fun t => if t ∈ P.image tag then 1 else 0) from rfl,
      pattern_expectation _ hp hp' P tag b hinj hcard,hn,Schedule.w]
  dsimp only at he ⊢
  rw [hC,hP] at he
  exact he.trans (columnError_le hk A (maskedLabels_card_le J W dates)
    (by rw [sum_maskedLabels_card]; simpa [Nat.mul_comm] using maskedTestCount_le J W dates))

private theorem report_freeze_eq {A : Column k q → Finset (Fin k)}
    {col : Column k q} {i : Fin k} (hi : i ∉ A col) {x : Good k q} (hx : x col ∉ A col) :
    hitReport A (freeze col i x) = hitReport A x := by
  ext a
  simp only [mem_hitReport]
  by_cases hl : a.1=col
  · obtain ⟨l,j,hj⟩ := a
    change l=col at hl
    subst l
    rw [show freeze col i x col = i from Function.update_self ..]
    exact ⟨fun h => False.elim (hi (h.symm ▸ hj)),fun h => False.elim (hx (h.symm ▸ hj))⟩
  · exact iff_of_eq (by rw [freeze,Function.update_of_ne hl])

private theorem colMass (col : Column k q) (A : Finset (Fin k)) :
    inventoryMass (univ.filter fun x : Good k q => x col ∈ A) = (A.card:ℚ)/k := by
  have he : (univ.filter fun x : Good k q => x col ∈ A) = A.biUnion (slice col) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_slice]
    exact ⟨fun h => ⟨x col,h,rfl⟩,fun ⟨i,hi,he⟩ => he.symm ▸ hi⟩
  rw [he,inventoryMass,card_biUnion (fun a _ b _ hab => slices_disjoint col hab),Nat.cast_sum,sum_div]
  rw [show (∑ i ∈ A, (((slice col i).card:ℚ)/Fintype.card (Good k q))) =
      ∑ _i ∈ A, (1/(k:ℚ)) from sum_congr rfl (fun i _ => slice_inventoryMass i col)]
  rw [sum_const,nsmul_eq_mul,mul_one_div]

/-- A fixed slice changes the probability of a masked pattern union by at
most one further column's hit probability. The estimate does not require
each selected hit to avoid the fixed column. -/
theorem masked_pattern_union_slice_approx (J : Finset ι) (W : ι → Path k q)
    (dates : ι → Finset (Fin k)) (col : Column k q) (i : Fin k) (P : Finset γ)
    (tag : γ → Finset (Σ l, maskedLabels J W dates l)) (b : ℕ)
    (hinj : Set.InjOn tag P) (hcard : ∀ j ∈ P, (tag j).card=b)
    (hfixed : i ∉ maskedLabels J W dates col) :
    let A := maskedLabels J W dates
    let goods := (slice col i).filter fun x => hitReport A x ∈ P.image tag
    |sliceMass i col goods-(P.card:ℚ)*(1/(k:ℚ))^b*(Schedule.w k)^(maskedTestCount J W dates-b)| ≤
      ((J.card:ℚ)^2+J.card)/k := by
  classical
  let A := maskedLabels J W dates
  let f (x : Good k q) : ℚ := if hitReport A x ∈ P.image tag then 1 else 0
  let ψ (x : Good k q) : ℚ := if x col ∈ A col then 1 else 0
  let goods := (slice col i).filter fun x => hitReport A x ∈ P.image tag
  let allGoods := univ.filter fun x : Good k q => hitReport A x ∈ P.image tag
  have hk : 0 < k := i.isLt.pos
  have hDirect := masked_pattern_union_approx hk J W dates P tag b hinj hcard
  have hSlice : sliceMass i col goods = (𝔼 x, f (freeze col i x)) := by
    rw [expect_freeze]
    unfold sliceMass
    rw [expect_eq_sum_div_card]
    apply congrArg (fun z : ℚ => z/(slice col i).card)
    change (goods.card:ℚ) = ∑ x ∈ slice col i,
      if hitReport (maskedLabels J W dates) x ∈ P.image tag then (1:ℚ) else 0
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hAll : inventoryMass allGoods = (𝔼 x, f x) := by
    rw [← expect_patternIndicator]
    apply expect_congr rfl
    intro x _
    simp [saleIndicator,allGoods,f]
  have hψ : (𝔼 x, ψ x)=(A col).card/(k:ℚ) := by
    rw [← colMass col (A col),← expect_patternIndicator]
    apply expect_congr rfl
    intro x _
    simp [saleIndicator,ψ]
  have hp (x : Good k q) : |f (freeze col i x)-f x| ≤ ψ x := by
    by_cases hx : x col ∈ A col
    · simp only [ψ,if_pos hx,f]
      split_ifs <;> norm_num
    · have he := report_freeze_eq (A := A) hfixed hx
      unfold f
      rw [he]
      simp [ψ,hx]
  have hf : |sliceMass i col goods-inventoryMass allGoods| ≤ (J.card:ℚ)/k := by
    rw [hSlice,hAll,← expect_sub_distrib]
    apply (abs_expect_le _ _).trans
    apply (expect_le_expect fun x _ => hp x).trans
    rw [hψ]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (maskedLabels_card_le J W dates col)) (Nat.cast_nonneg k)
  dsimp only at hDirect ⊢
  refine (abs_sub_le _ (inventoryMass allGoods) _).trans ?_
  rw [add_div]
  exact (add_le_add hf hDirect).trans_eq (by ring)

/-- A positive test may not coincide with a test on another path at its date.
Miss tests can coincide freely. -/
structure MaskPattern (J : Finset ι) (W : ι → Path k q) (dates : ι → Finset (Fin k)) where
  hits : Finset (ι × Fin k)
  active : ∀ p ∈ hits, p.1 ∈ J ∧ p.2 ∈ dates p.1
  exclusive : ∀ p ∈ hits, ∀ j ∈ J, p.2 ∈ dates j → W j p.2=W p.1 p.2 → j=p.1

namespace MaskPattern
variable {J : Finset ι} {W : ι → Path k q} {dates : ι → Finset (Fin k)}

def atom (p : ι × Fin k) (hp : p.1 ∈ J ∧ p.2 ∈ dates p.1) : Σ l, maskedLabels J W dates l :=
  ⟨W p.1 p.2,⟨p.2,mem_maskedLabels.mpr ⟨p.1,hp.1,rfl,hp.2⟩⟩⟩

def tag (P : MaskPattern J W dates) : Finset (Σ l, maskedLabels J W dates l) :=
  P.hits.attach.image (fun p => atom p.val (P.active p.val p.property))

def Matches (P : MaskPattern J W dates) (x : Good k q) : Prop :=
  ∀ j ∈ J, ∀ h ∈ dates j, x (W j h) = h ↔ (j,h) ∈ P.hits

private theorem atom_ext {A : Column k q → Finset (Fin k)} {x y : Σ l,A l}
    (hL : x.1=y.1) (hV : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨l,x⟩
  rcases y with ⟨m,y⟩
  dsimp at hL hV
  subst m
  rw [Subtype.ext hV]

private theorem physical_test_eq (P : MaskPattern J W dates) {p q₀ : ι × Fin k}
    (hp : p.1 ∈ J ∧ p.2 ∈ dates p.1) (hq : q₀ ∈ P.hits)
    (h : atom (W := W) p hp = atom (W := W) q₀ (P.active q₀ hq)) : p=q₀ := by
  rcases p with ⟨j,i⟩
  rcases q₀ with ⟨l,t⟩
  have hdate : i=t := congrArg (fun a : Σ l,maskedLabels J W dates l => a.2.val) h
  have hcol : W j i=W l t := congrArg Sigma.fst h
  subst t
  exact Prod.ext (P.exclusive (l,i) hq j hp.1 hp.2 hcol) rfl

theorem tag_card (P : MaskPattern J W dates) : P.tag.card = P.hits.card := by
  unfold tag
  rw [card_image_of_injective _ (fun a b he =>
    Subtype.ext (physical_test_eq P (P.active a.val a.property) b.property he)),card_attach]

theorem atom_mem_tag {p : ι × Fin k} (hp : p.1 ∈ J ∧ p.2 ∈ dates p.1) (P : MaskPattern J W dates) :
    atom p hp ∈ P.tag ↔ p ∈ P.hits := by
  unfold tag
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    rw [physical_test_eq P hp u.property hu.symm]
    exact u.property
  · intro h
    exact mem_image.mpr ⟨⟨p,h⟩,mem_attach _ _,rfl⟩

theorem tag_injective : Function.Injective (tag (J := J) (W := W) (dates := dates)) := by
  intro P Q h
  have he : P.hits=Q.hits := by
    ext p
    constructor
    · intro hp
      have h₁ := (atom_mem_tag (P.active p hp) P).mpr hp
      rw [h] at h₁
      exact (atom_mem_tag (P.active p hp) Q).mp h₁
    · intro hp
      have h₁ := (atom_mem_tag (Q.active p hp) Q).mpr hp
      rw [←h] at h₁
      exact (atom_mem_tag (Q.active p hp) P).mp h₁
  cases P
  cases Q
  cases he
  rfl

theorem hitReport_eq_tag (P : MaskPattern J W dates) (x : Good k q) :
    hitReport (maskedLabels J W dates) x = P.tag ↔ P.Matches x := by
  constructor
  · intro h j hj i hi
    let a := atom (W := W) (j,i) ⟨hj,hi⟩
    change x a.1 = a.2.val ↔ (j,i) ∈ P.hits
    rw [← mem_hitReport (a := a),h]
    exact atom_mem_tag ⟨hj,hi⟩ P
  · intro h
    ext a
    obtain ⟨j,hj,he,hi⟩ := mem_maskedLabels.mp a.2.property
    have he' : a=atom (j,a.2.val) ⟨hj,hi⟩ := atom_ext he.symm rfl
    rw [he',atom_mem_tag,mem_hitReport]
    exact h _ hj _ hi

end MaskPattern

def threeDatesAdded {k q : ℕ} (own r s : Path k q) (i : Fin k) (F : Finset (Fin k × Fin k)) : Finset (Good k q) := by
  classical
  exact (slice (own i) i).filter fun x => predecessors own i x ∧
    ∃ p ∈ F, sole r p.1 x ∧ sole s p.2 x

/-- The additional .twoDates part, with the two selected hits at clean dates. -/
theorem threeDates_added_mass_approx (own r s : Path k q) (i : Fin k) (F : Finset (Fin k × Fin k))
    (hr : r i ≠ own i) (hs : s i ≠ own i)
    (clean : ∀ p ∈ F, (Function.Injective fun j : Fin 3 => (![own,r,s] j) p.1) ∧
      (Function.Injective fun j : Fin 3 => (![own,r,s] j) p.2)) :
    |sliceMass i (own i) (threeDatesAdded own r s i F) -
      (F.card:ℚ)*(1/(k:ℚ))^2*(Schedule.w k)^(prefixTwoRivalCount own r s i-2)| ≤ 12/(k:ℚ) := by
  classical
  let J : Finset (Fin 3) := univ
  let W : Fin 3 → Path k q := ![own,r,s]
  let dates : Fin 3 → Finset (Fin k) := ![Iio i,univ,univ]
  let pat (p : F) : MaskPattern J W dates :=
    ⟨{(1,p.val.1),(2,p.val.2)}, by
      intro a ha
      rcases mem_insert.mp ha with rfl | h
      · simp [J,dates]
      · rw [mem_singleton.mp h]
        simp [J,dates], by
      intro a ha j _ _ he
      rcases mem_insert.mp ha with rfl | h
      · exact (clean p.val p.property).1 he
      · rw [mem_singleton.mp h] at he ⊢
        exact (clean p.val p.property).2 he⟩
  have hinj : Function.Injective (fun p : F => (pat p).tag) := by
    intro p q₀ h
    have hp := congrArg MaskPattern.hits (MaskPattern.tag_injective h)
    change ({(1,p.val.1),(2,p.val.2)} : Finset (Fin 3 × Fin k)) = {(1,q₀.val.1),(2,q₀.val.2)} at hp
    have h₁ : ((1:Fin 3),p.val.1) ∈ ({(1,q₀.val.1),(2,q₀.val.2)} : Finset (Fin 3 × Fin k)) := by rw [←hp]; simp
    have h₂ : ((2:Fin 3),p.val.2) ∈ ({(1,q₀.val.1),(2,q₀.val.2)} : Finset (Fin 3 × Fin k)) := by rw [←hp]; simp
    simp at h₁ h₂
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hcount (p : F) : (pat p).tag.card = 2 := by
    rw [MaskPattern.tag_card]
    change ({(1,p.val.1),(2,p.val.2)} : Finset (Fin 3 × Fin k)).card = 2
    exact card_pair (fun h => (by decide : ¬(1:Fin 3)=2) (congrArg Prod.fst h))
  have hfix : i ∉ maskedLabels J W dates (own i) := by
    intro hh
    obtain ⟨j,_,hcol,hj⟩ := mem_maskedLabels.mp hh
    fin_cases j
    · simp [dates] at hj
    · exact hr hcol
    · exact hs hcol
  have ha (p : F) (x : Good k q) : (pat p).Matches x ↔
      predecessors own i x ∧ sole r p.val.1 x ∧ sole s p.val.2 x := by
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have hh := h 0 (mem_univ _) j (mem_Iio.mpr hj)
        simpa [W,pat] using hh
      · intro j
        simpa [W,pat] using h 1 (mem_univ _) j (mem_univ j)
      · intro j
        simpa [W,pat] using h 2 (mem_univ _) j (mem_univ j)
    · intro h j _ d hd
      fin_cases j
      · simpa [W,pat] using (iff_false_intro (h.1 d (mem_Iio.mp hd)))
      · simpa [W,pat] using h.2.1 d
      · simpa [W,pat] using h.2.2 d
  have he : ((slice (own i) i).filter fun x => hitReport (maskedLabels J W dates) x ∈
      (univ : Finset F).image (fun p => (pat p).tag)) = threeDatesAdded own r s i F := by
    ext x
    simp only [threeDatesAdded,mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨hx,p,hp⟩
      have hh := (ha p x).mp ((MaskPattern.hitReport_eq_tag (pat p) x).mp hp.symm)
      exact ⟨hx,hh.1,p.val,p.property,hh.2⟩
    · rintro ⟨hx,hp,p,hm,hs₁,hs₂⟩
      exact ⟨hx,⟨p,hm⟩,((MaskPattern.hitReport_eq_tag (pat ⟨p,hm⟩) x).mpr
        ((ha ⟨p,hm⟩ x).mpr ⟨hp,hs₁,hs₂⟩)).symm⟩
  have h := masked_pattern_union_slice_approx J W dates (own i) i (univ : Finset F)
    (fun p => (pat p).tag) 2 hinj.injOn (fun p _ => hcount p) hfix
  dsimp only at h
  rw [he] at h
  simpa [J,W,dates,prefixTwoRivalCount,show (3:ℚ)^2+3=12 by norm_num] using h

def soleTripleGoods (W : Fin 3 → Path k q) (F : Finset (Fin 3 → Fin k)) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∃ p ∈ F, ∀ j, sole (W j) (p j) x

/-- The shared all-hit return for a family of clean sole-hit triples. -/
theorem soleTriple_mass_approx (hk : 0 < k) (W : Fin 3 → Path k q) (F : Finset (Fin 3 → Fin k))
    (clean : ∀ p ∈ F, ∀ j, Function.Injective (fun l => W l (p j))) :
    |inventoryMass (soleTripleGoods W F)-(F.card:ℚ)*(1/(k:ℚ))^3*
      (Schedule.w k)^(overlapTestCount univ W-3)| ≤ 9/(k:ℚ) := by
  classical
  let J : Finset (Fin 3) := univ
  let D (_ : Fin 3) : Finset (Fin k) := univ
  let pat (p : F) : MaskPattern J W D :=
    ⟨univ.image (fun j => (j,p.val j)),by simp [J,D], by
      intro h hh j _ _ he
      obtain ⟨l,_,rfl⟩ := mem_image.mp hh
      exact (clean p.val p.property l) he⟩
  have hinj : Function.Injective (fun p : F => (pat p).tag) := by
    intro p q₀ h
    have hp := congrArg MaskPattern.hits (MaskPattern.tag_injective h)
    apply Subtype.ext
    funext j
    have hmem : (j,p.val j) ∈ (pat q₀).hits := by rw [←hp]; exact mem_image_of_mem _ (mem_univ j)
    obtain ⟨l,_,he⟩ := mem_image.mp hmem
    have hl : l=j := congrArg Prod.fst he
    subst l
    exact (congrArg Prod.snd he).symm
  have hcard (p : F) : (pat p).tag.card = 3 := by
    rw [MaskPattern.tag_card]
    change (univ.image (fun j : Fin 3 => (j,p.val j))).card = 3
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ,Fintype.card_fin]
  have hpat (p : F) (x : Good k q) : (pat p).Matches x ↔ ∀ j, sole (W j) (p.val j) x := by
    have hmem (j : Fin 3) (i : Fin k) : (j,i) ∈ (pat p).hits ↔ i=p.val j := by
      constructor
      · intro h
        obtain ⟨l,_,he⟩ := mem_image.mp h
        have hEq : l=j := congrArg Prod.fst he
        subst l
        exact (congrArg Prod.snd he).symm
      · intro h
        subst i
        exact mem_image_of_mem _ (mem_univ _)
    unfold MaskPattern.Matches sole
    simp only [J,D,mem_univ,true_implies,hmem]
  have he : (univ.filter fun x => hitReport (maskedLabels J W D) x ∈
      (univ : Finset F).image (fun p => (pat p).tag)) = soleTripleGoods W F := by
    ext x
    simp only [soleTripleGoods,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p.val,p.property,(hpat p x).mp ((MaskPattern.hitReport_eq_tag (pat p) x).mp hp.symm)⟩
    · rintro ⟨p,hp,hm⟩
      exact ⟨⟨p,hp⟩,((MaskPattern.hitReport_eq_tag (pat ⟨p,hp⟩) x).mpr
        ((hpat ⟨p,hp⟩ x).mpr hm)).symm⟩
  have h := masked_pattern_union_approx hk J W D (univ : Finset F) (fun p => (pat p).tag) 3
    hinj.injOn (fun p _ => hcard p)
  dsimp only at h
  rw [he] at h
  simpa [J,D,maskedTestCount,overlapTestCount,show (3:ℚ)^2=9 by norm_num] using h

end
end SubadditiveProphet.Construction
