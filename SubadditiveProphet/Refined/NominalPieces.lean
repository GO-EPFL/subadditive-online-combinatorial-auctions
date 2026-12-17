import SubadditiveProphet.Refined.Market
import SubadditiveProphet.Construction.OneDateMass
import SubadditiveProphet.Refined.FreshOverlap
import SubadditiveProphet.Refined.SliceSum

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open scoped BigOperators
noncomputable section

/-- The two sets of test columns for each nominal piece can each be chosen
independently of every other piece in the family. The current column is fixed
and shared by the predecessor paths. -/
structure FreshPaths {k q : ℕ} (i : Fin k) (col : Column k q) (n : ℕ) where
  own : Fin n → Construction.Path k q
  rival : Fin n → Construction.Path k q
  own_at : ∀ j, own j i = col
  rival_away : ∀ j h, rival j h ≠ col
  own_rival_disjoint : ∀ j l h d, own j h ≠ rival l d
  distinct_own : ∀ j l, j ≠ l → ∀ h d, h ≠ i → own j h ≠ own l d
  distinct_rival : ∀ j l, j ≠ l → ∀ h d, rival j h ≠ rival l d

theorem fresh_paths {k q : ℕ} (i : Fin k) (col : Column k q) (n : ℕ) (h : 1+2*n*k ≤ q^k) :
    Nonempty (FreshPaths i col n) := by
  classical
  let A := Unit ⊕ (Fin n × Fin k × Bool)
  have hCard : Fintype.card A ≤ Fintype.card (Column k q) := by
    simpa [A, Column, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hCard
  let e := f.trans (Equiv.swap (f (.inl ())) col).toEmbedding
  have he : e (.inl ()) = col := Equiv.swap_apply_left (f (.inl ())) col
  let own (j : Fin n) : Construction.Path k q := ⟨fun d =>
    if d = i then e (.inl ()) else e (.inr (j,d,false)), by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · exact ha.trans hb.symm
      · exact (Sum.inl_ne_inr (e.injective (by simpa only [if_pos ha,if_neg hb] using hab))).elim
      · exact (Sum.inr_ne_inl (e.injective (by simpa only [if_neg ha,if_pos hb] using hab))).elim
      · have hh : (j,a,false) = (j,b,false) :=
          Sum.inr.inj (e.injective (by simpa only [if_neg ha,if_neg hb] using hab))
        exact congrArg (fun p => p.2.1) hh⟩
  let rival (j : Fin n) : Construction.Path k q := ⟨fun d => e (.inr (j,d,true)), by
    intro a b hab
    exact congrArg (fun p => p.2.1) (Sum.inr.inj (e.injective hab))⟩
  refine ⟨⟨own,rival,fun j => by simp [own,he],?_,?_,?_,?_⟩⟩
  · intro j h hEq
    exact Sum.inr_ne_inl (e.injective (hEq.trans he.symm))
  · intro j l a b hEq
    change (if a = i then e (.inl ()) else e (.inr (j,a,false))) = e (.inr (l,b,true)) at hEq
    split_ifs at hEq
    · exact Sum.inl_ne_inr (e.injective hEq)
    · have hh : (j,a,false) = (l,b,true) := Sum.inr.inj (e.injective hEq)
      have := congrArg (fun p => p.2.2) hh
      simp at this
  · intro j l hj a b ha hEq
    change (if a = i then e (.inl ()) else e (.inr (j,a,false))) =
      (if b = i then e (.inl ()) else e (.inr (l,b,false))) at hEq
    rw [if_neg ha] at hEq
    split_ifs at hEq
    · exact Sum.inr_ne_inl (e.injective hEq)
    · exact hj (congrArg Prod.fst (Sum.inr.inj (e.injective hEq)))
  · intro j l hj a b hEq
    change e (.inr (j,a,true)) = e (.inr (l,b,true)) at hEq
    exact hj (congrArg Prod.fst (Sum.inr.inj (e.injective hEq)))

namespace FreshPaths
variable {k q n : ℕ} {i : Fin k} {col : Column k q} (F : FreshPaths i col n)

private def fixedIndicator (A : Finset (Good k q)) (x : Good k q) : ℚ :=
  Construction.saleIndicator A (Construction.freeze col i x)

private theorem fixedIndicator_expect {A : Finset (Good k q)} (hA : A ⊆ slice col i) :
    (𝔼 x, fixedIndicator (i := i) (col := col) A x) = Construction.sliceMass i col A := by
  classical
  unfold fixedIndicator
  rw [Construction.expect_freeze col i (Construction.saleIndicator A)]
  rw [expect_eq_sum_div_card]
  simp only [Construction.saleIndicator, Construction.sliceMass, sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
  rw [inter_eq_right.mpr hA]

private theorem fixedIndicator_bounds (A : Finset (Good k q)) (x : Good k q) :
    0 ≤ fixedIndicator (i := i) (col := col) A x ∧ fixedIndicator (i := i) (col := col) A x ≤ 1 := by
  classical
  unfold fixedIndicator Construction.saleIndicator
  split_ifs <;> norm_num

private theorem fixedIndicator_inter (A B : Finset (Good k q)) (x : Good k q) :
    fixedIndicator (i := i) (col := col) (A ∩ B) x = fixedIndicator (i := i) (col := col) A x *
      fixedIndicator (i := i) (col := col) B x := by
  classical
  by_cases hA : Construction.freeze col i x ∈ A <;> by_cases hB : Construction.freeze col i x ∈ B <;>
    simp [fixedIndicator,Construction.saleIndicator,hA,hB]

/-- Each fresh rival is missed, or on an early date has a unique hit in the
entire early window. -/
def nominalRival (j : Fin n) : RivalPiece k q := by
  classical
  exact if Schedule.early i then .oneDate (F.rival j) (univ.filter Schedule.early) else .one (F.rival j)

def nominalPiece (j : Fin n) : Finset (Good k q) := by
  classical
  exact univ.filter fun x =>
    x col = i ∧ Construction.predecessors (F.own j) i x ∧ (F.nominalRival j).accepts i x

theorem nominalPiece_offered (j : Fin n) : offered i col (F.nominalPiece j) := by
  refine ⟨F.own j,F.nominalRival j,F.own_at j,?_,fun x => by simp [nominalPiece]⟩
  unfold nominalRival
  split_ifs with h
  · exact ⟨F.rival_away j i,h,fun d hd => (mem_filter.mp hd).2⟩
  · exact F.rival_away j i

theorem nominalPiece_subset (j : Fin n) : F.nominalPiece j ⊆ slice col i := by
  classical
  have h := F.nominalPiece_offered j
  obtain ⟨_,_,_,_,he⟩ := h
  exact fun x hx => mem_slice.mpr ((he x).mp hx).1

def nominalDates (i : Fin k) : Finset (Fin k) := by
  classical
  exact if Schedule.early i then univ.filter Schedule.early else ∅

def nominalMass (i : Fin k) : ℚ :=
  SubadditiveProphet.Schedule.a i * (1 + (nominalDates i).card / ((k:ℚ)-1))

/-- On the aligned grid the nominal piece exceeds its target by at most
the difference between Bernoulli odds and the hit probability. -/
theorem nominalMass_near (hk : 1 < k) (halign : 16 ∣ k) :
    Schedule.breakpoint i ≤ nominalMass i ∧ nominalMass i ≤ Schedule.breakpoint i + 1/((k:ℚ)-1) := by
  classical
  let a := SubadditiveProphet.Schedule.a i
  have hkq : (1:ℚ) < k := by exact_mod_cast hk
  have ha₀ : 0 ≤ a := by
    exact mul_nonneg (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
      (pow_nonneg (SubadditiveProphet.Schedule.w_pos hk).le _)
  have ha₁ : a ≤ 1 := (SubadditiveProphet.Schedule.a_le_r hk i).trans
    (pow_le_one₀ (SubadditiveProphet.Schedule.w_pos hk).le (SubadditiveProphet.Schedule.w_lt_one (by omega)).le)
  by_cases he : Schedule.early i
  · have hsize : (univ.filter (Schedule.early : Fin k → Prop)).card = 5*k/16 := by
      let e : Fin (5*k/16) ↪ Fin k := Fin.castLEEmb (by omega)
      have hset : univ.filter (Schedule.early : Fin k → Prop) = univ.map e := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_map,Schedule.early]
        constructor
        · intro h
          exact ⟨⟨j.val,by omega⟩,rfl⟩
        · rintro ⟨j,rfl⟩
          change 16*(j.val+1) ≤ 5*k
          have := j.isLt
          omega
      rw [hset,card_map,card_univ,Fintype.card_fin]
    have hcount : (16:ℚ)*((5*k/16:ℕ):ℚ)=5*(k:ℚ) := by
      obtain ⟨d,hd⟩ := halign
      exact_mod_cast (show 16*(5*k/16)=5*k by omega)
    have hmass : nominalMass i = Schedule.breakpoint i+a*(5/16)* (1/((k:ℚ)-1)) := by
      simp only [nominalMass,nominalDates,Schedule.breakpoint,if_pos he,hsize]
      dsimp [a]
      field_simp [ne_of_gt (sub_pos.mpr hkq)]
      linear_combination (SubadditiveProphet.Schedule.a i)*hcount
    rw [hmass]
    have hx : 0 ≤ 1/((k:ℚ)-1) := by positivity
    have ha : 0 ≤ a*(5/16) ∧ a*(5/16) ≤ 1 := by constructor <;> linarith only [ha₀,ha₁]
    exact ⟨le_add_of_nonneg_right (mul_nonneg ha.1 hx),add_le_add_right (mul_le_of_le_one_left hx ha.2) _⟩
  · simp only [nominalMass,nominalDates,Schedule.breakpoint,if_neg he,card_empty,Nat.cast_zero,zero_div,
      add_zero,mul_one]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

private theorem nominal_realizes (j : Fin n) :
    ∀ x, x ∈ F.nominalPiece j ↔ x col = i ∧ Construction.predecessors (F.own j) i x ∧
      (Construction.RivalPiece.oneDate (F.rival j) (nominalDates i)).accepts i x := by
  classical
  intro x
  by_cases he : Schedule.early i <;>
    simp [nominalPiece,nominalDates,nominalRival,he,RivalPiece.accepts,Construction.RivalPiece.accepts]

theorem nominal_mass_eq (hk : 1 < k) (j : Fin n) :
    Construction.sliceMass i col (F.nominalPiece j) = nominalMass i := by
  classical
  let R : SalesRecord k q := ⟨F.own j, fun _ => ∅, fun _ => empty_subset _, fun _ _ _ => by simp⟩
  let W := F.rival j
  let D := nominalDates i
  have hW (d : Fin k) : W d ≠ R.witness i := by
    change W d ≠ F.own j i
    rw [F.own_at j]
    exact F.rival_away j d
  have hDistinct (d e : Fin k) : R.witness d ≠ W e := F.own_rival_disjoint j j d e
  have hB : Construction.RealizesInventoryPiece R i (.oneDate W D) (F.nominalPiece j) := by
    intro x
    rw [F.nominal_realizes j x]
    change _ ↔ x (F.own j i) = i ∧ _
    rw [F.own_at j]
  have h := Construction.oneDate_mass_error R W i D (hW i)
    (fun d _ => ⟨hW d,fun _ => (hDistinct d d).symm⟩) (F.nominalPiece j) hB
  dsimp only at h
  have hError : IndependentTests.columnError (Construction.oneDateLabels R.witness W i) = 0 := by
    unfold IndependentTests.columnError
    apply sum_eq_zero
    intro c _
    have hr := Construction.oneDateLabels_card_le_one R.witness W i hDistinct c
    have he : (Construction.oneDateLabels R.witness W i c).card-1 = 0 := by omega
    simp [he]
  rw [hError,
    Construction.oneDate_exact_count R.witness W i hW (fun d => hDistinct d d)] at h
  have hEq : Construction.sliceMass i (R.witness i) (F.nominalPiece j) =
      (SubadditiveProphet.Schedule.w k)^(k+i.val) + (D.card:ℚ)*(1/(k:ℚ))*
        (SubadditiveProphet.Schedule.w k)^(k+i.val-1) := by
    have hh := abs_le.mp h
    linarith only [hh.1,hh.2]
  have hw : 0 < SubadditiveProphet.Schedule.w k := SubadditiveProphet.Schedule.w_pos hk
  have hCount : 0 < k+i.val := by omega
  have hOdds : (1/(k:ℚ))/SubadditiveProphet.Schedule.w k = 1/((k:ℚ)-1) := by
    have hkQ : (1:ℚ) < k := by exact_mod_cast hk
    unfold SubadditiveProphet.Schedule.w
    field_simp [show (k:ℚ) ≠ 0 by positivity,(sub_pos.mpr hkQ).ne']
  have hPow : (SubadditiveProphet.Schedule.w k)^(k+i.val) =
      (SubadditiveProphet.Schedule.w k)^(k+i.val-1)*SubadditiveProphet.Schedule.w k := by
    rw [← pow_succ,Nat.sub_add_cancel hCount]
  have hA : SubadditiveProphet.Schedule.a i = (SubadditiveProphet.Schedule.w k)^(k+i.val) := by
    simp only [SubadditiveProphet.Schedule.a,SubadditiveProphet.Schedule.r,SubadditiveProphet.Schedule.u,pow_add]
  change Construction.sliceMass i (F.own j i) _ = _ at hEq
  rw [F.own_at j] at hEq
  unfold nominalMass
  rw [hEq,hA,div_eq_mul_one_div (D.card:ℚ),← hOdds]
  rw [hPow]
  field_simp [hw.ne']

private def testedColumns (j : Fin n) : Finset (Column k q) :=
  (univ.image (F.own j) \ {col}) ∪ univ.image (F.rival j)

private theorem nominal_depends (j : Fin n) :
    Construction.EventDependsOn (F.testedColumns j) (univ.filter fun x =>
      Construction.freeze col i x ∈ F.nominalPiece j) := by
  intro x y h
  have hOwn (d : Fin k) :
      Construction.freeze col i x (F.own j d) = Construction.freeze col i y (F.own j d) := by
    by_cases hd : F.own j d = col
    · simp [hd,Construction.freeze]
    · have hh := h (F.own j d) (mem_union_left _ (mem_sdiff.mpr
        ⟨mem_image_of_mem _ (mem_univ d),notMem_singleton.mpr hd⟩))
      simpa [Construction.freeze,Function.update_of_ne hd] using hh
  have hRiv (d : Fin k) :
      Construction.freeze col i x (F.rival j d) = Construction.freeze col i y (F.rival j d) := by
    have hh := h (F.rival j d) (mem_union_right _ (mem_image_of_mem _ (mem_univ d)))
    simpa [Construction.freeze,Function.update_of_ne (F.rival_away j d)] using hh
  have hCur (z : Good k q) : Construction.freeze col i z col = i := Function.update_self ..
  simp only [mem_filter,mem_univ,true_and,F.nominal_realizes,Construction.RivalPiece.accepts,
    Construction.predecessors,Construction.misses,Construction.sole,hCur,hOwn,hRiv]

private theorem testedColumns_disjoint {j l : Fin n} (h : j ≠ l) :
    Disjoint (F.testedColumns j) (F.testedColumns l) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · obtain ⟨d,_,hd⟩ := mem_image.mp (mem_sdiff.mp hx).1
    obtain ⟨e,_,he⟩ := mem_image.mp (mem_sdiff.mp hy).1
    have hd' : d ≠ i := by
      rintro rfl
      exact (mem_sdiff.mp hx).2 (mem_singleton.mpr ((F.own_at j).symm.trans hd).symm)
    exact F.distinct_own j l h d e hd' (hd.trans he.symm)
  · obtain ⟨d,_,hd⟩ := mem_image.mp (mem_sdiff.mp hx).1
    obtain ⟨e,_,he⟩ := mem_image.mp hy
    exact F.own_rival_disjoint j l d e (hd.trans he.symm)
  · obtain ⟨d,_,hd⟩ := mem_image.mp hx
    obtain ⟨e,_,he⟩ := mem_image.mp (mem_sdiff.mp hy).1
    exact F.own_rival_disjoint l j e d (he.trans hd.symm)
  · obtain ⟨d,_,hd⟩ := mem_image.mp hx
    obtain ⟨e,_,he⟩ := mem_image.mp hy
    exact F.distinct_rival j l h d e (hd.trans he.symm)

def indicator (j : Fin n) (x : Good k q) : ℚ :=
  Construction.saleIndicator (univ.filter fun y => Construction.freeze col i y ∈ F.nominalPiece j) x

theorem indicator_pair_expect (j l : Fin n) (h : j ≠ l) :
    (𝔼 x, F.indicator j x * F.indicator l x) =
      (𝔼 x, F.indicator j x) * (𝔼 x, F.indicator l x) := by
  letI : Nonempty (Fin k) := ⟨i⟩
  exact expect_mul_of_disjoint_columns (F.testedColumns_disjoint h) _ _
    (Construction.proj_indicator_fixed (F.nominal_depends j)) (Construction.proj_indicator_fixed (F.nominal_depends l))

private theorem indicator_eq (j : Fin n) : F.indicator j = fixedIndicator (i := i) (col := col) (F.nominalPiece j) := by
  classical
  funext x
  simp [indicator,fixedIndicator,Construction.saleIndicator]

theorem indicator_expect (hk : 1 < k) (j : Fin n) :
    (𝔼 x, F.indicator j x) = nominalMass i := by
  rw [F.indicator_eq j, fixedIndicator_expect (F.nominalPiece_subset j), F.nominal_mass_eq hk j]

/-- Fresh nominal pieces have independent membership on the current part. -/
theorem nominal_intersection_mass (hk : 1 < k) {j l : Fin n} (h : j ≠ l) :
    Construction.sliceMass i col (F.nominalPiece j ∩ F.nominalPiece l) = (nominalMass i)^2 := by
  classical
  have hExp := F.indicator_pair_expect j l h
  rw [F.indicator_expect hk j,F.indicator_expect hk l] at hExp
  simp_rw [F.indicator_eq j,F.indicator_eq l,← fixedIndicator_inter] at hExp
  rw [fixedIndicator_expect (inter_subset_left.trans (F.nominalPiece_subset j))] at hExp
  simpa only [pow_two] using hExp

private theorem mass_bounds {A : Finset (Good k q)} (hA : A ⊆ slice col i) :
    0 ≤ Construction.sliceMass i col A ∧ Construction.sliceMass i col A ≤ 1 := by
  letI : Nonempty (Fin k) := ⟨i⟩
  rw [← fixedIndicator_expect hA]
  refine ⟨expect_nonneg (fun x _ => (fixedIndicator_bounds A x).1),?_⟩
  rw [← Fintype.expect_const (ι := Good k q) (1:ℚ)]
  exact expect_le_expect (fun x _ => (fixedIndicator_bounds A x).2)

/-- An arbitrary old union has small intersection with a fresh offered piece. -/
theorem exists_nominal_overlap [Nonempty (Fin n)] (hk : 1 < k) (A : Finset (Good k q))
    (hA : A ⊆ slice col i) (err : ℚ) (he : 0 ≤ err) (hN : 1/(n:ℚ) ≤ err^2) :
    ∃ j : Fin n, Construction.sliceMass i col (F.nominalPiece j ∩ A) ≤
      nominalMass i * Construction.sliceMass i col A + err := by
  letI : Nonempty (Fin k) := ⟨i⟩
  have hm : 0 ≤ nominalMass i ∧ nominalMass i ≤ 1 := by
    let j : Fin n := Classical.choice inferInstance
    rw [← F.nominal_mass_eq hk j]
    exact mass_bounds (F.nominalPiece_subset j)
  obtain ⟨j,hj⟩ := exists_fresh_small_overlap F.indicator (fixedIndicator (i := i) (col := col) A)
    (nominalMass i) err hm he (by simpa using hN)
    (fun j x => by rw [F.indicator_eq]; exact fixedIndicator_bounds _ x)
    (fixedIndicator_bounds A) (F.indicator_expect hk)
    (fun j l h => by rw [F.indicator_pair_expect j l h,F.indicator_expect hk j,F.indicator_expect hk l])
  refine ⟨j,?_⟩
  simp_rw [F.indicator_eq j,← fixedIndicator_inter] at hj
  rw [fixedIndicator_expect hA,fixedIndicator_expect (inter_subset_right.trans hA)] at hj
  exact hj

private theorem mass_union_add_inter (A B : Finset (Good k q)) :
    Construction.sliceMass i col (A ∪ B) + Construction.sliceMass i col (A ∩ B) =
      Construction.sliceMass i col A + Construction.sliceMass i col B := by
  unfold Construction.sliceMass
  rw [← add_div, ← add_div]
  exact congrArg (fun x : ℚ => x/(slice col i).card) (by exact_mod_cast card_union_add_card_inter A B)

theorem nominal_union_mass (hk : 1 < k) {j l : Fin n} (h : j ≠ l) :
    Construction.sliceMass i col (F.nominalPiece j ∪ F.nominalPiece l) = nominalMass i*(2-nominalMass i) := by
  have hM := mass_union_add_inter (i := i) (col := col) (F.nominalPiece j) (F.nominalPiece l)
  rw [F.nominal_intersection_mass hk h,F.nominal_mass_eq hk j,F.nominal_mass_eq hk l] at hM
  nlinarith only [hM]

/-- Disjoint pairs of fresh pieces give a family of fresh unions, allowing
one pair to be appended to any already chosen bulk cover. -/
theorem exists_nominal_pair_overlap {ι : Type} [Fintype ι] [Nonempty ι] (emb : ι × Bool ↪ Fin n)
    (hk : 1 < k) (A : Finset (Good k q)) (hA : A ⊆ slice col i)
    (err : ℚ) (he : 0 ≤ err) (hN : 1/(Fintype.card ι:ℚ) ≤ err^2) :
    ∃ j : ι, Construction.sliceMass i col ((F.nominalPiece (emb (j,false)) ∪ F.nominalPiece (emb (j,true))) ∩ A) ≤
      nominalMass i*(2-nominalMass i)*Construction.sliceMass i col A + err := by
  classical
  letI : Nonempty (Fin k) := ⟨i⟩
  let P (j : ι) := F.nominalPiece (emb (j,false)) ∪ F.nominalPiece (emb (j,true))
  let K (j : ι) := F.testedColumns (emb (j,false)) ∪ F.testedColumns (emb (j,true))
  let m := nominalMass i*(2-nominalMass i)
  have hSub (j : ι) : P j ⊆ slice col i := union_subset (F.nominalPiece_subset _) (F.nominalPiece_subset _)
  have hMass (j : ι) : Construction.sliceMass i col (P j) = m := by
    apply F.nominal_union_mass hk
    intro h
    exact Bool.false_ne_true (congrArg Prod.snd (emb.injective h))
  have hFor (a b : ι) (hne : a ≠ b) (u v : Bool) :
      Disjoint (F.testedColumns (emb (a,u))) (F.testedColumns (emb (b,v))) :=
    F.testedColumns_disjoint (fun h => hne (congrArg Prod.fst (emb.injective h)))
  have hDis (a b : ι) (hne : a ≠ b) : Disjoint (K a) (K b) := by
    dsimp only [K]
    simp only [disjoint_union_left,disjoint_union_right]
    exact ⟨⟨hFor a b hne false false,hFor a b hne true false⟩,
      ⟨hFor a b hne false true,hFor a b hne true true⟩⟩
  have hDep (j : ι) : Construction.EventDependsOn (K j) (univ.filter fun x =>
      Construction.freeze col i x ∈ P j) := by
    intro x y hxy
    have h₁ := F.nominal_depends (emb (j,false)) x y
      (fun c hc => hxy c (mem_union_left _ hc))
    have h₂ := F.nominal_depends (emb (j,true)) x y
      (fun c hc => hxy c (mem_union_right _ hc))
    simp only [mem_filter,mem_univ,true_and] at h₁ h₂
    simp only [P,mem_filter,mem_univ,true_and,mem_union,h₁,h₂]
  have hFix (j : ι) : Projection.proj (K j) (fixedIndicator (i := i) (col := col) (P j)) =
      fixedIndicator (i := i) (col := col) (P j) := by
    have hEq : Construction.saleIndicator (univ.filter fun x => Construction.freeze col i x ∈ P j) =
        fixedIndicator (i := i) (col := col) (P j) := by
      funext x
      simp [Construction.saleIndicator,fixedIndicator]
    rw [← hEq]
    exact Construction.proj_indicator_fixed (hDep j)
  have hAverage (j : ι) : (𝔼 x, fixedIndicator (i := i) (col := col) (P j) x) = m :=
    (fixedIndicator_expect (hSub j)).trans (hMass j)
  have hm : 0 ≤ m ∧ m ≤ 1 := by
    let j : ι := Classical.choice inferInstance
    rw [← hMass j]
    exact mass_bounds (hSub j)
  obtain ⟨j,hj⟩ := exists_fresh_small_overlap
    (fun j : ι => fixedIndicator (i := i) (col := col) (P j)) (fixedIndicator (i := i) (col := col) A)
    m err hm he hN (fun j x => fixedIndicator_bounds (P j) x) (fixedIndicator_bounds A) hAverage
    (fun a b hab => by rw [expect_mul_of_disjoint_columns (hDis a b hab) _ _ (hFix a) (hFix b),hAverage,hAverage])
  refine ⟨j,?_⟩
  simp_rw [← fixedIndicator_inter] at hj
  rw [fixedIndicator_expect hA,fixedIndicator_expect (inter_subset_right.trans hA)] at hj
  exact hj

end FreshPaths
end
end SubadditiveProphet.Refined
