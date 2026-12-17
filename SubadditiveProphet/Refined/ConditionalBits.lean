import SubadditiveProphet.Refined.SingleHit
import SubadditiveProphet.Construction.TestPatterns
import Mathlib.Data.Finset.Sum

namespace SubadditiveProphet.Refined
open Finset IndependentTests
noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Tests on two disjoint coordinate sets retain their Bernoulli laws
when each set is evaluated on its own report. -/
theorem independentHits_expect_disjSum {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : Finset (α ⊕ β) → ℚ) :
    (independentHits p hp hp').expect f =
      (independentHits p hp hp').expect (fun a : Finset α =>
        (independentHits p hp hp').expect (fun b : Finset β => f (a.disjSum b))) := by
  let A := independentHits (α := α) p hp hp'
  let B := independentHits (α := β) p hp hp'
  let C := independentHits (α := α ⊕ β) p hp hp'
  calc
    C.expect f = ∑ z : Finset α × Finset β, (A.mass z.1 * B.mass z.2)*f (z.1.disjSum z.2) := by
      unfold Law.expect
      apply Fintype.sum_equiv Finset.sumEquiv.toEquiv
      intro t
      change C.mass t*f t = (A.mass t.toLeft*B.mass t.toRight)*f (t.toLeft.disjSum t.toRight)
      rw [toLeft_disjSum_toRight]
      congr 1
      change independent p (Fintype.card (α ⊕ β)) t.card =
        independent p (Fintype.card α) t.toLeft.card*independent p (Fintype.card β) t.toRight.card
      rw [Fintype.card_sum,← card_toLeft_add_card_toRight]
      have hα := card_le_univ t.toLeft
      have hβ := card_le_univ t.toRight
      unfold independent
      rw [show Fintype.card α + Fintype.card β - (t.toLeft.card + t.toRight.card) =
        (Fintype.card α-t.toLeft.card)+(Fintype.card β-t.toRight.card) by omega,pow_add,pow_add]
      ring
    _ = _ := by simp only [Fintype.sum_prod_type, Law.expect, mul_sum,mul_assoc,A,B]

/-- Independent testing factors across a subset and its complement. -/
theorem independentHits_expect_split {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset α) (f : Finset α → ℚ) :
    (independentHits p hp hp').expect f =
      (independentHits p hp hp').expect (fun a : Finset {x // x ∈ I} =>
        (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} =>
          f (a.map (Function.Embedding.subtype _) ∪ b.map (Function.Embedding.subtype _)))) := by
  classical
  let e := Equiv.sumCompl (fun a : α => a ∈ I)
  have he : (independentHits p hp hp').expect f =
      (independentHits p hp hp').expect (fun z => f (e.finsetCongr z)) := by
    unfold Law.expect
    apply Fintype.sum_equiv e.finsetCongr.symm
    intro t
    simp only [Equiv.apply_symm_apply]
    congr 1
    change independent p (Fintype.card α) t.card =
      independent p (Fintype.card ({x // x ∈ I} ⊕ {x // x ∉ I})) (e.finsetCongr.symm t).card
    change independent p (Fintype.card α) t.card =
      independent p (Fintype.card ({x // x ∈ I} ⊕ {x // x ∉ I})) (t.map e.symm.toEmbedding).card
    rw [card_map,Fintype.card_congr e]
  rw [he,independentHits_expect_disjSum]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  ext x
  simp only [Equiv.finsetCongr_apply,mem_map,mem_disjSum,mem_union]
  constructor
  · rintro ⟨y,hy,hx⟩
    cases y with
    | inl y => exact Or.inl ⟨y,by simpa using hy,hx⟩
    | inr y => exact Or.inr ⟨y,by simpa using hy,hx⟩
  · rintro (⟨y,hy,hx⟩ | ⟨y,hy,hx⟩)
    · exact ⟨Sum.inl y,by simpa using hy,hx⟩
    · exact ⟨Sum.inr y,by simpa using hy,hx⟩

/-- A specified bit pattern has the product probability of its prescribed
hits and misses. The remaining bits can still be averaged independently. -/
theorem independentHits_prescribe {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (I : Finset α)
    (request : Finset {x // x ∈ I}) (f : Finset α → ℚ) :
    (independentHits p hp hp').expect (fun z =>
        if z ∩ I = request.map (Function.Embedding.subtype _) then f z else 0) =
      independent p I.card request.card *
        (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} =>
          f (request.map (Function.Embedding.subtype _) ∪ b.map (Function.Embedding.subtype _))) := by
  classical
  let L := Function.Embedding.subtype (fun x => x ∈ I)
  let R := Function.Embedding.subtype (fun x => x ∉ I)
  have hEq (a : Finset {x // x ∈ I}) (b : Finset {x // x ∉ I}) : (a.map L ∪ b.map R) ∩ I = a.map L := by
    ext x
    simp only [mem_inter,mem_union,mem_map,Function.Embedding.subtype_apply,L,R]
    constructor
    · rintro ⟨⟨y,hy,he⟩ | ⟨y,hy,he⟩,hx⟩
      · exact ⟨y,hy,he⟩
      · exact (y.property (he.symm ▸ hx)).elim
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Or.inl ⟨y,hy,rfl⟩,y.property⟩
  rw [independentHits_expect_split hp hp' I]
  change (independentHits p hp hp').expect (fun a : Finset {x // x ∈ I} =>
    (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} =>
      if (a.map L ∪ b.map R) ∩ I = request.map L then f (a.map L ∪ b.map R) else 0)) = _
  simp_rw [hEq,Finset.map_inj]
  unfold Law.expect
  simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq',mem_univ,if_true]
  change independent p (Fintype.card {x // x ∈ I}) request.card * _ = _
  rw [Fintype.card_coe]

/-- Averaging out the uninspected bits preserves antitonicity. -/
theorem overwritten_expect_antitone {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (I : Finset α)
    (f : Finset α → ℚ) (hf : Antitone f) :
    Antitone (fun a : Finset {x // x ∈ I} =>
      (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} =>
        f (a.map (Function.Embedding.subtype _) ∪ b.map (Function.Embedding.subtype _)))) := by
  intro a a' h
  apply Law.expect_mono
  intro b
  exact hf (union_subset_union (map_subset_map.mpr h) Subset.rfl)

theorem overwritten_single_hit_deficit {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (I : Finset α)
    (hI : I.Nonempty) (f : Finset α → ℚ) (hf : Antitone f) {baseline : ℚ}
    (hbaseline : baseline ≤ (independentHits p hp hp').expect f) :
    let g (a : Finset {x // x ∈ I}) :=
      (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} =>
        f (a.map (Function.Embedding.subtype _) ∪ b.map (Function.Embedding.subtype _)))
    (1-(1-p)^I.card)*((∑ j : {x // x ∈ I}, (g ∅ - g {j}))/(I.card:ℚ)) ≤ g ∅-baseline := by
  letI : Nonempty {x // x ∈ I} := by obtain ⟨x,hx⟩ := hI; exact ⟨⟨x,hx⟩⟩
  rw [independentHits_expect_split hp hp' I] at hbaseline
  simpa only [Fintype.card_coe] using mean_single_hit_loss_le hp hp' _
    (overwritten_expect_antitone hp hp' I f hf) rfl hbaseline

theorem expect_le_expect_erase {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset α) (f : Finset α → ℚ) (hf : Antitone f) :
    (independentHits p hp hp').expect f ≤
      (independentHits p hp hp').expect (fun z => f (z \ I)) :=
  Law.expect_mono _ (fun _ => hf sdiff_subset)

theorem expect_erase_eq_residual {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset α) (f : Finset α → ℚ) :
    (independentHits p hp hp').expect (fun z => f (z \ I)) =
      (independentHits p hp hp').expect
        (fun z : Finset {x // x ∉ I} => f (z.map (Function.Embedding.subtype _))) := by
  classical
  let L := Function.Embedding.subtype (fun x => x ∈ I)
  let R := Function.Embedding.subtype (fun x => x ∉ I)
  have hEq (a : Finset {x // x ∈ I}) (b : Finset {x // x ∉ I}) : (a.map L ∪ b.map R) \ I = b.map R := by
    ext x
    simp only [mem_sdiff,mem_union,mem_map,Function.Embedding.subtype_apply,L,R]
    constructor
    · rintro ⟨⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩,hn⟩
      · exact (hn y.property).elim
      · exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨Or.inr ⟨y,hy,rfl⟩,y.property⟩
  rw [independentHits_expect_split hp hp' I]
  change (independentHits p hp hp').expect (fun a : Finset {x // x ∈ I} =>
    (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} => f ((a.map L ∪ b.map R) \ I))) = _
  simp_rw [hEq]
  exact Law.expect_const _ _

/-- A discrepancy confined to at least one hit in a prescribed set has
probability at most the sum of those hit probabilities. -/
theorem independentHits_discrepancy_le {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset α) (f g : Finset α → ℚ) (hf : ∀ z, f z ∈ Set.Icc 0 1)
    (hg : ∀ z, g z ∈ Set.Icc 0 1) (hEq : ∀ z, Disjoint z I → f z = g z) :
    |(independentHits p hp hp').expect f-(independentHits p hp hp').expect g| ≤ (I.card:ℚ)*p := by
  classical
  let μ := independentHits (α := α) p hp hp'
  let w (z : Finset α) : ℚ := if Disjoint z I then 0 else 1
  have hF (z : Finset α) : f z-g z ≤ w z := by
    by_cases hz : Disjoint z I
    · simp [w,hz,hEq z hz]
    · simp only [w,if_neg hz]
      linarith only [(hf z).2,(hg z).1]
  have hG (z : Finset α) : g z-f z ≤ w z := by
    by_cases hz : Disjoint z I
    · simp [w,hz,hEq z hz]
    · simp only [w,if_neg hz]
      linarith only [(hg z).2,(hf z).1]
  have hF' := μ.expect_mono hF
  have hG' := μ.expect_mono hG
  simp only [Law.expect,mul_sub,sum_sub_distrib] at hF' hG'
  change μ.expect f-μ.expect g ≤ μ.expect w at hF'
  change μ.expect g-μ.expect f ≤ μ.expect w at hG'
  have ha : |μ.expect f-μ.expect g| ≤ μ.expect w := abs_le.mpr (by
    constructor
    · linarith only [hG']
    · exact hF')
  have hw : μ.expect w = 1-(1-p)^I.card := by
    have hfun : w = (fun z => 1-(if Disjoint z I then 1 else 0):Finset α → ℚ) := by
      funext z
      by_cases hz : Disjoint z I <;> simp [w,hz]
    rw [hfun]
    simp only [Law.expect,mul_sub,sum_sub_distrib,mul_one,μ.total]
    exact congrArg (fun t : ℚ => 1-t) (independentHits_expect_disjoint hp hp' I)
  rw [hw] at ha
  apply ha.trans
  have hBern := one_add_mul_le_pow (show (-2:ℚ) ≤ -p by linarith only [hp']) I.card
  rw [show 1+(-p)=1-p by ring] at hBern
  linarith only [hBern]

theorem independentHits_prescribe_no_hit {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset α) (f : Finset α → ℚ) :
    (independentHits p hp hp').expect (fun z => if Disjoint z I then f z else 0) =
      (1-p)^I.card * (independentHits p hp hp').expect
        (fun b : Finset {x // x ∉ I} => f (b.map (Function.Embedding.subtype _))) := by
  classical
  have h := independentHits_prescribe hp hp' I ∅ f
  have hEq : (fun z => if Disjoint z I then f z else 0) =
      (fun z => if z ∩ I = (∅ : Finset {x // x ∈ I}).map (Function.Embedding.subtype _) then f z else 0) := by
    funext z
    exact if_congr (by rw [map_empty,disjoint_iff_inter_eq_empty]) rfl rfl
  rw [hEq]
  simpa only [map_empty,empty_union,card_empty,independent,pow_zero,one_mul,Nat.sub_zero] using h

/-- A decreasing extra condition cannot lower a decreasing observable
after a first collection of tests has been forced to miss. -/
theorem antitone_conditional_no_hit {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I : Finset α) (f g : Finset α → ℚ) (hf : Antitone f) (hg : Antitone g) :
    let q := (independentHits p hp hp').expect
      (fun z : Finset {x // x ∉ I} => f (z.map (Function.Embedding.subtype _)))
    q*((independentHits p hp hp').expect (fun z => if Disjoint z I then g z else 0)) ≤
      (independentHits p hp hp').expect (fun z => if Disjoint z I then f z*g z else 0) := by
  dsimp only
  rw [independentHits_prescribe_no_hit hp hp' I g,independentHits_prescribe_no_hit hp hp' I (fun z => f z*g z)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hp') _)
  let emb := Function.Embedding.subtype (fun x => x ∉ I)
  exact harris_hits_antitone hp hp' _ _
    (fun a b h => hf (map_subset_map.mpr h : a.map emb ⊆ b.map emb))
    (fun a b h => hg (map_subset_map.mpr h : a.map emb ⊆ b.map emb))

theorem independentHits_atMostOne_after_misses {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (I J : Finset α) (hIJ : Disjoint I J) :
    (independentHits p hp hp').expect (fun z => if Disjoint z I ∧ (z ∩ J).card ≤ 1 then (1:ℚ) else 0) =
      (1-p)^(I ∪ J).card+(J.card:ℚ)*p*(1-p)^((I ∪ J).card-1) := by
  classical
  let U := I ∪ J
  let P : Finset (Finset α) := insert ∅ (J.image fun a => ({a} : Finset α))
  have hSub (a : Finset α) (ha : a ∈ P) : a ⊆ J := by
    rcases mem_insert.mp ha with rfl | h
    · exact empty_subset _
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact singleton_subset_iff.mpr hj
  have hPattern (z a : Finset α) (ha : a ∈ P) :
      a ⊆ z ∧ Disjoint z (U \ a) ↔ z ∩ U = a := by
    have hs : a ⊆ U := (hSub a ha).trans subset_union_right
    constructor
    · rintro ⟨hz,hd⟩
      refine Subset.antisymm (fun x hx => ?_) (subset_inter hz hs)
      by_contra hn
      exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hn⟩)
    · intro hEq
      rw [← hEq]
      exact ⟨inter_subset_left,disjoint_left.mpr (fun x hx hxu => (mem_sdiff.mp hxu).2
        (mem_inter.mpr ⟨hx,(mem_sdiff.mp hxu).1⟩))⟩
  have hE (z : Finset α) : Disjoint z I ∧ (z ∩ J).card ≤ 1 ↔ z ∩ U ∈ P := by
    constructor
    · rintro ⟨hMiss,hOne⟩
      have hEq : z ∩ U = z ∩ J := by
        rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hMiss,empty_union]
      rw [hEq]
      by_cases he : (z ∩ J).card = 0
      · rw [card_eq_zero.mp he]
        exact mem_insert_self _ _
      · obtain ⟨t,ht⟩ := card_eq_one.mp (show (z ∩ J).card = 1 by omega)
        exact mem_insert_of_mem (mem_image.mpr ⟨t,(mem_inter.mp (ht.symm ▸ mem_singleton_self _)).2,ht.symm⟩)
    · intro hP
      have hSub' := hSub _ hP
      have hMiss : Disjoint z I := by
        apply disjoint_left.mpr
        intro x hx hI
        exact (disjoint_left.mp hIJ hI) (hSub' (mem_inter.mpr ⟨hx,mem_union_left _ hI⟩))
      have hEq : z ∩ U = z ∩ J := by
        rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hMiss,empty_union]
      rw [hEq] at hP
      rcases mem_insert.mp hP with h | h
      · exact ⟨hMiss,by simp [h]⟩
      · obtain ⟨t,_,ht⟩ := mem_image.mp h
        exact ⟨hMiss,by simp [← ht]⟩
  have hFn : (fun z : Finset α => if Disjoint z I ∧ (z ∩ J).card ≤ 1 then (1:ℚ) else 0) =
      (fun z => if ∃ a ∈ P, a ⊆ z ∧ Disjoint z (U \ a) then 1 else 0) := by
    funext z
    apply if_congr ((hE z).trans ?_) rfl rfl
    constructor
    · exact fun h => ⟨_,h,(hPattern z _ h).mpr rfl⟩
    · rintro ⟨a,ha,h⟩
      exact (hPattern z a ha).mp h ▸ ha
  have hPatternSum := independentHits_expect_pattern_union hp hp' P id (fun a => U \ a)
    (fun a _ => disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
    (fun z a b ha hb hA hM hB hN => ((hPattern z a ha).mp ⟨hA,hM⟩).symm.trans ((hPattern z b hb).mp ⟨hB,hN⟩))
  simp only [id_eq] at hPatternSum
  rw [hFn]
  trans (∑ x ∈ P, p^x.card*(1-p)^(U \ x).card)
  · convert hPatternSum using 2
    funext z
    by_cases hz : ∃ a ∈ P, a ⊆ z ∧ Disjoint z (U \ a) <;> simp [hz]
  have hEmpty : (∅ : Finset α) ∉ J.image (fun a => ({a} : Finset α)) := by simp
  unfold P
  rw [sum_insert hEmpty,sum_image (fun a _ b _ h => singleton_inj.mp h)]
  simp only [card_empty,pow_zero,one_mul,sdiff_empty,card_singleton,pow_one]
  have hSum : (∑ a ∈ J, p*(1-p)^(U \ {a}).card) = (J.card:ℚ)*(p*(1-p)^(U.card-1)) := by
    calc
      _ = ∑ _ ∈ J, p*(1-p)^(U.card-1) := by
        apply sum_congr rfl
        intro a ha
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_union_right _ ha)),card_singleton]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hSum]
  unfold U
  ring

end
end SubadditiveProphet.Refined
