import SubadditiveProphet.Refined.CoverCharges
import SubadditiveProphet.Refined.ThreeReturns
import SubadditiveProphet.Refined.ThreeSharedPairMass
import SubadditiveProphet.Budgets.ThreeSelectorGrid
import SubadditiveProphet.Budgets.ThreeInventory

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Budgets.ThreeInventory (rivals)
open SubadditiveProphet.Budgets.ThreeSelector (selectorSection)
open scoped BigOperators

variable {k q : ℕ}

structure PairAt (W : Fin 3 → Construction.Path k q) (i : Fin k) (s : Fin 3) : Prop where
  shared : W (rivals s).1 i = W (rivals s).2 i
  distinct : W s i ≠ W (rivals s).1 i

inductive DateShape (W : Fin 3 → Construction.Path k q) (i : Fin k) where
  | clean (distinct : Function.Injective (fun j => W j i))
  | paired (singleton : Fin 3) (pair : PairAt W i singleton)
  | unanimous (shared : ∀ j l, W j i = W l i)

noncomputable def dateShape (W : Fin 3 → Construction.Path k q) (i : Fin k) : DateShape W i := by
  classical
  by_cases h01 : W 0 i = W 1 i
  · by_cases h02 : W 0 i = W 2 i
    · have h (j : Fin 3) : W j i = W 0 i := by
        fin_cases j
        · rfl
        · exact h01.symm
        · exact h02.symm
      exact .unanimous (fun j l => (h j).trans (h l).symm)
    · exact .paired 2 ⟨h01,Ne.symm h02⟩
  · by_cases h02 : W 0 i = W 2 i
    · exact .paired 1 ⟨h02,Ne.symm h01⟩
    · by_cases h12 : W 1 i = W 2 i
      · exact .paired 0 ⟨h12,h01⟩
      · refine .clean fun a b he => ?_
        fin_cases a <;> fin_cases b <;>
          first | rfl | contradiction | exact (h01 he.symm).elim |
            exact (h02 he.symm).elim | exact (h12 he.symm).elim

private theorem rivals_classify :
    ∀ s j : Fin 3, j=s ∨ j=(rivals s).1 ∨ j=(rivals s).2 := by decide

private theorem rivals_distinct :
    ∀ s : Fin 3, (rivals s).1 ≠ s ∧ (rivals s).2 ≠ s ∧ (rivals s).1 ≠ (rivals s).2 := by decide

def mate (s j : Fin 3) : Fin 3 :=
  if j=(rivals s).1 then (rivals s).2 else (rivals s).1

theorem mate_pair :
    ∀ s j : Fin 3, j ≠ s →
      (j=(rivals s).1 ∧ mate s j=(rivals s).2) ∨
      (j=(rivals s).2 ∧ mate s j=(rivals s).1) := by decide

private theorem PairAt.agrees {W : Fin 3 → Construction.Path k q} {i : Fin k} {s j : Fin 3}
    (pair : PairAt W i s) (h : j ≠ s) : W (mate s j) i = W j i := by
  rcases mate_pair s j h with ⟨hj,hm⟩ | ⟨hj,hm⟩ <;> rw [hm,hj]
  · exact pair.shared.symm
  · exact pair.shared

private theorem PairAt.differs {W : Fin 3 → Construction.Path k q} {i : Fin k} {s j : Fin 3}
    (pair : PairAt W i s) (h : j ≠ s) : W s i ≠ W j i := by
  rcases mate_pair s j h with ⟨hj,_⟩ | ⟨hj,_⟩
  · simpa only [hj] using pair.distinct
  · rw [hj,← pair.shared]
    exact pair.distinct

inductive CommonAction where
  | omitAll
  | all
  | pair (singleton : Fin 3)

structure CoverPlan (k : ℕ) where
  common : Fin k → CommonAction
  paired : Fin k → Bool
  eligible : Finset (Fin k)
  triples : Finset (Fin 3 → Fin k)

namespace CoverPlan

/-- The selected piece at an actual market slice. The selected pair on a
unanimous date assumes the minimal-overlap record is the named singleton. -/
def offer (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (i : Fin k) (j : Fin 3) : DateShape W i → Option (RivalPiece k q)
  | .clean _ => some (.twoDates (W (rivals j).1) (W (rivals j).2)
      (selectorSection plan.triples j (rivals j).1 (rivals j).2 i))
  | .paired s _ =>
    if j=s then some (.two (W (rivals j).1) (W (rivals j).2))
    else if plan.paired i && decide (Schedule.early i) then
      some (.sharedAndOneDate (W (mate s j)) (W s) plan.eligible)
    else some (.one (W s))
  | .unanimous _ => match plan.common i with
    | .omitAll => none
    | .all => some (.sameColumn (W (rivals j).1) (W (rivals j).2))
    | .pair s =>
      if j=s then some (.sameColumn (W (rivals j).1) (W (rivals j).2))
      else some (.sameColumn (W (mate s j)) (W (mate s j)))

theorem offer_admissible (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (i : Fin k) (j : Fin 3) (shape : DateShape W i) {p : RivalPiece k q}
    (h : plan.offer W i j shape = some p) : p.admissible i (W j i) := by
  cases shape with
  | clean hc =>
    simp only [offer,Option.some.injEq] at h
    subst p
    exact ⟨fun he => (rivals_distinct j).1 (hc he),fun he => (rivals_distinct j).2.1 (hc he)⟩
  | paired s hp =>
    by_cases hjs : j=s
    · subst j
      simp [offer] at h
      subst p
      exact ⟨(hp.differs (rivals_distinct s).1).symm,(hp.differs (rivals_distinct s).2.1).symm⟩
    · by_cases he : plan.paired i && decide (Schedule.early i)
      · simp only [offer,if_neg hjs,if_pos he,Option.some.injEq] at h
        subst p
        exact ⟨hp.agrees hjs,hp.differs hjs,of_decide_eq_true (Bool.and_eq_true_iff.mp he).2⟩
      · simp only [offer,if_neg hjs,if_neg he,Option.some.injEq] at h
        subst p
        exact hp.differs hjs
  | unanimous hall =>
    cases ha : plan.common i with
    | omitAll => simp [offer,ha] at h
    | all =>
      simp only [offer,ha,Option.some.injEq] at h
      subst p
      exact ⟨hall _ _,hall _ _⟩
    | pair s =>
      by_cases hjs : j=s
      · simp only [offer,ha,if_pos hjs,Option.some.injEq] at h
        subst p
        exact ⟨hall _ _,hall _ _⟩
      · simp only [offer,ha,if_neg hjs,Option.some.injEq] at h
        subst p
        exact ⟨hall _ _,hall _ _⟩

/-- All local choices are simultaneously admissible for the refined menu. -/
noncomputable def selected (plan : CoverPlan k) (R : Fin 3 → RegularRecord k q) (j : Fin 3) :
    SelectedPieces (R j).val where
  rival i := plan.offer (fun l => (R l).val.witness) i j (dateShape _ i)
  admissible i _ h := plan.offer_admissible _ i j _ h


private theorem sole_of_shared {own other : Construction.Path k q} {i : Fin k} {x : Good k q}
    (he : other i = own i) (ho : sole own i x)
    (hmiss : ∀ d, d ≠ i → x (other d) ≠ d) : sole other i x := by
  intro d
  constructor
  · intro h
    by_contra hn
    exact hmiss d hn h
  · intro hd
    subst d
    rw [he]
    exact (ho i).mpr rfl

private theorem sole_pair_of_mate {W : Fin 3 → Construction.Path k q} {i : Fin k} {x : Good k q}
    {s j : Fin 3} (hjs : j ≠ s) (h1 : sole (W j) i x) (h2 : sole (W (mate s j)) i x) :
    sole (W (rivals s).1) i x ∧ sole (W (rivals s).2) i x := by
  rcases mate_pair s j hjs with ⟨hj,hm⟩ | ⟨hj,hm⟩
  · rw [hj] at h1
    rw [hm] at h2
    exact ⟨h1,h2⟩
  · rw [hj] at h1
    rw [hm] at h2
    exact ⟨h2,h1⟩

private theorem sole_all_of_rivals {W : Fin 3 → Construction.Path k q} {i : Fin k} {x : Good k q}
    {j : Fin 3} (h : ∀ l, W l i = W j i) (hown : sole (W j) i x)
    (hr : ∀ d, d ≠ i → x (W (rivals j).1 d) ≠ d ∧ x (W (rivals j).2 d) ≠ d) :
    ∀ l, sole (W l) i x := by
  intro l
  rcases rivals_classify j l with rfl | rfl | rfl
  · exact hown
  · exact sole_of_shared (h _) hown (fun d hd => (hr d hd).1)
  · exact sole_of_shared (h _) hown (fun d hd => (hr d hd).2)

/-- Returned shared hits are accounted for once at the date on which the
two equal columns were used. Clean triples are tracked in a separate set. -/
def sharedReturn (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) (i : Fin k)
    (x : Good k q) : DateShape W i → Prop
  | .clean _ => False
  | .paired s _ =>
    if plan.paired i && decide (Schedule.early i) then
      sole (W (rivals s).1) i x ∧ sole (W (rivals s).2) i x ∧
        ∃ d ∈ plan.eligible, sole (W s) d x
    else False
  | .unanimous _ => match plan.common i with
    | .omitAll => False
    | .all => ∀ j, sole (W j) i x
    | .pair s => sole (W (rivals s).1) i x ∧ sole (W (rivals s).2) i x

theorem accepts_return (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (i : Fin k) (j : Fin 3) (shape : DateShape W i) {p : RivalPiece k q} {x : Good k q}
    (h : plan.offer W i j shape = some p) (hown : sole (W j) i x)
    (haccept : p.accepts i x) (hall : ∀ l, ¬misses (W l) x) :
    plan.sharedReturn W i x shape ∨ x ∈ soleTripleGoods W plan.triples := by
  classical
  cases shape with
  | clean hc =>
    simp only [offer,Option.some.injEq] at h
    subst p
    change misses (W (rivals j).1) x ∨ misses (W (rivals j).2) x ∨
      ∃ z ∈ selectorSection plan.triples j (rivals j).1 (rivals j).2 i,
        sole (W (rivals j).1) z.1 x ∧ sole (W (rivals j).2) z.2 x at haccept
    rcases haccept with hm | hm | ⟨z,hz,hl,hr⟩
    · exact (hall _ hm).elim
    · exact (hall _ hm).elim
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hi⟩ := mem_filter.mp ht
    refine Or.inr (mem_filter.mpr ⟨mem_univ _,t,hm,?_⟩)
    intro l
    rcases rivals_classify j l with rfl | rfl | rfl
    · simpa only [hi] using hown
    · exact hl
    · exact hr
  | paired s hp =>
    by_cases hjs : j=s
    · subst j
      simp [offer] at h
      subst p
      exact (haccept.elim (hall _) (hall _)).elim
    · by_cases he : plan.paired i && decide (Schedule.early i)
      · simp only [offer,if_neg hjs,if_pos he,Option.some.injEq] at h
        subst p
        rcases haccept with hm | ⟨hm,d,hd,hs⟩
        · exact (hall _ hm).elim
        · have hmate := sole_of_shared (hp.agrees hjs) hown hm
          obtain ⟨ha,hb⟩ := sole_pair_of_mate hjs hown hmate
          exact Or.inl (by rw [sharedReturn,if_pos he]; exact ⟨ha,hb,d,hd,hs⟩)
      · simp only [offer,if_neg hjs,if_neg he,Option.some.injEq] at h
        subst p
        exact (hall s haccept).elim
  | unanimous heq =>
    cases ha : plan.common i with
    | omitAll => simp [offer,ha] at h
    | all =>
      simp only [offer,ha,Option.some.injEq] at h
      subst p
      exact Or.inl (by
        rw [sharedReturn,ha]
        exact sole_all_of_rivals (fun l => heq l j) hown haccept)
    | pair s =>
      by_cases hjs : j=s
      · simp only [offer,ha,if_pos hjs,Option.some.injEq] at h
        subst p
        have hs := sole_all_of_rivals (fun l => heq l j) hown haccept
        exact Or.inl (by rw [sharedReturn,ha]; exact ⟨hs _,hs _⟩)
      · simp only [offer,ha,if_neg hjs,Option.some.injEq] at h
        subst p
        have hm := sole_of_shared (heq (mate s j) j) hown (fun d hd => (haccept d hd).1)
        exact Or.inl (by rw [sharedReturn,ha]; exact sole_pair_of_mate hjs hown hm)

theorem sharedReturn_pair (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    {i : Fin k} {x : Good k q} {shape : DateShape W i} (h : plan.sharedReturn W i x shape) :
    ∃ a b : Fin 3, a ≠ b ∧ W a i = W b i ∧ sole (W a) i x ∧ sole (W b) i x := by
  cases shape with
  | clean => exact h.elim
  | paired s hp =>
    unfold sharedReturn at h
    split_ifs at h
    · exact ⟨(rivals s).1,(rivals s).2,(rivals_distinct s).2.2,hp.shared,h.1,h.2.1⟩
    · exact h.elim
  | unanimous heq =>
    cases ha : plan.common i with
    | omitAll => simp only [sharedReturn,ha] at h
    | all =>
      rw [sharedReturn,ha] at h
      exact ⟨0,1,by decide,heq _ _,h _,h _⟩
    | pair s =>
      rw [sharedReturn,ha] at h
      exact ⟨(rivals s).1,(rivals s).2,(rivals_distinct s).2.2,heq _ _,h.1,h.2⟩

/-- The set corresponding to one shared-date return. -/
noncomputable def sharedEnvelope (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (i : Fin k) : Finset (Good k q) := by
  classical
  exact univ.filter fun x => plan.sharedReturn W i x (dateShape W i)

theorem sharedEnvelope_disjoint (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    {i j : Fin k} (hij : i ≠ j) : Disjoint (plan.sharedEnvelope W i) (plan.sharedEnvelope W j) := by
  classical
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨a,b,hab,_,ha,hb⟩ := plan.sharedReturn_pair W (mem_filter.mp hi).2
  obtain ⟨c,d,hcd,_,hc,hd⟩ := plan.sharedReturn_pair W (mem_filter.mp hj).2
  exact hij (shared_return_date_unique hab hcd ha hb hc hd)

theorem sharedEnvelope_disjoint_triple (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (i : Fin k) (hClean : ∀ t ∈ plan.triples, ∀ j, Function.Injective (fun l => W l (t j))) :
    Disjoint (plan.sharedEnvelope W i) (soleTripleGoods W plan.triples) := by
  classical
  apply disjoint_left.mpr
  intro x hx ht
  obtain ⟨a,b,hab,he,ha,_⟩ := plan.sharedReturn_pair W (mem_filter.mp hx).2
  obtain ⟨t,ht,hs⟩ := (mem_filter.mp ht).2
  exact clean_triple_disjoint_shared_return hab he ha hs (hClean t ht)

private theorem actualReturn_subset (plan : CoverPlan k) (R : Fin 3 → RegularRecord k q) :
    let W (j : Fin 3) := (R j).val.witness
    (univ.filter fun x => x ∈ allHitGoods univ (fun j => (R j).val) ∧
      ∃ j ∈ (univ : Finset (Fin 3)), x ∈ (plan.selected R j).charged) ⊆
    ((univ : Finset (Fin k)).biUnion (plan.sharedEnvelope W)) ∪ soleTripleGoods W plan.triples := by
  classical
  let W (j : Fin 3) := (R j).val.witness
  dsimp only
  intro x hx
  obtain ⟨ha,j,_,hc⟩ := (mem_filter.mp hx).2
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
  have hOpportunity : ∀ l : Fin 3, x ∈ opportunities (R l).val := by
    simpa [allHitGoods] using ha
  have hall (l : Fin 3) : ¬misses (W l) x := fun hm =>
    (not_mem_opportunities_iff_misses (R l).val x).mpr hm (hOpportunity l)
  let B := plan.selected R j
  let shape := dateShape W i
  have hi' : x ∈ B.chargeAt i := hi
  have hp := (mem_sdiff.mp (mem_inter.mp hi').1).1
  have hown : sole (W j) i x := B.unique_hit hi'
  generalize he : B.rival i = o
  cases o with
  | none => simp [SelectedPieces.piece,he] at hp
  | some p =>
    have hacc := ((B.realizes he x).mp hp).2.2
    have h := plan.accepts_return W i j shape (show plan.offer W i j shape = some p from he)
      hown hacc hall
    exact mem_union.mpr (h.imp (fun hs => mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨mem_univ _,hs⟩⟩) id)

noncomputable def stageRebate (plan : CoverPlan k) (R : Fin 3 → RegularRecord k q) (i : Fin k) : ℚ :=
  ∑ j, effectiveRebate i ((R j).val.witness i) ((plan.selected R j).piece i)

theorem shared_mass_sum (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) :
    inventoryMass ((univ : Finset (Fin k)).biUnion (plan.sharedEnvelope W)) =
      ∑ i, inventoryMass (plan.sharedEnvelope W i) := by
  classical
  unfold inventoryMass
  rw [card_biUnion (fun i _ j _ hij => plan.sharedEnvelope_disjoint W hij),Nat.cast_sum,sum_div]

private theorem aggregate_price_terms {opening joint gain shared clean err raw price : ℚ}
    (hPrice : opening+joint+gain-err-raw ≤ price)
    (hReturn : raw ≤ shared+clean) :
    opening+joint+(gain-shared)-clean-err ≤ price := by
  linarith only [hPrice,hReturn]

set_option maxHeartbeats 1000000 in
/-- A single finite cover inequality for all the refined date policies,
with each shared return charged once and clean triples charged globally. -/
theorem finite_cover_of_plan (plan : CoverPlan k) (R : Fin 3 → RegularRecord k q)
    (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover)) :
    let W (j : Fin 3) := (R j).val.witness
    3*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods univ (fun j => (R j).val)) +
      (∑ i, ((plan.stageRebate R i)/(k:ℚ)-inventoryMass (plan.sharedEnvelope W i))) -
      inventoryMass (soleTripleGoods W plan.triples) - (96/(k:ℚ)+6/(k:ℚ)^2) ≤
      ∑ j : Fin 3, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  let W (j : Fin 3) := (R j).val.witness
  let A := (univ : Finset (Fin k)).biUnion (plan.sharedEnvelope W)
  let B := soleTripleGoods W plan.triples
  have massMono : Monotone (inventoryMass (k := k) (q := q)) := by
    intro S T h
    unfold inventoryMass
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (Nat.cast_nonneg _)
  have hret := massMono (plan.actualReturn_subset R)
  have hUnion : inventoryMass (A ∪ B) ≤ inventoryMass A + inventoryMass B := by
    unfold inventoryMass
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) (Nat.cast_nonneg _)
  have h := full_inventory_price_ge_charged_budget hk hr univ R (plan.selected R) hcover
  simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  have hswap : (∑ j : Fin 3, ∑ i, effectiveRebate i (W j i)
      ((plan.selected R j).piece i)/(k:ℚ)) = ∑ i, plan.stageRebate R i/(k:ℚ) := by
    simp only [stageRebate,sum_div]
    exact sum_comm
  change _ + _ + (∑ j : Fin 3, ∑ i, effectiveRebate i (W j i)
    ((plan.selected R j).piece i)/(k:ℚ)) - _ - _ ≤ _ at h
  rw [hswap] at h
  dsimp only
  rw [sum_sub_distrib,← plan.shared_mass_sum]
  change _ + _ + (_ - inventoryMass A) - inventoryMass B - _ ≤ _
  change _ ≤ inventoryMass (A ∪ B) at hret
  have herr : 3*((32:ℚ)/k+2/(k:ℚ)^2)=96/(k:ℚ)+6/(k:ℚ)^2 := by ring
  rw [herr] at h
  refine aggregate_price_terms
    (opening := 3*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k))
    (joint := inventoryMass (allHitGoods univ (fun j => (R j).val)))
    (gain := ∑ i, plan.stageRebate R i/(k:ℚ))
    (shared := inventoryMass A) (clean := inventoryMass B)
    (err := 96/(k:ℚ)+6/(k:ℚ)^2) h ?_
  refine (le_of_eq (congrArg inventoryMass (Finset.filter_congr_decidable _ _ _))).trans
    (hret.trans hUnion)

end CoverPlan
end SubadditiveProphet.Refined.ThreeRecords
