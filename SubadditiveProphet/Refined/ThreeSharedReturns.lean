import SubadditiveProphet.Refined.ThreeCoverChoices
import SubadditiveProphet.Refined.TwoReturns

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset CommonPartition Construction
open SubadditiveProphet.Schedule (w)
open SubadditiveProphet.Budgets.ThreeInventory (rivals)

variable {k q : ℕ}

/-- Returns on unanimously chosen all-three actions, aggregated before the
finite-to-independent comparison. -/
noncomputable def allSharedReturns (W : Fin 3 → Construction.Path k q) (I : Finset (Fin k)) :
    Finset (Good k q) := by
  classical
  exact univ.filter fun x => ∃ i ∈ I, ∀ j, sole (W j) i x

theorem allSharedReturns_mass_approx (hk : 0 < k) (W : Fin 3 → Construction.Path k q)
    (I : Finset (Fin k)) (hShared : ∀ i ∈ I, ∀ j, W j i = W 0 i) :
    |inventoryMass (allSharedReturns W I)-(I.card:ℚ)*(1/(k:ℚ))*
      (w k)^(overlapTestCount univ W-1)| ≤ 9/(k:ℚ) := by
  classical
  let J : Finset (Fin 3) := univ
  let dates (_ : Fin 3) : Finset (Fin k) := univ
  let A := maskedLabels J W dates
  let atom (j : Fin 3) (i : Fin k) : Σ l, A l := MaskPattern.atom (j,i) (by simp [J,dates])
  let tag (i : I) : Finset (Σ l, A l) := {atom 0 i.val}
  have atomExt {a b : Σ l, A l} (hc : a.1=b.1) (hi : a.2.val=b.2.val) : a=b := by
    rcases a with ⟨a,e⟩
    rcases b with ⟨b,f⟩
    dsimp at hc hi
    subst b
    rw [Subtype.ext hi]
  have hTag (i : I) (j : Fin 3) (d : Fin k) : atom j d ∈ tag i ↔ d=i.val := by
    rw [show atom j d ∈ tag i ↔ atom j d = atom 0 i.val from mem_singleton]
    constructor
    · exact congrArg (fun a : Σ l,A l => a.2.val)
    · rintro rfl
      exact atomExt (hShared _ i.property j) rfl
  have hInj : Function.Injective tag := by
    intro i j h
    have hm : atom 0 i.val ∈ tag j := by rw [← h]; exact mem_singleton_self _
    exact Subtype.ext ((hTag j 0 i.val).mp hm)
  have hMatch (i : I) (x : Good k q) : hitReport A x = tag i ↔ ∀ j, sole (W j) i.val x := by
    constructor
    · intro h j d
      change x (atom j d).1 = (atom j d).2.val ↔ _
      rw [← mem_hitReport,h,hTag]
    · intro h
      ext a
      obtain ⟨j,_,hc,_⟩ := mem_maskedLabels.mp a.2.property
      have ha : a = atom j a.2.val := atomExt hc.symm rfl
      rw [ha,mem_hitReport,hTag]
      exact h j a.2.val
  have he : (univ.filter fun x => hitReport A x ∈ (univ : Finset I).image tag) =
      allSharedReturns W I := by
    ext x
    simp only [allSharedReturns,mem_filter,mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,(hMatch i x).mp hi.symm⟩,
      fun ⟨i,hi,hs⟩ => ⟨⟨i,hi⟩,((hMatch ⟨i,hi⟩ x).mpr hs).symm⟩⟩
  have h := masked_pattern_union_approx hk J W dates (univ : Finset I) tag 1
    hInj.injOn (fun i _ => card_singleton (atom 0 i.val))
  change |inventoryMass (univ.filter fun x => hitReport A x ∈ (univ : Finset I).image tag)-_| ≤ _ at h
  rw [he] at h
  simpa [J,dates,maskedTestCount,overlapTestCount,show (3:ℚ)^2=9 by norm_num] using h

/-- Choosing two records at a unanimous date returns only a two-path
envelope, so the third record imposes no additional charge. -/
theorem chosenPairReturns_mass_approx (hk : 0 < k) (W : Fin 3 → Construction.Path k q)
    (I : Finset (Fin k)) (s : Fin 3)
    (hShared : ∀ i ∈ I, W (rivals s).1 i = W (rivals s).2 i) :
    let P : Fin 2 → Construction.Path k q := ![W (rivals s).1,W (rivals s).2]
    |inventoryMass (TwoBaseline.sharedEnvelope P I)-(I.card:ℚ)*(1/(k:ℚ))*
      (w k)^(overlapTestCount univ P-1)| ≤ 4/(k:ℚ) := by
  simpa using TwoBaseline.sharedEnvelope_approx hk (![W (rivals s).1,W (rivals s).2]) I hShared


inductive SharedKind where
  | all
  | unanimousPair (singleton : Fin 3)
  | mixedPair (singleton : Fin 3)
deriving DecidableEq

namespace CoverPlan

def sharedKind (plan : CoverPlan k) {W : Fin 3 → Construction.Path k q} {i : Fin k} :
    DateShape W i → Option SharedKind
  | .clean _ => none
  | .paired s _ => if plan.paired i && decide (Schedule.early i) then some (.mixedPair s) else none
  | .unanimous _ =>
    match plan.common i with
    | .omitAll => none
    | .all => some .all
    | .pair s => some (.unanimousPair s)

noncomputable def datesFor (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) (g : SharedKind) :
    Finset (Fin k) := univ.filter fun i => plan.sharedKind (dateShape W i) = some g

abbrev rotatedPaths (W : Fin 3 → Construction.Path k q) (s : Fin 3) : Fin 3 → Construction.Path k q :=
  ![W (rivals s).1,W (rivals s).2,W s]

abbrev chosenPairPaths (W : Fin 3 → Construction.Path k q) (s : Fin 3) : Fin 2 → Construction.Path k q :=
  ![W (rivals s).1,W (rivals s).2]

theorem all_shared_spec (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) {i : Fin k}
    (hi : i ∈ plan.datesFor W .all) :
    (∀ j, W j i = W 0 i) ∧
    ∀ x, x ∈ plan.sharedEnvelope W i ↔ ∀ j, sole (W j) i x := by
  classical
  have h := (mem_filter.mp hi).2
  rcases hshape : dateShape W i with hc | ⟨s,hp⟩ | ha
  · simp [sharedKind,hshape] at h
  · simp only [hshape,sharedKind] at h
    split_ifs at h
    simp at h
  · cases hx : plan.common i <;> simp [hshape,sharedKind,hx] at h
    exact ⟨fun j => ha j 0,fun x => by simp [sharedEnvelope,sharedReturn,hshape,hx]⟩

theorem unanimous_pair_spec (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) {i : Fin k} {s : Fin 3}
    (hi : i ∈ plan.datesFor W (.unanimousPair s)) :
    W (rivals s).1 i = W (rivals s).2 i ∧
    ∀ x, x ∈ plan.sharedEnvelope W i ↔ sole (W (rivals s).1) i x ∧ sole (W (rivals s).2) i x := by
  classical
  have h := (mem_filter.mp hi).2
  rcases hshape : dateShape W i with hc | ⟨s',hp⟩ | ha
  · simp [sharedKind,hshape] at h
  · simp only [hshape,sharedKind] at h
    split_ifs at h
    simp at h
  · cases hx : plan.common i with
    | omitAll => simp [hshape,sharedKind,hx] at h
    | all => simp [hshape,sharedKind,hx] at h
    | pair s' =>
      simp [hshape,sharedKind,hx] at h
      subst s'
      exact ⟨ha _ _,fun x => by simp [sharedEnvelope,sharedReturn,hshape,hx]⟩

theorem mixed_pair_spec (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) {i : Fin k} {s : Fin 3}
    (hi : i ∈ plan.datesFor W (.mixedPair s)) :
    PairAt W i s ∧ plan.sharedEnvelope W i =
      sharedPairReturn (W (rivals s).1) (W (rivals s).2) (W s) i plan.eligible := by
  classical
  have h := (mem_filter.mp hi).2
  rcases hshape : dateShape W i with hc | ⟨s',hp⟩ | ha
  · simp [sharedKind,hshape] at h
  · simp only [hshape,sharedKind] at h
    split_ifs at h with hEnabled
    · simp only [Option.some.injEq,SharedKind.mixedPair.injEq] at h
      subst s'
      refine ⟨hp,?_⟩
      ext x
      simp [sharedEnvelope,sharedReturn,hshape,hEnabled,sharedPairReturn]
  · cases hx : plan.common i <;> simp [hshape,sharedKind,hx] at h

theorem all_group_mass (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) (hk : 0 < k) :
    let I := plan.datesFor W .all
    |inventoryMass (I.biUnion (plan.sharedEnvelope W)) -
      (I.card:ℚ)*(1/(k:ℚ))*(w k)^(overlapTestCount univ W-1)| ≤ 9/(k:ℚ) := by
  classical
  let I := plan.datesFor W .all
  have he : I.biUnion (plan.sharedEnvelope W) = allSharedReturns W I := by
    ext x
    simp only [mem_biUnion,allSharedReturns,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨i,hi,((plan.all_shared_spec W hi).2 x).mp hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨i,hi,((plan.all_shared_spec W hi).2 x).mpr hx⟩
  change |inventoryMass (I.biUnion (plan.sharedEnvelope W)) - _| ≤ _
  rw [he]
  exact allSharedReturns_mass_approx hk W I (fun _ hi => (plan.all_shared_spec W hi).1)

theorem unanimous_pair_group_mass (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (hk : 0 < k) (s : Fin 3) :
    let I := plan.datesFor W (.unanimousPair s)
    |inventoryMass (I.biUnion (plan.sharedEnvelope W)) -
      (I.card:ℚ)*(1/(k:ℚ))*(w k)^(overlapTestCount univ (chosenPairPaths W s)-1)| ≤ 4/(k:ℚ) := by
  classical
  let I := plan.datesFor W (.unanimousPair s)
  have he : I.biUnion (plan.sharedEnvelope W) = TwoBaseline.sharedEnvelope (chosenPairPaths W s) I := by
    ext x
    simp only [mem_biUnion,TwoBaseline.sharedEnvelope,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,hx⟩
      exact ⟨i,hi,((plan.unanimous_pair_spec W hi).2 x).mp hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨i,hi,((plan.unanimous_pair_spec W hi).2 x).mpr hx⟩
  change |inventoryMass (I.biUnion (plan.sharedEnvelope W)) - _| ≤ _
  rw [he]
  exact chosenPairReturns_mass_approx hk W I s (fun _ hi => (plan.unanimous_pair_spec W hi).1)

theorem mixed_pair_group_mass (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (hk : 0 < k) (s : Fin 3)
    (hClean : ∀ d ∈ plan.eligible, Function.Injective (fun j => rotatedPaths W s j d)) :
    let I := plan.datesFor W (.mixedPair s)
    |inventoryMass (I.biUnion (plan.sharedEnvelope W)) -
      (I.card:ℚ)*(plan.eligible.card:ℚ)*(1/(k:ℚ))^2*
        (w k)^(overlapTestCount univ (rotatedPaths W s)-2)| ≤ 9/(k:ℚ) := by
  classical
  let I := plan.datesFor W (.mixedPair s)
  have hp (i : Fin k) (hi : i ∈ I) : PairAt W i s := (plan.mixed_pair_spec W hi).1
  have he : I.biUnion (plan.sharedEnvelope W) =
      I.biUnion (fun i => sharedPairReturn (W (rivals s).1) (W (rivals s).2) (W s) i plan.eligible) :=
    biUnion_congr rfl (fun _ hi => (plan.mixed_pair_spec W hi).2)
  change |inventoryMass (I.biUnion (plan.sharedEnvelope W)) - _| ≤ _
  rw [he]
  exact sharedPair_returns_mass_approx hk _ _ _ I plan.eligible
    (fun i hi => (hp i hi).shared.symm) (fun i hi => (hp i hi).distinct) hClean


private theorem kind_present_of_return (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    {i : Fin k} {x : Good k q} {shape : DateShape W i} (h : plan.sharedReturn W i x shape) :
    ∃ g, plan.sharedKind shape = some g := by
  cases shape with
  | clean => exact h.elim
  | paired s hp =>
    by_cases he : plan.paired i && decide (Schedule.early i)
    · exact ⟨.mixedPair s,by simp [sharedKind,he]⟩
    · simp [sharedReturn,he] at h
  | unanimous he =>
    cases hg : plan.common i with
    | omitAll => simp [sharedReturn,hg] at h
    | all => exact ⟨.all,by simp [sharedKind,hg]⟩
    | pair s => exact ⟨.unanimousPair s,by simp [sharedKind,hg]⟩

def groupFee (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) : SharedKind → ℚ
  | .all => (w k)^(overlapTestCount univ W-1)
  | .unanimousPair s => (w k)^(overlapTestCount univ (chosenPairPaths W s)-1)
  | .mixedPair s => (plan.eligible.card:ℚ)*(1/(k:ℚ))*
    (w k)^(overlapTestCount univ (rotatedPaths W s)-2)

noncomputable def groupPrice (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q) (g : SharedKind) : ℚ :=
  ((plan.datesFor W g).card:ℚ)*(1/(k:ℚ))*plan.groupFee W g

/-- The finite three-record cover pays the group density once. The total
categorical error is uniform in the number of dates and in the paths. -/
theorem shared_return_budget (plan : CoverPlan k) (W : Fin 3 → Construction.Path k q)
    (hk : 0 < k)
    (hClean : ∀ s d, d ∈ plan.eligible → Function.Injective (fun j => rotatedPaths W s j d)) :
    inventoryMass ((univ : Finset (Fin k)).biUnion (plan.sharedEnvelope W)) ≤
      plan.groupPrice W .all + (∑ s, plan.groupPrice W (.unanimousPair s)) +
        (∑ s, plan.groupPrice W (.mixedPair s)) + 48/(k:ℚ) := by
  classical
  let group (g : SharedKind) := (plan.datesFor W g).biUnion (plan.sharedEnvelope W)
  let U := (univ : Finset (Fin 3)).biUnion (fun s => group (.unanimousPair s))
  let M := (univ : Finset (Fin 3)).biUnion (fun s => group (.mixedPair s))
  have hSub : (univ : Finset (Fin k)).biUnion (plan.sharedEnvelope W) ⊆ (group .all ∪ U) ∪ M := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨g,hg⟩ := plan.kind_present_of_return W (mem_filter.mp hi).2
    have hDate : i ∈ plan.datesFor W g := mem_filter.mpr ⟨mem_univ _,hg⟩
    have hGroup : x ∈ group g := mem_biUnion.mpr ⟨i,hDate,hi⟩
    cases g with
    | all => exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hGroup)))
    | unanimousPair s => exact mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_biUnion.mpr ⟨s,mem_univ _,hGroup⟩))))
    | mixedPair s => exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨s,mem_univ _,hGroup⟩))
  have massMono : Monotone (inventoryMass (k := k) (q := q)) := by
    intro S T h
    unfold inventoryMass
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h) (Nat.cast_nonneg _)
  have massUnion (A B : Finset (Good k q)) : inventoryMass (A ∪ B) ≤ inventoryMass A+inventoryMass B := by
    unfold inventoryMass
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le A B) (Nat.cast_nonneg _)
  have massBiUnion (S : Fin 3 → Finset (Good k q)) :
      inventoryMass (univ.biUnion S) ≤ ∑ s, inventoryMass (S s) := by
    unfold inventoryMass
    rw [← sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (Nat.cast_nonneg _)
  have hAll := (abs_le.mp (plan.all_group_mass W hk)).2
  have hU (s : Fin 3) : inventoryMass (group (.unanimousPair s)) ≤
      plan.groupPrice W (.unanimousPair s)+4/(k:ℚ) := by
    have h := (abs_le.mp (plan.unanimous_pair_group_mass W hk s)).2
    exact sub_le_iff_le_add.mp h |>.trans_eq (by rw [groupPrice,groupFee,add_comm])
  have hM (s : Fin 3) : inventoryMass (group (.mixedPair s)) ≤
      plan.groupPrice W (.mixedPair s)+9/(k:ℚ) := by
    have h := (abs_le.mp (plan.mixed_pair_group_mass W hk s (hClean s))).2
    have he := sub_le_iff_le_add.mp h
    refine he.trans_eq ?_
    unfold groupPrice groupFee
    ring
  have hUs := (massBiUnion (fun s => group (.unanimousPair s))).trans (sum_le_sum (fun s _ => hU s))
  have hMs := (massBiUnion (fun s => group (.mixedPair s))).trans (sum_le_sum (fun s _ => hM s))
  have hJoined := (massMono hSub).trans ((massUnion _ _).trans
    (add_le_add (massUnion _ _) (le_refl _)))
  have hAll' : inventoryMass (group .all) ≤ plan.groupPrice W .all+9/(k:ℚ) := by
    exact sub_le_iff_le_add.mp hAll |>.trans_eq (by rw [groupPrice,groupFee,add_comm])
  calc
    _ ≤ (plan.groupPrice W .all+9/(k:ℚ)) +
        (∑ s, (plan.groupPrice W (.unanimousPair s)+4/(k:ℚ))) +
        (∑ s, (plan.groupPrice W (.mixedPair s)+9/(k:ℚ))) :=
      hJoined.trans (add_le_add (add_le_add hAll' hUs) hMs)
    _ = _ := by simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat]; ring


/-- The finite price bound with grouped Bernoulli-return coefficients.
All finite coupling errors shown here vanish uniformly. -/
theorem finite_cover_of_group_fees (plan : CoverPlan k) (R : Fin 3 → RegularRecord k q)
    (hk : 1 < k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8)
    (hcover : (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover))
    (hClean : let W (j : Fin 3) := (R j).val.witness
      ∀ s d, d ∈ plan.eligible → Function.Injective (fun j => rotatedPaths W s j d)) :
    let W (j : Fin 3) := (R j).val.witness
    3*(Schedule.openingOnGrid k-SubadditiveProphet.Schedule.c k) +
      inventoryMass (allHitGoods univ (fun j => (R j).val)) +
      (∑ i, plan.stageRebate R i/(k:ℚ)) -
      (plan.groupPrice W .all + (∑ s, plan.groupPrice W (.unanimousPair s)) +
        (∑ s, plan.groupPrice W (.mixedPair s))) -
      inventoryMass (soleTripleGoods W plan.triples) - (144/(k:ℚ)+6/(k:ℚ)^2) ≤
      ∑ j : Fin 3, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  let W (j : Fin 3) := (R j).val.witness
  have h := plan.finite_cover_of_plan R hk hr hcover
  dsimp only at h ⊢
  rw [sum_sub_distrib,← plan.shared_mass_sum] at h
  have hm := plan.shared_return_budget W (by omega) hClean
  have he : (144/(k:ℚ)+6/(k:ℚ)^2) = (96/(k:ℚ)+6/(k:ℚ)^2)+48/(k:ℚ) := by ring
  rw [he]
  linarith only [h,hm]

end CoverPlan

end SubadditiveProphet.Refined.ThreeRecords
