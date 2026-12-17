import SubadditiveProphet.Budgets.RecurrenceBound
import SubadditiveProphet.Construction.OverlapEvents
import SubadditiveProphet.Refined.OpeningTransfer
import SubadditiveProphet.Refined.CoverCharges

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (inventoryMass inventoryLaw inventoryHits)
open Budgets (deletionBudget)
noncomputable section

variable {ι : Type} {k q : ℕ}

/-- Every rival used in a basic piece belongs to the current family. -/
def basicChoice (J : Finset ι) (W : ι → Construction.Path k q) : RivalPiece k q → Prop
  | .one r => ∃ j ∈ J, r = W j
  | .two r t => (∃ j ∈ J, r = W j) ∧ (∃ j ∈ J, t = W j)
  | .three r t u => (∃ j ∈ J, r = W j) ∧ (∃ j ∈ J, t = W j) ∧ (∃ j ∈ J, u = W j)
  | _ => False

theorem basicChoice_mono {J K : Finset ι} (h : J ⊆ K) {W : ι → Construction.Path k q} {p : RivalPiece k q}
    (hp : basicChoice J W p) : basicChoice K W p := by
  have h' (r : Construction.Path k q) (hr : ∃ j ∈ J, r = W j) :
      ∃ j ∈ K, r = W j := by obtain ⟨j,hj,he⟩ := hr; exact ⟨j,h hj,he⟩
  cases p with
  | one => exact h' _ hp
  | two => exact ⟨h' _ hp.1,h' _ hp.2⟩
  | three => exact ⟨h' _ hp.1,h' _ hp.2.1,h' _ hp.2.2⟩
  | sameColumn | oneDate | twoDates | sharedAndOneDate => exact hp

theorem basicChoice_misses {J : Finset ι} {W : ι → Construction.Path k q}
    {p : RivalPiece k q} {i : Fin k} {x : Good k q} (hp : basicChoice J W p) (hx : p.accepts i x) :
    ∃ j ∈ J, Construction.misses (W j) x := by
  have step (r) (hr : ∃ j ∈ J, r = W j) (hm : Construction.misses r x) :
      ∃ j ∈ J, Construction.misses (W j) x := by obtain ⟨j,hj,rfl⟩ := hr; exact ⟨j,hj,hm⟩
  cases p with
  | one => exact step _ hp hx
  | two => exact hx.elim (step _ hp.1) (step _ hp.2)
  | three => exact hx.elim (step _ hp.1) (fun h => h.elim (step _ hp.2.1) (step _ hp.2.2))
  | sameColumn | oneDate | twoDates | sharedAndOneDate => exact hp.elim

def admissibleBasicPiece (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k)
    (B : Finset (Good k q)) : Prop :=
  ∃ p : RivalPiece k q, basicChoice J W p ∧ p.admissible i (W j i) ∧
    ∀ x, x ∈ B ↔ x (W j i) = i ∧ Construction.predecessors (W j) i x ∧ p.accepts i x

def basicRebateChoices (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) : Finset ℚ := by
  classical
  exact insert 0 ((univ.filter (admissibleBasicPiece J W j i)).image (effectiveRebate i (W j i)))

def bestBasicRebate (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) : ℚ :=
  (basicRebateChoices J W j i).max' (insert_nonempty ..)

theorem bestBasicRebate_ge_zero (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) :
    0 ≤ bestBasicRebate J W j i :=
  le_max' _ _ (mem_insert_self ..)

theorem offeredBasic_le_best {J : Finset ι} {W : ι → Construction.Path k q} {j : ι} {i : Fin k}
    {B : Finset (Good k q)} (h : admissibleBasicPiece J W j i B) :
    effectiveRebate i (W j i) B ≤ bestBasicRebate J W j i := by
  classical
  apply le_max'
  exact mem_insert_of_mem (mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)

theorem bestBasicRebate_mono {J K : Finset ι} (h : J ⊆ K) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) :
    bestBasicRebate J W j i ≤ bestBasicRebate K W j i := by
  classical
  have hm : bestBasicRebate J W j i ∈ basicRebateChoices J W j i := max'_mem _ _
  rcases mem_insert.mp hm with h₀ | hB
  · rw [h₀]
    exact bestBasicRebate_ge_zero K W j i
  · obtain ⟨B,hB,hEq⟩ := mem_image.mp hB
    obtain ⟨p,hp,ha,hR⟩ := (mem_filter.mp hB).2
    rw [← hEq]
    exact offeredBasic_le_best ⟨p,basicChoice_mono h hp,ha,hR⟩

def averageBasicRebate (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) : ℚ :=
  (∑ i, bestBasicRebate J W j i) / (k:ℚ)

theorem averageBasicRebate_mono {J K : Finset ι} (h : J ⊆ K) (W : ι → Construction.Path k q) (j : ι) :
    averageBasicRebate J W j ≤ averageBasicRebate K W j :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => bestBasicRebate_mono h W j i) (Nat.cast_nonneg _)

/-- The basic column budget at the original opening price. It makes sense
even for a subfamily that does not cover the full inventory. -/
def basicBudget [DecidableEq ι] (hk : 0 < k) (ambient : Finset ι)
    (W : ι → Construction.Path k q) (J : Finset ι) : ℚ :=
  deletionBudget (inventoryLaw k q hk) (inventoryHits ambient W)
    (baseOpeningOnGrid k-SubadditiveProphet.Schedule.c k) (fun U => averageBasicRebate U W) J

private def basicPiece (W : ι → Construction.Path k q) (j : ι) (i : Fin k)
    (p : RivalPiece k q) : Finset (Good k q) := by
  classical
  exact univ.filter fun x =>
    x (W j i) = i ∧ Construction.predecessors (W j) i x ∧ p.accepts i x

private theorem exists_best_rival (J : Finset ι) (W : ι → Construction.Path k q) (j : ι) (i : Fin k) :
    ∃ o : Option (RivalPiece k q),
      (∀ p, o = some p → basicChoice J W p ∧ p.admissible i (W j i) ∧
        bestBasicRebate J W j i =
          effectiveRebate i (W j i) (basicPiece W j i p)) ∧
      (o = none → bestBasicRebate J W j i = 0) := by
  classical
  have h : bestBasicRebate J W j i ∈ basicRebateChoices J W j i := max'_mem _ _
  rcases mem_insert.mp h with hzero | hm
  · exact ⟨none,by simp,fun _ => hzero⟩
  · obtain ⟨B,hB,hEq⟩ := mem_image.mp hm
    obtain ⟨p,hP,hA,hRealize⟩ := (mem_filter.mp hB).2
    have h' : basicPiece W j i p = B := by
      ext x
      simpa only [basicPiece,mem_filter,mem_univ,true_and] using (hRealize x).symm
    refine ⟨some p, ?_, by simp⟩
    intro q hq
    cases Option.some.inj hq
    exact ⟨hP,hA,by rw [h',hEq]⟩

/-- The actual final menu pays the column-only budget and the extra opening
credit, up to the uniform missing-allocation error. -/
theorem full_cover_ge_basic_budget [DecidableEq ι] (hk : 1 < k)
    (hr : SubadditiveProphet.Schedule.r k ≤ 3/8) (J : Finset ι) (R : ι → RegularRecord k q)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun j => (R j).val.leftover)) :
    basicBudget (show 0 < k by omega) J (fun j => (R j).val.witness) J +
      (J.card:ℚ)*finiteCredit - (J.card:ℚ)*(32/(k:ℚ)+2/(k:ℚ)^2) ≤
      ∑ j ∈ J, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q) := by
  classical
  have hk₀ : 0 < k := by omega
  let W : ι → Construction.Path k q := fun j => (R j).val.witness
  choose o ho hnone using fun j i => exists_best_rival J W j i
  let B (j : ι) : SelectedPieces (R j).val :=
    ⟨o j, fun i p h => (ho j i p h).2.1⟩
  have hBest (j : ι) (i : Fin k) :
      effectiveRebate i (W j i) ((B j).piece i) = bestBasicRebate J W j i := by
    cases h : o j i with
    | none =>
      have he : (B j).piece i = ∅ := by simp [B,SelectedPieces.piece,h]
      rw [he,effectiveRebate_empty i (W j i) (Schedule.breakpoint_bounds hk hr i),hnone j i h]
    | some p =>
      have hEq := (ho j i p h).2.2
      exact (show effectiveRebate i (W j i) ((B j).piece i) = _ by
          simp only [B,SelectedPieces.piece,h,basicPiece,W]).trans hEq.symm
  have hRet : (univ.filter fun x => x ∈ Construction.allHitGoods J (fun j => (R j).val) ∧
      ∃ j ∈ J, x ∈ (B j).charged) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hAll,j,_,hxj⟩ := (mem_filter.mp hx).2
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hxj
    have hxpiece := (mem_sdiff.mp (mem_inter.mp hxi).1).1
    cases h : o j i with
    | none => simp [B,SelectedPieces.piece,h] at hxpiece
    | some p =>
      have hxAccept : p.accepts i x := ((SelectedPieces.realizes (B j) h x).mp hxpiece).2.2
      obtain ⟨l,hl,hm⟩ := basicChoice_misses (ho j i p h).1 hxAccept
      exact (Construction.not_mem_opportunities_iff_misses _ _).mpr hm ((mem_filter.mp hAll).2 l hl)
  have h := full_inventory_price_ge_charged_budget hk hr J R B hcover
  change _ + _ + (∑ j ∈ J, ∑ i, effectiveRebate i (W j i) ((B j).piece i)/(k:ℚ)) - _ - _ ≤ _ at h
  simp only [hRet,hBest] at h
  have havg (j : ι) : ∑ i, bestBasicRebate J W j i/(k:ℚ) = averageBasicRebate J W j := by
    rw [← sum_div]; rfl
  simp only [havg] at h
  rw [show inventoryMass (∅ : Finset (Good k q)) = 0 by simp [inventoryMass], sub_zero] at h
  unfold basicBudget deletionBudget
  rw [Construction.wholeHitProbability_inventory hk₀ J J W Subset.rfl,
    Construction.jointHitGoods_eq_allHitGoods J (fun j => (R j).val)]
  unfold baseOpeningOnGrid
  linarith only [h]


end
end SubadditiveProphet.Refined
