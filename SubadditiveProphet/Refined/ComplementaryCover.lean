import SubadditiveProphet.Refined.HitEvents
import SubadditiveProphet.Refined.Rebates

namespace SubadditiveProphet.Refined
open Finset CommonPartition
noncomputable section

namespace ComplementaryCover

variable {k q : ℕ}

def bulkUnion {i : Fin k} {col : Column k q}
    (J : Finset {B : Finset (Good k q) // offered i col B}) : Finset (Good k q) :=
  J.biUnion Subtype.val

def bulkPrice {i : Fin k} {col : Column k q}
    (J : Finset {B : Finset (Good k q) // offered i col B}) : ℚ :=
  ∑ B ∈ J, (localMenu i col).price (Sum.inr B)

theorem bulkUnion_subset {i : Fin k} {col : Column k q}
    (J : Finset {B : Finset (Good k q) // offered i col B}) : bulkUnion J ⊆ slice col i := by
  intro x hx
  obtain ⟨B,_,hxB⟩ := mem_biUnion.mp hx
  obtain ⟨_,_,_,_,h⟩ := B.property
  exact mem_slice.mpr ((h x).mp hxB).1

set_option maxHeartbeats 1000000 in
/-- A cheapest complementary cover supplies a bulk union whose saving
bounds the complementary grant's value, after charging the overlap
with the original grant. -/
theorem exists_bulk_complement_bound (i : Fin k) (col : Column k q) (L : Finset (Good k q)) :
    ∃ J : Finset {B : Finset (Good k q) // offered i col B},
      bulkPrice J ≤ 1 ∧
      let H := slice col i
      let m : ℚ := H.card
      let B := bulkUnion J
      let R := SubadditiveProphet.Schedule.lam i
      ((H \ L).card - (baseSliceValue i col).value (H \ L))/m ≤
        R*((B.card:ℚ)/m - bulkPrice J) - R*((B ∩ L).card:ℚ)/m := by
  classical
  let H := slice col i
  let m : ℚ := H.card
  let R := SubadditiveProphet.Schedule.lam i
  let X := H \ L
  let C := localMenu i col
  have hR : 0 ≤ R := (SubadditiveProphet.Schedule.lam_mem i).1
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  obtain ⟨K,hK,hcost⟩ := C.optimal_cover X
  let J := K.toRight
  let B := bulkUnion J
  have hv : (baseSliceValue i col).value X = m*(((1-R)/m)*X.card + R*C.value X) := by
    change m*(((1-R)/m)*((X ∩ H).card:ℚ) + R*C.value (X ∩ H)) = _
    rw [inter_eq_left.mpr sdiff_subset]
  have hX : X \ B ⊆ K.toLeft := by
    intro x hx
    obtain ⟨p,hp,hxP⟩ := mem_biUnion.mp (hK (mem_sdiff.mp hx).1)
    cases p with
    | inl y =>
      change x ∈ {y} at hxP
      exact (mem_singleton.mp hxP) ▸ mem_toLeft.mpr hp
    | inr b =>
      exact ((mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨b,mem_toRight.mpr hp,hxP⟩)).elim
  have hCost : ((X \ B).card:ℚ)/m+bulkPrice J ≤ C.value X := by
    rw [hcost,CoverMenu.cost,sum_sum_eq_sum_toLeft_add_sum_toRight]
    change _ ≤ (∑ _ ∈ K.toLeft, 1/m) + bulkPrice J
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    have hcard : ((X \ B).card : ℚ) ≤ K.toLeft.card := by exact_mod_cast card_le_card hX
    exact add_le_add_left (div_le_div_of_nonneg_right hcard hm.le) _
  have hOne : C.value X ≤ 1 := by
    have h := Construction.singleton_bound C.valuation X (1/m)
      (fun x _ => C.value_le_piece (Sum.inl x) Subset.rfl)
    rw [mul_one_div] at h
    have hc : (X.card:ℚ) ≤ H.card := by exact_mod_cast card_le_card (sdiff_subset : X ⊆ H)
    exact h.trans ((div_le_one hm).mpr hc)
  refine ⟨J,by linarith only [hOne,hCost,show 0 ≤ ((X \ B).card:ℚ)/m by positivity],?_⟩
  change ((X.card:ℚ)-(baseSliceValue i col).value X)/m ≤
    R*((B.card:ℚ)/m-bulkPrice J)-R*((B ∩ L).card:ℚ)/m
  have hCard : (X \ B).card + B.card = X.card + (B ∩ L).card := by
    have hpart : B \ X = B ∩ L := by
      ext x
      have hb := @bulkUnion_subset k q i col J x
      simp only [X,H,B,mem_sdiff,mem_inter]
      tauto
    have h₁ := card_sdiff_add_card_inter X B
    have h₂ := card_sdiff_add_card_inter B X
    rw [hpart,inter_comm B X] at h₂
    omega
  have hc : ((X \ B).card:ℚ)/m+B.card/m = X.card/m+(B ∩ L).card/m := by
    rw [← add_div,← add_div]
    exact congrArg (fun x : ℚ => x/m) (by exact_mod_cast hCard)
  rw [hv,sub_div,mul_div_cancel_left₀ _ hm.ne']
  calc
    _ = R*(X.card/m-C.value X) := by ring
    _ ≤ R*(X.card/m-((X \ B).card/m+bulkPrice J)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hCost _) hR
    _ = _ := by linear_combination -R*hc

/-- A family of bulk pieces together with the remaining singletons bounds
the full-part value from above. -/
theorem full_slice_le_bulk_extension (i : Fin k) (col : Column k q)
    (J : Finset {B : Finset (Good k q) // offered i col B}) :
    let H := slice col i
    let m : ℚ := H.card
    let R := SubadditiveProphet.Schedule.lam i
    (baseSliceValue i col).value H / m ≤ 1-R*((bulkUnion J).card/m-bulkPrice J) := by
  classical
  let H := slice col i
  let m : ℚ := H.card
  let R := SubadditiveProphet.Schedule.lam i
  let C := localMenu i col
  let B := bulkUnion J
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hsub : B ⊆ H := bulkUnion_subset J
  have hB : C.value B ≤ bulkPrice J := by
    have hcover : C.covers (J.map Function.Embedding.inr) B := by
      intro x hx
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨Sum.inr b,mem_map.mpr ⟨b,hb,rfl⟩,hxb⟩
    simpa only [CoverMenu.cost,sum_map,bulkPrice,Function.Embedding.inr_apply] using C.value_le_cost hcover
  have he : B ∪ (H \ B) = H := by ext x; have h := @hsub x; simp; tauto
  have hRest := Construction.singleton_bound C.valuation (H \ B) (1/m)
    (fun x _ => C.value_le_piece (Sum.inl x) Subset.rfl)
  have h := C.value_subadditive B (H \ B)
  rw [he] at h
  have hVal := h.trans (add_le_add hB hRest)
  have hEq : (((H \ B).card:ℚ))*(1/m) = 1-(B.card:ℚ)/m := by
    rw [card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),mul_one_div,sub_div]
    change m/m - _ = _
    rw [div_self hm.ne']
  rw [hEq] at hVal
  have hOut := mul_le_mul_of_nonneg_left hVal (SubadditiveProphet.Schedule.lam_mem i).1
  change m*(((1-R)/m)*((H ∩ H).card:ℚ)+R*C.value (H ∩ H))/m ≤ _
  rw [inter_self,mul_div_cancel_left₀ _ hm.ne']
  change (1-R)/m*m+R*C.value H ≤ _
  rw [div_mul_cancel₀ _ hm.ne']
  nlinarith only [hOut]

/-- Extending a bulk cover pays at most for the two original lists of pieces.
Pieces already present in the original cover are allowed. -/
theorem bulk_saving_add_le {i : Fin k} {col : Column k q}
    (J K : Finset {B : Finset (Good k q) // offered i col B}) :
    let m : ℚ := (slice col i).card
    ((bulkUnion J).card/m-bulkPrice J) + ((bulkUnion K).card/m-bulkPrice K) -
      ((bulkUnion J ∩ bulkUnion K).card:ℚ)/m ≤
      (bulkUnion (J ∪ K)).card/m-bulkPrice (J ∪ K) := by
  classical
  have hU : bulkUnion (J ∪ K) = bulkUnion J ∪ bulkUnion K := by
    ext x
    simp only [bulkUnion, mem_biUnion, mem_union]
    constructor
    · rintro ⟨B,hB,hx⟩
      exact hB.elim (fun h => Or.inl ⟨B,h,hx⟩) (fun h => Or.inr ⟨B,h,hx⟩)
    · rintro (⟨B,hB,hx⟩ | ⟨B,hB,hx⟩)
      · exact ⟨B,Or.inl hB,hx⟩
      · exact ⟨B,Or.inr hB,hx⟩
  have hPrice : bulkPrice (J ∪ K) ≤ bulkPrice J + bulkPrice K := by
    unfold bulkPrice
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun B _ => (localMenu i col).nonneg (.inr B))
  have hCount := card_union_add_card_inter (bulkUnion J) (bulkUnion K)
  have hMass : ((bulkUnion (J ∪ K)).card:ℚ)/(slice col i).card +
      ((bulkUnion J ∩ bulkUnion K).card:ℚ)/(slice col i).card =
      ((bulkUnion J).card:ℚ)/(slice col i).card + ((bulkUnion K).card:ℚ)/(slice col i).card := by
    rw [hU, ← add_div, ← add_div]
    exact congrArg (fun x : ℚ => x/(slice col i).card) (by exact_mod_cast hCount)
  dsimp only
  linarith only [hPrice,hMass]

/-- The three lines of the envelope come from appending zero, one, or two
nominal pieces and then completing the part with singletons. -/
theorem bulk_saving_le_envelope {i : Fin k} {col : Column k q}
    (J K₁ K₂ : Finset {B : Finset (Good k q) // offered i col B})
    (b err : ℚ) (hk : 1 < k)
    (hfull : let m : ℚ := (slice col i).card
      let R := SubadditiveProphet.Schedule.lam i
      1-R*b^2*(3-2*b)-R*err ≤ (baseSliceValue i col).value (slice col i)/m)
    (hgain₁ : let m : ℚ := (slice col i).card
      b^2*(2-b) - err ≤ (bulkUnion K₁).card/m-bulkPrice K₁)
    (hgain₂ : let m : ℚ := (slice col i).card
      b^2*(3-2*b) - err ≤ (bulkUnion K₂).card/m-bulkPrice K₂)
    (hinter₁ : let m : ℚ := (slice col i).card
      ((bulkUnion J ∩ bulkUnion K₁).card:ℚ)/m ≤ b*((bulkUnion J).card/m)+err)
    (hinter₂ : let m : ℚ := (slice col i).card
      ((bulkUnion J ∩ bulkUnion K₂).card:ℚ)/m ≤ b*(2-b)*((bulkUnion J).card/m)+err) :
    let m : ℚ := (slice col i).card
    let v : ℚ := (bulkUnion J).card/m
    v-bulkPrice J ≤ min (b*(2-b)*v) (min (b^2*(1-b)+b*v) (b^2*(3-2*b))) + 3*err := by
  classical
  let m : ℚ := (slice col i).card
  let R := SubadditiveProphet.Schedule.lam i
  have hcap (K : Finset {B : Finset (Good k q) // offered i col B}) :
      (bulkUnion K).card/m-bulkPrice K ≤ b^2*(3-2*b)+err := by
    have H := (show _ ≤ _ from hfull).trans (full_slice_le_bulk_extension i col K)
    have hR := SubadditiveProphet.Schedule.lam_pos hk i
    apply le_of_mul_le_mul_left _ hR
    change R*((bulkUnion K).card/m-bulkPrice K) ≤ R*(b^2*(3-2*b)+err)
    change 1-R*b^2*(3-2*b)-R*err ≤ 1-R*((bulkUnion K).card/m-bulkPrice K) at H
    linarith only [H]
  have h₀ := hcap J
  have h₁ := (bulk_saving_add_le J K₁).trans (hcap (J ∪ K₁))
  have h₂ := (bulk_saving_add_le J K₂).trans (hcap (J ∪ K₂))
  dsimp only at hgain₁ hgain₂ hinter₁ hinter₂ h₁ h₂ ⊢
  have he : 0 ≤ err := by
    have := hcap K₂
    dsimp only [m] at this
    linarith only [this,hgain₂]
  dsimp only [m] at h₀
  apply sub_le_iff_le_add.mp
  rw [le_min_iff, le_min_iff]
  exact ⟨by linarith only [h₂,hgain₂,hinter₂],
    by nlinarith only [h₁,hgain₁,hinter₁], by linarith only [h₀,he]⟩

end ComplementaryCover
end
end SubadditiveProphet.Refined
