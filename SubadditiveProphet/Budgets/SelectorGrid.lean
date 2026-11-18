import SubadditiveProphet.Construction.Schedule
import Mathlib.Logic.Equiv.Fin.Basic

namespace SubadditiveProphet.Budgets
open Finset

/-- Equal-sized rows embedded in the actual early stage interval. At most
`bins-1` early dates are left out. -/
def earlyBinSize (k bins : ℕ) : ℕ := (91*k/500)/bins

def earlyGrid (k bins : ℕ) : (Fin bins × Fin (earlyBinSize k bins)) ↪ Fin k :=
  finProdFinEquiv.toEmbedding.trans <| Fin.castLEEmb <| by
    have h := Nat.div_mul_le_self (91*k/500) bins
    rw [Nat.mul_comm] at h
    exact h.trans (by omega)

theorem earlyGrid_is_early (k bins : ℕ) (p : Fin bins × Fin (earlyBinSize k bins)) :
    Schedule.early (earlyGrid k bins p) := by
  have hb := (finProdFinEquiv p).isLt
  change (earlyGrid k bins p).val < bins*earlyBinSize k bins at hb
  have h := Nat.div_mul_le_self (91*k/500) bins
  rw [Nat.mul_comm] at h
  change bins*earlyBinSize k bins ≤ 91*k/500 at h
  exact decide_eq_true (show 500*((earlyGrid k bins p).val+1) ≤ 91*k from by omega)

theorem earlyGrid_omitted_lt (k bins : ℕ) (hb : 0 < bins) :
    91*k/500 - bins*earlyBinSize k bins < bins := by
  have hm := Nat.mod_lt (91*k/500) hb
  have hsum := Nat.mod_add_div (91*k/500) bins
  unfold earlyBinSize
  omega

/-- A coordinate addition permutes the residue positions in a bin. -/
theorem residue_selected_count {m w : ℕ} [NeZero m] (hw : w ≤ m) (a : Fin m) :
    Fintype.card {b : Fin m // (a+b).val < w} = w := by
  let e : {b : Fin m // (a+b).val < w} ≃ Fin w :=
    { toFun := fun b => ⟨(a+b.val).val,b.property⟩
      invFun := fun b => ⟨Fin.castLE hw b-a,by
        rw [show a+(Fin.castLE hw b-a)=Fin.castLE hw b by abel]
        exact b.isLt⟩
      left_inv := fun b => by
        apply Subtype.ext
        have he : Fin.castLE hw (⟨(a+b.val).val,b.property⟩ : Fin w) = a+b.val := Fin.ext rfl
        change Fin.castLE hw (⟨(a+b.val).val,b.property⟩ : Fin w)-a = b.val
        rw [he]
        abel
      right_inv := fun b => by
        apply Fin.ext
        change (a+(Fin.castLE hw b-a)).val = b.val
        rw [show a+(Fin.castLE hw b-a)=Fin.castLE hw b by abel]
        rfl }
  rw [Fintype.card_congr e,Fintype.card_fin]

theorem residue_pair_selector_symm {b m : ℕ} [NeZero m] (quota : Fin b → Fin b → ℕ)
    (hSymm : ∀ u v, quota u v=quota v u) (x y : Fin b × Fin m) :
    (x.2+y.2).val < quota x.1 y.1 ↔ (y.2+x.2).val < quota y.1 x.1 := by
  rw [add_comm,hSymm x.1 y.1]

theorem floor_quota_error {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let w := ⌊(m:ℝ)*x⌋₊
    w ≤ m ∧ (w:ℝ)/m ≤ x ∧ x-(w:ℝ)/m < 1/(m:ℝ) := by
  let w := ⌊(m:ℝ)*x⌋₊
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := Nat.floor_le (mul_nonneg hm'.le hx)
  have w_le : w ≤ m := by
    exact_mod_cast h.trans (mul_le_of_le_one_right hm'.le hx')
  have h' := Nat.lt_floor_add_one ((m:ℝ)*x)
  refine ⟨w_le,(div_le_iff₀ hm').mpr (by simpa only [mul_comm] using h),?_⟩
  apply (lt_div_iff₀ hm').mpr
  have hmul : (x-(w:ℝ)/m)*(m:ℝ) = (m:ℝ)*x-w := by field_simp
  rw [hmul]
  linarith only [h']


/-- The finite row on the early grid with the given symmetric bin quotas. -/
def selectorRow (k bins : ℕ) [NeZero (earlyBinSize k bins)] (quota : Fin bins → Fin bins → ℕ)
    (x : Fin bins × Fin (earlyBinSize k bins)) : Finset (Fin k) :=
  (univ.filter fun y : Fin bins × Fin (earlyBinSize k bins) =>
    (x.2+y.2).val < quota x.1 y.1).map (earlyGrid k bins)

theorem selectorRow_mem_grid (k bins : ℕ) [NeZero (earlyBinSize k bins)] (quota : Fin bins → Fin bins → ℕ)
    (x y : Fin bins × Fin (earlyBinSize k bins)) :
    earlyGrid k bins y ∈ selectorRow k bins quota x ↔ (x.2+y.2).val < quota x.1 y.1 := by
  simp only [selectorRow,mem_map,mem_filter,mem_univ,true_and,(earlyGrid k bins).injective.eq_iff,
    exists_eq_right]

theorem selectorRow_card (k bins : ℕ) [NeZero (earlyBinSize k bins)] (quota : Fin bins → Fin bins → ℕ)
    (hquota : ∀ b d, quota b d ≤ earlyBinSize k bins)
    (x : Fin bins × Fin (earlyBinSize k bins)) :
    (selectorRow k bins quota x).card = ∑ d, quota x.1 d := by
  let m := earlyBinSize k bins
  let S := univ.filter fun y : Fin bins × Fin m => (x.2+y.2).val < quota x.1 y.1
  let e : (↥S) ≃ (Σ d : Fin bins, {y : Fin m // (x.2+y).val < quota x.1 d}) := {
    toFun y := ⟨y.val.1,⟨y.val.2,(mem_filter.mp y.property).2⟩⟩
    invFun y := ⟨⟨y.1,y.2.val⟩,mem_filter.mpr ⟨mem_univ _,y.2.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Fintype.card_congr e
  simp only [Fintype.card_coe,Fintype.card_sigma] at h
  change ((S.map (earlyGrid k bins)).card) = _
  rw [card_map,h]
  apply sum_congr rfl
  intro d _
  exact residue_selected_count (hquota x.1 d) x.2

theorem selectorRow_symm (k bins : ℕ) [NeZero (earlyBinSize k bins)] (quota : Fin bins → Fin bins → ℕ)
    (h : ∀ b d, quota b d=quota d b) (x y : Fin bins × Fin (earlyBinSize k bins)) :
    earlyGrid k bins y ∈ selectorRow k bins quota x ↔ earlyGrid k bins x ∈ selectorRow k bins quota y := by
  rw [selectorRow_mem_grid,selectorRow_mem_grid]
  exact residue_pair_selector_symm quota h x y

theorem selectorRow_early (k bins : ℕ) [NeZero (earlyBinSize k bins)] (quota : Fin bins → Fin bins → ℕ)
    (x : Fin bins × Fin (earlyBinSize k bins)) {d : Fin k} (hd : d ∈ selectorRow k bins quota x) :
    Schedule.early d := by
  obtain ⟨y,_,rfl⟩ := mem_map.mp hd
  exact earlyGrid_is_early k bins y

/-- Product quotas from a step-function approximation of the target row
length. The normalization is the mass of that step function. -/
noncomputable def profileQuota {bins : ℕ} (m : ℕ) (width : ℝ) (p : Fin bins → ℝ)
    (i j : Fin bins) : ℕ :=
  ⌊(m:ℝ)*(p i*p j/(width*∑ d,p d))⌋₊

theorem profileQuota_symm {bins : ℕ} (m : ℕ) (width : ℝ) (p : Fin bins → ℝ) (i j : Fin bins) :
    profileQuota m width p i j = profileQuota m width p j i := by
  unfold profileQuota
  rw [mul_comm (p i) (p j)]

/-- Rounding all bin quotas loses at most one position per bin on each row.
The unrounded quotas add to the target row length divided by the bin width. -/
theorem profileQuota_row_error {bins : ℕ} {m : ℕ} (hm : 0 < m) {width : ℝ}
    (hw : 0 < width) (p : Fin bins → ℝ) (hSum : 0 < ∑ d,p d)
    (hp : ∀ d, 0 ≤ p d) (hcap : ∀ i j, p i*p j ≤ width*∑ d,p d) (i : Fin bins) :
    (∀ j, profileQuota m width p i j ≤ m) ∧
      ((∑ j,(profileQuota m width p i j:ℝ))/(m:ℝ)) ≤ p i/width ∧
      p i/width-((∑ j,(profileQuota m width p i j:ℝ))/(m:ℝ)) ≤ (bins:ℝ)/m := by
  let P := width*∑ d,p d
  let f (j : Fin bins) := p i*p j/P
  let Q (j : Fin bins) := profileQuota m width p i j
  have hP : 0 < P := mul_pos hw hSum
  have hQ (j : Fin bins) : Q j≤m ∧ (Q j:ℝ)/m≤f j ∧ f j-(Q j:ℝ)/m<1/(m:ℝ) :=
    floor_quota_error hm (div_nonneg (mul_nonneg (hp i) (hp j)) hP.le)
      ((div_le_one hP).mpr (hcap i j))
  have hf : ∑ j,f j = p i/width := by
    unfold f P
    rw [← sum_div,← mul_sum]
    field_simp [hw.ne',hSum.ne']
  have hle := sum_le_sum (s := (univ : Finset (Fin bins))) (fun j _ => (hQ j).2.1)
  rw [← sum_div,hf] at hle
  have herr := sum_le_sum (s := (univ : Finset (Fin bins))) (fun j _ => (hQ j).2.2.le)
  rw [sum_sub_distrib,hf,← sum_div,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one_div] at herr
  exact ⟨fun j => (hQ j).1,hle,herr⟩


/-- Erase each selector pair incident to one of the erased stages. -/
def eraseSelectorDates {α : Type} [DecidableEq α] (F : Finset (α × α)) (E : Finset α) :
    Finset (α × α) := F.filter fun p => p.1 ∉ E ∧ p.2 ∉ E

/-- The row bound controls deletions from either endpoint of a symmetric
selector, regardless of the arrangement of erased dates. -/
theorem erasedSelector_card_le {α : Type} [DecidableEq α] (F : Finset (α × α)) (E : Finset α)
    (hSymm : ∀ a b, (a,b) ∈ F ↔ (b,a) ∈ F) (L : ℕ)
    (hrow : ∀ i ∈ E, (F.filter fun p => p.1=i).card ≤ L) :
    (F \ eraseSelectorDates F E).card ≤ 2*E.card*L := by
  let left := F.filter fun p => p.1 ∈ E
  let right := F.filter fun p => p.2 ∈ E
  have hL : left = E.biUnion (fun i => F.filter fun p => p.1 = i) := by
    ext p
    simp only [left,mem_filter,mem_biUnion]
    exact ⟨fun h => ⟨p.1,h.2,h.1,rfl⟩,fun ⟨i,hi,hp,he⟩ => ⟨hp,he ▸ hi⟩⟩
  have hg : left.card ≤ E.card*L := by
    rw [hL]
    exact card_biUnion_le_card_mul E _ L hrow
  have hs : left.map (Equiv.prodComm α α).toEmbedding = right := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hm,he⟩ := mem_map.mp h
      change (v,u) = (a,b) at he
      cases he
      have hh := mem_filter.mp hm
      exact mem_filter.mpr ⟨(hSymm _ _).mp hh.1,hh.2⟩
    · intro h
      have hh := mem_filter.mp h
      exact mem_map.mpr ⟨(b,a),mem_filter.mpr ⟨(hSymm _ _).mp hh.1,hh.2⟩,rfl⟩
  have hr : right.card ≤ E.card*L := by rw [← hs,card_map]; exact hg
  have hsub : F \ eraseSelectorDates F E ⊆ left ∪ right := by
    intro p hp
    obtain ⟨hF,hp⟩ := mem_sdiff.mp hp
    by_cases he : p.1 ∈ E
    · exact mem_union_left _ (mem_filter.mpr ⟨hF,he⟩)
    · have h₂ : p.2 ∈ E := by
        by_contra h
        exact hp (mem_filter.mpr ⟨hF,he,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hF,h₂⟩)
  calc
    _ ≤ left.card+right.card := (card_le_card hsub).trans (card_union_le left right)
    _ ≤ E.card*L+E.card*L := Nat.add_le_add hg hr
    _ = _ := by ring

/-- Weighted erasure estimate for a bounded two-date kernel. -/
theorem erasedSelector_weight_le {α : Type} [DecidableEq α] (F : Finset (α × α)) (E : Finset α)
    (hSymm : ∀ a b, (a,b) ∈ F ↔ (b,a) ∈ F) (L : ℕ)
    (hrow : ∀ i ∈ E, (F.filter fun p => p.1=i).card ≤ L)
    (weight : α × α → ℝ) {K : ℝ} (hK : 0 ≤ K) (hw : ∀ p ∈ F, weight p ≤ K) :
    (∑ p ∈ F, weight p) - (∑ p∈eraseSelectorDates F E, weight p) ≤ 2*(E.card:ℝ)*L*K := by
  have hr := sum_sdiff (f := weight) (filter_subset _ _ : eraseSelectorDates F E ⊆ F)
  have hle := sum_le_sum (s := F \ eraseSelectorDates F E) (fun p hp => hw p (mem_sdiff.mp hp).1)
  rw [sum_const,nsmul_eq_mul] at hle
  have hcard : ((F \ eraseSelectorDates F E).card:ℝ) ≤ 2*(E.card:ℝ)*L := by
    exact_mod_cast erasedSelector_card_le F E hSymm L hrow
  have hp := mul_le_mul_of_nonneg_right hcard hK
  change (∑ p ∈ F \ eraseSelectorDates F E, weight p) + (∑ p ∈ eraseSelectorDates F E, weight p) = _ at hr
  linarith only [hr,hle,hp]


/-- A finite bin is slightly shorter than the ideal bin, with an explicit
error from the two integer roundings. -/
theorem earlyBinSize_rate {k bins : ℕ} (hk : 0 < k) (hb : 0 < bins) :
    (earlyBinSize k bins:ℝ)/k ≤ (91/500:ℝ)/bins ∧
      (91/500:ℝ)/bins-(earlyBinSize k bins:ℝ)/k < ((bins:ℝ)+1)/((bins:ℝ)*k) := by
  let m := earlyBinSize k bins
  have he : bins*m ≤ 91*k/500 := by
    have h := Nat.div_mul_le_self (91*k/500) bins
    simpa [m,earlyBinSize,Nat.mul_comm] using h
  have h1 : 500*(bins*m) ≤ 91*k := by omega
  have h2 : 91*k < 500*(bins*m)+500*(bins+1) := by
    have h := earlyGrid_omitted_lt k bins hb
    change 91*k/500-bins*m < bins at h
    omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hb' : (0:ℝ) < bins := by exact_mod_cast hb
  have hh1 : (500:ℝ)*((bins:ℝ)*(m:ℝ)) ≤ 91*(k:ℝ) := by exact_mod_cast h1
  have hh2 : (91:ℝ)*(k:ℝ) < 500*((bins:ℝ)*(m:ℝ))+500*((bins:ℝ)+1) := by exact_mod_cast h2
  refine ⟨?_,?_⟩
  · change (m:ℝ)/k ≤ _
    rw [div_div]
    apply (div_le_div_iff₀ hk' (mul_pos (by norm_num) hb')).mpr
    linarith only [hh1,show (m:ℝ)*(500*(bins:ℝ)) = 500*((bins:ℝ)*(m:ℝ)) by ring]
  · change (91/500:ℝ)/bins-(m:ℝ)/k < _
    have hnorm :
        (91/500:ℝ)/bins-(m:ℝ)/k = (91*(k:ℝ)-500*(bins:ℝ)*(m:ℝ))/(500*(bins:ℝ)*k) := by
      field_simp [hk'.ne',hb'.ne']
    rw [hnorm]
    have hden : 0 < (500:ℝ)*(bins:ℝ)*k := mul_pos (mul_pos (by norm_num) hb') hk'
    have heq : ((bins:ℝ)+1)/((bins:ℝ)*k) = 500*((bins:ℝ)+1)/(500*(bins:ℝ)*k) := by
      field_simp [hk'.ne',hb'.ne']
    rw [heq]
    exact (div_lt_div_iff_of_pos_right hden).mpr (by linarith only [hh2,
      show (500:ℝ)*((bins:ℝ)*(m:ℝ))=500*(bins:ℝ)*(m:ℝ) by ring])

open Filter Topology in
theorem earlyBinSize_tendsto {bins : ℕ} (hb : 0 < bins) :
    Filter.Tendsto (fun k : ℕ => (earlyBinSize k bins:ℝ)/k) Filter.atTop
      (nhds ((91/500:ℝ)/bins)) := by
  let width := (91/500:ℝ)/bins
  have hm : Filter.Tendsto (fun k : ℕ => (((bins:ℝ)+1)/(bins:ℝ))* (1/(k:ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (((bins:ℝ)+1)/(bins:ℝ))
  have hl : Filter.Tendsto (fun k : ℕ => width-(((bins:ℝ)+1)/(bins:ℝ))*(1/(k:ℝ)))
      Filter.atTop (nhds width) := by simpa using hm.const_sub width
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h := (earlyBinSize_rate hk hb).2.le
    have he : (((bins:ℝ)+1)/(bins:ℝ))*(1/(k:ℝ)) = ((bins:ℝ)+1)/((bins:ℝ)*k) := by ring
    rw [he]
    dsimp [width]
    linarith only [h]
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (earlyBinSize_rate hk hb).1

end SubadditiveProphet.Budgets
