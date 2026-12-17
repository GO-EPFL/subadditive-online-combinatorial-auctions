import SubadditiveProphet.Refined.HitEvents
import SubadditiveProphet.Refined.SliceEnvelope
import SubadditiveProphet.Refined.SliceSum

namespace SubadditiveProphet.Refined
open Finset CommonPartition Filter Topology
open Construction (sliceMass)

private theorem offered_subset {k q : ℕ} {i : Fin k} {col : Column k q} {B : Finset (Good k q)}
    (hB : offered i col B) : B ⊆ slice col i := by
  obtain ⟨_,_,_,_,h⟩ := hB
  exact fun x hx => mem_slice.mpr ((h x).mp hx).1

private theorem offered_mass_mem {k q : ℕ} {i : Fin k} {col : Column k q} {B : Finset (Good k q)}
    (hB : offered i col B) : 0 ≤ sliceMass i col B ∧ sliceMass i col B ≤ 1 := by
  have hslice := card_pos.mpr (show (slice col i).Nonempty from ⟨fun _ => i, mem_slice.mpr rfl⟩)
  refine ⟨by unfold sliceMass; positivity, ?_⟩
  exact (div_le_one (by exact_mod_cast hslice)).2 (by exact_mod_cast (card_le_card (offered_subset hB)))

private theorem cast_rebate {k : ℕ} (i : Fin k) (v : ℚ) :
    (Schedule.normalizedRebate i v : ℝ) = cappedRebate (Schedule.breakpoint i : ℝ) (v : ℝ) := by
  simp [Schedule.normalizedRebate, cappedRebate, Schedule.plateau]

private theorem local_product_bound {k q : ℕ} (hk : 1 < k) (i : Fin k) (col : Column k q)
    (hb : 0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1/2)
    (J : Finset {B : Finset (Good k q) // offered i col B}) :
    1 - Schedule.sliceLoss i / SubadditiveProphet.Schedule.lam i ≤
      (∑ B ∈ J, (sliceMass i col B.val - Schedule.normalizedRebate i (sliceMass i col B.val))) +
        ∏ B ∈ J, (1 - sliceMass i col B.val) := by
  let piece (B : {B : Finset (Good k q) // offered i col B}) : SliceProduct.Piece :=
    ⟨sliceMass i col B.val, Schedule.normalizedRebate i (sliceMass i col B.val)⟩
  have h := cappedSaving_le (b := (Schedule.breakpoint i : ℝ)) (by exact_mod_cast hb.1)
    (by
      have hu : Schedule.breakpoint i ≤ 1 := hb.2.trans (by norm_num)
      exact_mod_cast hu)
    (J.toList.map piece) (by
      intro x hx
      obtain ⟨B,_,rfl⟩ := List.mem_map.mp hx
      have hm := offered_mass_mem B.property
      refine ⟨Rat.cast_nonneg.mpr hm.1, ?_, (cast_rebate i _).le⟩
      change (sliceMass i col B.val : ℝ) ≤ 1
      exact_mod_cast hm.2)
  simp only [SliceProduct.saving, SliceProduct.miss, List.map_map, Function.comp_def,
    piece, sum_map_toList, prod_map_toList] at h
  rw [show Schedule.sliceLoss i / SubadditiveProphet.Schedule.lam i = Schedule.plateau i by
    unfold Schedule.sliceLoss
    exact mul_div_cancel_left₀ _ (SubadditiveProphet.Schedule.lam_pos hk i).ne']
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast [Schedule.plateau]
  rw [sum_sub_distrib]
  linarith only [h]

def sliceError (k : ℕ) : ℚ := (1001:ℚ)*4000^2/k

theorem finite_slice_lower {k q : ℕ} (hk : 9000 ≤ k)
    (hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8)
    (i : Fin k) (col : Column k q) :
    ((slice col i).card : ℚ) * (1 - Schedule.sliceLoss i - sliceError k) ≤
      (sliceValue i col).value (slice col i) := by
  classical
  let H := slice col i
  let m : ℚ := H.card
  let discount := SubadditiveProphet.Schedule.lam i
  have hk' : 1 < k := by omega
  have hH : 0 < H.card := card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩
  have hm : 0 < m := Nat.cast_pos.mpr hH
  have ha0 : 0 ≤ SubadditiveProphet.Schedule.a i := by
    have hw := (SubadditiveProphet.Schedule.w_pos hk').le
    exact mul_nonneg (pow_nonneg hw _) (pow_nonneg hw _)
  have ha := SubadditiveProphet.Schedule.a_le_r hk' i
  have hb : 0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1/2 := by
    unfold Schedule.breakpoint
    split_ifs <;> constructor <;> linarith only [ha0,ha,hr.2]
  have hSlope : Schedule.breakpoint i*(2-Schedule.breakpoint i) ≤ 3/4 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 3/2-Schedule.breakpoint i by
      linarith only [hb.2])
    nlinarith only [hmul]
  have hfloor : ∀ B : {B : Finset (Good k q) // offered i col B},
      (1/100:ℚ)/10 ≤ (localMenu i col).price (Sum.inr B) := by
    intro B
    obtain ⟨d,hd⟩ := offered_test B.property
    have hMass := Construction.tested_slice_mass_lower hk' d hd
    change (SubadditiveProphet.Schedule.r k)^4 - (4:ℚ)^2/k ≤ sliceMass i col B.val at hMass
    have hr4 := pow_le_pow_left₀ (show (0:ℚ) ≤ 1/3 by norm_num) hr.1 4
    have hkQ : (9000:ℚ) ≤ k := by exact_mod_cast hk
    have hErr : (4:ℚ)^2/k ≤ 1/450 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hM0 := (offered_mass_mem B.property).1
    have hs := mul_le_mul_of_nonneg_right hSlope hM0
    have hRebate : Schedule.normalizedRebate i (sliceMass i col B.val) ≤
        (3/4)*sliceMass i col B.val := (min_le_left ..).trans hs
    change _ ≤ max 0 (sliceMass i col B.val - Schedule.normalizedRebate i (sliceMass i col B.val))
    apply le_trans _ (le_max_right ..)
    norm_num at hr4 hErr hMass ⊢
    linarith only [hMass,hr4,hErr,hRebate]
  have hOverlap (J : Finset {B : Finset (Good k q) // offered i col B}) (hJ : J.card ≤ 1000) :
      (∏ B ∈ J, (1 - sliceMass i col B.val)) - sliceError k ≤
        sliceMass i col (H \ J.biUnion Subtype.val) := by
    have h := Construction.tested_slice_overlap (N := 1000) (by omega : 0 < k) J hJ (fun _ => offered_test)
    norm_num [sliceError, sliceMass, H] at h ⊢
    exact h
  have hcost := Construction.covered_slice_lower H hH (localMenu i col) (sliceMass i col)
    (fun _ => rfl) (fun _ => ⟨rfl,rfl⟩) (fun _ => rfl)
    (show 0 < (1/100:ℚ)/10 by norm_num) (by norm_num : 1 ≤ (1000:ℚ)*((1/100)/10))
    (show 0 ≤ sliceError k by unfold sliceError; positivity)
    (SubadditiveProphet.Schedule.lam_pos hk' i) (SubadditiveProphet.Schedule.lam_mem i).2
    hfloor (Schedule.normalizedRebate i) (fun _ => le_max_right ..)
    (local_product_bound hk' i col hb) hOverlap
  rw [sliceValue_full]
  change m * (1-Schedule.sliceLoss i-sliceError k) ≤
    m * ((1-discount)/m * ((H ∩ H).card : ℚ) + discount*(localMenu i col).value (H ∩ H))
  rw [inter_self]
  change _ ≤ m * ((1-discount)/m * m + discount*(localMenu i col).value H)
  rw [div_mul_cancel₀ _ hm.ne']
  exact mul_le_mul_of_nonneg_left hcost hm.le

end SubadditiveProphet.Refined
