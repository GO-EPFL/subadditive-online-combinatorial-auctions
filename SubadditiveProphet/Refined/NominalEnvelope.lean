import SubadditiveProphet.Refined.NominalPieces
import SubadditiveProphet.Refined.ComplementaryCover
import SubadditiveProphet.Refined.SliceBound

namespace SubadditiveProphet.Refined
open Finset CommonPartition ComplementaryCover
open Construction (sliceMass)
noncomputable section

private theorem normalizedRebate_bounds {k : ℕ} {i : Fin k} {v : ℚ} (hv : 0 ≤ v) :
    Schedule.normalizedRebate i v ≤ v := by
  let b := Schedule.breakpoint i
  have hh : b*(2-b) ≤ 1 := by nlinarith only [sq_nonneg (1-b)]
  exact (min_le_left ..).trans (mul_le_of_le_one_left hv hh)

private theorem normalizedRebate_at_le {k : ℕ} {i : Fin k}
    (hb : 0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1) {v : ℚ}
    (hv : Schedule.breakpoint i ≤ v) :
    (Schedule.breakpoint i)^2*(2-Schedule.breakpoint i) ≤ Schedule.normalizedRebate i v := by
  let b := Schedule.breakpoint i
  have h₀ : 0 ≤ b*(2-b) := mul_nonneg hb.1 (by linarith only [hb.2])
  have h₁ := mul_le_mul_of_nonneg_left hv h₀
  have h₂ := mul_le_mul_of_nonneg_left hv hb.1
  have h₃ := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hb.2)
  change b^2*(2-b) ≤ min (b*(2-b)*v) (min (b^2*(1-b)+b*v) (b^2*(3-2*b)))
  exact le_min (by nlinarith only [h₁]) (le_min (by nlinarith only [h₂]) (by nlinarith only [h₃]))

private theorem mass_bounds {k q : ℕ} (i : Fin k) (col : Column k q) {A : Finset (Good k q)}
    (hA : A ⊆ slice col i) : 0 ≤ sliceMass i col A ∧ sliceMass i col A ≤ 1 := by
  have hm : (0:ℚ) < (slice col i).card := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  unfold sliceMass
  exact ⟨by positivity,(div_le_one hm).mpr (by exact_mod_cast card_le_card hA)⟩

private theorem nominal_price {k q n : ℕ} {i : Fin k} {col : Column k q}
    (F : FreshPaths i col n) (hk : 1 < k) (halign : 16 ∣ k)
    (hb : 0 ≤ Schedule.breakpoint i ∧ Schedule.breakpoint i ≤ 1) (j : Fin n) :
    (localMenu i col).price (.inr ⟨F.nominalPiece j,F.nominalPiece_offered j⟩) ≤
      FreshPaths.nominalMass i-(Schedule.breakpoint i)^2*(2-Schedule.breakpoint i) := by
  have hm := (mass_bounds i col (F.nominalPiece_subset j)).1
  rw [F.nominal_mass_eq hk j] at hm
  change max 0 (sliceMass i col (F.nominalPiece j)-Schedule.normalizedRebate i (sliceMass i col (F.nominalPiece j))) ≤ _
  rw [F.nominal_mass_eq hk j,max_eq_right (sub_nonneg.mpr (normalizedRebate_bounds (i := i) hm))]
  exact sub_le_sub_left (normalizedRebate_at_le hb (FreshPaths.nominalMass_near hk halign).1) _

private theorem slice_discount_ge_r {k : ℕ} (hk : 1 < k) (i : Fin k) :
    SubadditiveProphet.Schedule.r k ≤ SubadditiveProphet.Schedule.lam i := by
  unfold SubadditiveProphet.Schedule.r SubadditiveProphet.Schedule.lam
  have hw := SubadditiveProphet.Schedule.w_pos hk
  exact pow_le_pow_of_le_one hw.le (SubadditiveProphet.Schedule.w_lt_one (by omega)).le (by omega)

/-- Finite complementary-cover envelope for a part with enough fresh
column choices. The only additive losses are the full-part estimate,
the nominal odds correction and the finite overlap error. -/
theorem finite_bulk_envelope {k q : ℕ} (i : Fin k) (col : Column k q) (n : ℕ) [Nonempty (Fin n)]
    (hk : 9000 ≤ k) (halign : 16 ∣ k)
    (hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8)
    (F : FreshPaths i col (2*n)) (pairing : Fin n × Bool ↪ Fin (2*n)) (err : ℚ) (he : 0 ≤ err)
    (hN : 1/(n:ℚ) ≤ err^2)
    (J : Finset {B : Finset (Good k q) // offered i col B}) :
    sliceMass i col (bulkUnion J)-bulkPrice J ≤
      Schedule.normalizedRebate i (sliceMass i col (bulkUnion J)) +
      3*(3*sliceError k+2/((k:ℚ)-1)+err) := by
  classical
  have hk' : 1 < k := by omega
  let b := Schedule.breakpoint i
  let m := FreshPaths.nominalMass i
  let d := 1/((k:ℚ)-1)
  let R := SubadditiveProphet.Schedule.lam i
  let E := 3*sliceError k+2*d+err
  let A := bulkUnion J
  let piece (j : Fin (2*n)) : {B : Finset (Good k q) // offered i col B} :=
    ⟨F.nominalPiece j,F.nominalPiece_offered j⟩
  have hkq : (1:ℚ) < k := by exact_mod_cast hk'
  have hd : 0 ≤ d := one_div_nonneg.mpr (sub_nonneg.mpr hkq.le)
  have hslice : 0 ≤ sliceError k := by unfold sliceError; positivity
  have hR : (1/3:ℚ) ≤ R := hr.1.trans (slice_discount_ge_r hk' i)
  have hSub : A ⊆ slice col i := bulkUnion_subset J
  have hV := mass_bounds i col hSub
  have hb := Schedule.breakpoint_bounds hk' hr.2 i
  have hb₁ : 0 ≤ b ∧ b ≤ 1 := ⟨hb.1,hb.2.trans (by norm_num)⟩
  obtain ⟨hbm,hmb⟩ := FreshPaths.nominalMass_near (i := i) hk' halign
  have hn : 0 < n := Fintype.card_pos_iff.mpr inferInstance |>.trans_eq (Fintype.card_fin n)
  letI : Nonempty (Fin (2*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j,hj⟩ := F.exists_nominal_overlap hk' A hSub err he (by
    have h₀ : (0:ℚ) < n := by exact_mod_cast hn
    push_cast
    exact (one_div_le_one_div_of_le h₀ (by linarith only [h₀])).trans hN)
  obtain ⟨l,hl⟩ := F.exists_nominal_pair_overlap pairing hk' A hSub err he (by simpa using hN)
  change sliceMass i col (F.nominalPiece j ∩ A) ≤ m*sliceMass i col A+err at hj
  let u := pairing (l,false)
  let v := pairing (l,true)
  change sliceMass i col ((F.nominalPiece u ∪ F.nominalPiece v) ∩ A) ≤
    m*(2-m)*sliceMass i col A+err at hl
  let K₁ : Finset {B : Finset (Good k q) // offered i col B} := {piece j}
  let K₂ : Finset {B : Finset (Good k q) // offered i col B} := {piece u,piece v}
  have hU₁ : bulkUnion K₁ = F.nominalPiece j := by simp [bulkUnion,K₁,piece]
  have hU₂ : bulkUnion K₂ = F.nominalPiece u ∪ F.nominalPiece v := by simp [bulkUnion,K₂,piece]
  have hu : u ≠ v := fun h => Bool.false_ne_true (congrArg Prod.snd (pairing.injective h))
  have hm := mass_bounds i col (F.nominalPiece_subset j)
  rw [F.nominal_mass_eq hk' j] at hm
  have hD₁ : m-b ≤ d := by change m ≤ b+d at hmb; linarith only [hmb]
  have hD₂ : m*(2-m)-b*(2-b) ≤ 2*d := by
    have hE₁ := mul_nonneg (sub_nonneg.mpr hbm) (add_nonneg hm.1 hb.1)
    nlinarith only [hD₁,hE₁]
  have hD₃ : m^2-b^2 ≤ 2*d := by
    have hE₁ := mul_le_mul_of_nonneg_left (show m+b ≤ 2 by linarith only [hm.2,hb.2]) (sub_nonneg.mpr hbm)
    nlinarith only [hD₁,hE₁]
  have hFull := finite_slice_lower hk hr i col
  rw [sliceValue_full] at hFull
  have hms : (0:ℚ) < (slice col i).card := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hFull' := (le_div_iff₀ hms).mpr (by simpa only [mul_comm] using hFull)
  have hErr : sliceError k ≤ R*E := by
    have hE₁ := mul_le_mul_of_nonneg_right hR (show 0 ≤ 3*sliceError k by positivity)
    have hE₂ := mul_le_mul_of_nonneg_left (show 3*sliceError k ≤ E by unfold E; linarith only [hd,he])
      (SubadditiveProphet.Schedule.lam_mem i).1
    linarith only [hE₁,hE₂]
  have hCost (j : Fin (2*n)) := nominal_price F hk' halign hb₁ j
  have hPrice₂ : bulkPrice K₂ ≤ 2*(m-b^2*(2-b)) := by
    by_cases heq : piece u = piece v
    · have hp := (localMenu i col).nonneg (.inr (piece v))
      unfold bulkPrice K₂
      rw [heq,insert_eq_of_mem (mem_singleton_self _),sum_singleton]
      linarith only [hp,hCost v]
    · unfold bulkPrice K₂
      rw [sum_insert (notMem_singleton.mpr heq),sum_singleton]
      exact (add_le_add (hCost u) (hCost v)).trans_eq (by ring)
  have h := bulk_saving_le_envelope J K₁ K₂ b E hk'
    (by dsimp only; unfold Schedule.sliceLoss Schedule.plateau at hFull'; linarith only [hFull',hErr])
    (by
      change _ ≤ sliceMass i col (bulkUnion K₁)-bulkPrice K₁
      rw [hU₁,F.nominal_mass_eq hk' j]
      have hP := hCost j
      change (localMenu i col).price (.inr (piece j)) ≤ _ at hP
      simp only [bulkPrice,K₁,sum_singleton]
      unfold E
      linarith only [hP,hslice,hd,he])
    (by
      change _ ≤ sliceMass i col (bulkUnion K₂)-bulkPrice K₂
      rw [hU₂,F.nominal_union_mass hk' hu]
      unfold E
      nlinarith only [hPrice₂,hD₃,hslice,he])
    (by
      change sliceMass i col (A ∩ bulkUnion K₁) ≤ b*sliceMass i col A+E
      rw [hU₁,inter_comm]
      have hE := mul_le_mul_of_nonneg_right hD₁ hV.1
      have hE' := mul_le_of_le_one_right hd hV.2
      unfold E
      nlinarith only [hj,hE,hE',hslice,hd])
    (by
      change sliceMass i col (A ∩ bulkUnion K₂) ≤ b*(2-b)*sliceMass i col A+E
      rw [hU₂,inter_comm]
      have hE := mul_le_mul_of_nonneg_right hD₂ hV.1
      have hE' := mul_le_of_le_one_right (show 0 ≤ 2*d by positivity) hV.2
      unfold E
      nlinarith only [hl,hE,hE',hslice])
  simpa [Schedule.normalizedRebate,Schedule.plateau,b,E,d,sliceMass,div_eq_mul_inv] using h

theorem available_nominal_columns {k : ℕ} (hk : 1 < k) : 1+2*(2*k^2)*k ≤ (k^12)^k := by
  have hk₀ : 0 < k := by omega
  have h8 : 8 ≤ k^3 := by exact pow_le_pow_left' (show 2 ≤ k by omega) 3
  have h₀ := Nat.mul_le_mul_right (k^3) h8
  have h₁ : k^3*k^3 = k^6 := by ring
  have h₂ : k^6 ≤ k^12 := Nat.pow_le_pow_right hk₀ (by decide)
  have h₃ : k^12 ≤ (k^12)^k := by
    simpa using Nat.pow_le_pow_right (pow_pos hk₀ 12) (show 1 ≤ k by omega)
  calc
    _ ≤ k^6 := by nlinarith only [h8,h₀,h₁,show 1+2*(2*k^2)*k = 1+4*k^3 by ring]
    _ ≤ _ := h₂.trans h₃

theorem finite_market_bulk_envelope {k : ℕ} (i : Fin k) (col : Column k (k^12))
    (hk : 9000 ≤ k) (halign : 16 ∣ k)
    (hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8)
    (J : Finset {B : Finset (Good k (k^12)) // offered i col B}) :
    sliceMass i col (bulkUnion J)-bulkPrice J ≤
      Schedule.normalizedRebate i (sliceMass i col (bulkUnion J)) +
      3*(3*sliceError k+2/((k:ℚ)-1)+1/k) := by
  classical
  have hk' : 1 < k := by omega
  let n := k^2
  letI : Nonempty (Fin n) := ⟨⟨0,pow_pos (show 0 < k by omega) _⟩⟩
  obtain ⟨F⟩ := fresh_paths i col (2*n) (available_nominal_columns hk')
  obtain ⟨pairing⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin n × Bool) ≤
    Fintype.card (Fin (2*n)) by simp [Nat.mul_comm])
  apply finite_bulk_envelope i col n hk halign hr F pairing (1/k) (by positivity) _ J
  simp [n,div_eq_mul_inv]

/-- Two fresh nominal pieces and the remaining singletons give the
upper estimate on the full part needed in the proportional discount. -/
theorem finite_market_full_slice_upper {k : ℕ} (i : Fin k) (col : Column k (k^12))
    (hk : 1 < k) (halign : 16 ∣ k) (hr : SubadditiveProphet.Schedule.r k ≤ 3/8) :
    (baseSliceValue i col).value (slice col i)/((slice col i).card:ℚ) ≤
      1-Schedule.sliceLoss i+SubadditiveProphet.Schedule.lam i*(2/((k:ℚ)-1)) := by
  classical
  let b := Schedule.breakpoint i
  let m := FreshPaths.nominalMass i
  let R := SubadditiveProphet.Schedule.lam i
  obtain ⟨F⟩ := fresh_paths i col 2 (by
    have h := available_nominal_columns hk
    have hk₂ : 2 ≤ 2*k^2 := by nlinarith only [show 2 ≤ k by omega]
    have h' := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hk₂)
    omega)
  let f (j : Fin 2) : {B : Finset (Good k (k^12)) // offered i col B} := ⟨F.nominalPiece j,F.nominalPiece_offered j⟩
  let J : Finset {B : Finset (Good k (k^12)) // offered i col B} := {f 0,f 1}
  have hU : bulkUnion J = F.nominalPiece 0 ∪ F.nominalPiece 1 := by simp [J,f,bulkUnion]
  have hM : sliceMass i col (bulkUnion J) = m*(2-m) := by
    rw [hU,F.nominal_union_mass hk (by decide : (0:Fin 2) ≠ 1)]
  have hb := Schedule.breakpoint_bounds hk hr i
  have hb₁ : 0 ≤ b ∧ b ≤ 1 := ⟨hb.1,hb.2.trans (by norm_num)⟩
  have hP (j : Fin 2) := nominal_price F hk halign hb₁ j
  have hPrice : bulkPrice J ≤ 2*(m-b^2*(2-b)) := by
    by_cases heq : f 0 = f 1
    · have hnon := (localMenu i col).nonneg (.inr (f 1))
      have hP₁ := hP 1
      change (localMenu i col).price (.inr (f 1)) ≤ _ at hP₁
      unfold bulkPrice J
      rw [heq,insert_eq_of_mem (mem_singleton_self _),sum_singleton]
      linarith only [hnon,hP₁]
    · unfold bulkPrice J
      rw [sum_insert (notMem_singleton.mpr heq),sum_singleton]
      exact (add_le_add (hP 0) (hP 1)).trans_eq (by ring)
  obtain ⟨hbm,hmb⟩ := FreshPaths.nominalMass_near (i := i) hk halign
  have hm := mass_bounds i col (F.nominalPiece_subset 0)
  rw [F.nominal_mass_eq hk 0] at hm
  change b ≤ m at hbm
  change m ≤ b+1/((k:ℚ)-1) at hmb
  have hDM : m^2-b^2 ≤ 2/((k:ℚ)-1) := by
    have hcoef := mul_le_mul_of_nonneg_left (show m+b ≤ 2 by linarith only [hm.2,hb.2])
      (sub_nonneg.mpr hbm)
    have hdiff : m-b ≤ 1/((k:ℚ)-1) := by linarith only [hmb]
    calc
      _ = (m-b)*(m+b) := by ring
      _ ≤ (m-b)*2 := hcoef
      _ ≤ (1/((k:ℚ)-1))*2 := mul_le_mul_of_nonneg_right hdiff (by norm_num)
      _ = _ := by ring
  have hSaving : Schedule.plateau i-2/((k:ℚ)-1) ≤ sliceMass i col (bulkUnion J)-bulkPrice J := by
    rw [hM]
    change b^2*(3-2*b)-2/((k:ℚ)-1) ≤ _
    nlinarith only [hPrice,hDM]
  have hFull := full_slice_le_bulk_extension i col J
  have h := mul_le_mul_of_nonneg_left hSaving (SubadditiveProphet.Schedule.lam_mem i).1
  change _ ≤ 1-R*(sliceMass i col (bulkUnion J)-bulkPrice J) at hFull
  change R*(Schedule.plateau i-2/((k:ℚ)-1)) ≤ _ at h
  unfold Schedule.sliceLoss
  linarith only [hFull,h]

/-- A cheapest complementary cover supplies a union with the finite
rebate envelope even when the original grant is arbitrary. -/
theorem exists_complementary_union_estimate {k : ℕ} (i : Fin k) (col : Column k (k^12))
    (hk : 9000 ≤ k) (halign : 16 ∣ k)
    (hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8)
    (L : Finset (Good k (k^12))) :
    ∃ J : Finset {B : Finset (Good k (k^12)) // offered i col B},
      bulkPrice J ≤ 1 ∧
      let H := slice col i
      let R := SubadditiveProphet.Schedule.lam i
      let err := 3*(3*sliceError k+2/((k:ℚ)-1)+1/k)
      ((H \ L).card - (baseSliceValue i col).value (H \ L))/(H.card:ℚ) ≤
        R*(Schedule.normalizedRebate i (sliceMass i col (bulkUnion J)) -
          sliceMass i col (bulkUnion J ∩ L)+err) := by
  obtain ⟨J,hP,hJ⟩ := exists_bulk_complement_bound i col L
  refine ⟨J,hP,?_⟩
  have h := mul_le_mul_of_nonneg_left (finite_market_bulk_envelope i col hk halign hr J)
    (SubadditiveProphet.Schedule.lam_mem i).1
  dsimp only at hJ ⊢
  let R := SubadditiveProphet.Schedule.lam i
  let a := sliceMass i col (bulkUnion J ∩ L)
  calc
    _ ≤ R*(sliceMass i col (bulkUnion J)-bulkPrice J)-R*a := by
      simpa only [R,a,sliceMass,mul_div_assoc] using hJ
    _ ≤ R*(Schedule.normalizedRebate i (sliceMass i col (bulkUnion J)) +
        3*(3*sliceError k+2/((k:ℚ)-1)+1/k))-R*a := sub_le_sub_right h _
    _ = _ := by change _ = R*(_-a+_); ring

end
end SubadditiveProphet.Refined
