import SubadditiveProphet.Refined.ComplementaryCover

namespace SubadditiveProphet.Refined
open Finset CommonPartition
open Construction (TestOracle sliceMass)
noncomputable section

/-- A union of menu pieces is decreasing in the tested hit coordinates. -/
structure BulkHitTest {k q : ℕ} (i : Fin k) (col : Column k q) where
  paths : Finset (Construction.Path k q)
  accepts : TestOracle k q → Prop
  accepts_congr : ∀ {X Y}, (∀ p ∈ paths, ∀ j, X (p j) j ↔ Y (p j) j) → (accepts X ↔ accepts Y)
  accepts_antitone : ∀ {X Y}, (∀ l j, X l j → Y l j) → accepts Y → accepts X

theorem bulkUnion_test {k q : ℕ} {i : Fin k} {col : Column k q}
    (J : Finset {B : Finset (Good k q) // offered i col B}) :
    ∃ d : BulkHitTest i col, d.paths.card ≤ 4*J.card ∧
      ∀ x, x ∈ ComplementaryCover.bulkUnion J ↔ x col = i ∧ d.accepts (fun l j => x l = j) := by
  classical
  let d (B : {B : Finset (Good k q) // offered i col B}) := (offered_test B.property).choose
  let T : BulkHitTest i col := {
    paths := J.biUnion fun B => (d B).paths.toFinset
    accepts := fun H => ∃ B ∈ J, (d B).accepts H
    accepts_congr := by
      intro X Y h
      have hX (B) (hB : B ∈ J) := (d B).accepts_congr (X := X) (Y := Y)
        (fun p hp j => h p (mem_biUnion.mpr ⟨B,hB,List.mem_toFinset.mpr hp⟩) j)
      exact exists_congr (fun B => and_congr_right (hX B))
    accepts_antitone := by
      rintro X Y h ⟨B,hB,hy⟩
      exact ⟨B,hB,(d B).accepts_antitone h hy⟩ }
  refine ⟨T,?_,?_⟩
  · exact (card_biUnion_le_card_mul J _ 4 (fun B _ =>
      (List.toFinset_card_le _).trans (d B).paths_length)).trans_eq (Nat.mul_comm ..)
  · intro x
    simp only [ComplementaryCover.bulkUnion, mem_biUnion]
    constructor
    · rintro ⟨B,hB,hx⟩
      obtain ⟨hcol,hx⟩ := ((offered_test B.property).choose_spec x).mp hx
      exact ⟨hcol,B,hB,hx⟩
    · rintro ⟨hcol,B,hB,hx⟩
      exact ⟨B,hB,((offered_test B.property).choose_spec x).mpr ⟨hcol,hx⟩⟩

/-- The finite minimum bulk price bounds the number of tests in a
complementary cover, uniformly over the subset being covered. -/
theorem bulk_count_le {k q : ℕ} {i : Fin k} {col : Column k q} (hk : 9000 ≤ k)
    (hr : (1/3:ℚ) ≤ SubadditiveProphet.Schedule.r k ∧ SubadditiveProphet.Schedule.r k ≤ 3/8)
    (J : Finset {B : Finset (Good k q) // offered i col B})
    (hPrice : ComplementaryCover.bulkPrice J ≤ 1) : J.card ≤ 1000 := by
  have hFloor (B : {B : Finset (Good k q) // offered i col B}) :
      (1/1000:ℚ) ≤ (localMenu i col).price (.inr B) := by
    have hk' : 1 < k := by omega
    obtain ⟨d,hd⟩ := offered_test B.property
    have hMass := Construction.tested_slice_mass_lower hk' d hd
    change (SubadditiveProphet.Schedule.r k)^4 - (4:ℚ)^2/k ≤ sliceMass i col B.val at hMass
    let b := Schedule.breakpoint i
    obtain ⟨hb₀,hb₁⟩ := Schedule.breakpoint_bounds hk' hr.2 i
    have hSlope : b*(2-b) ≤ 3/4 := by
      have hh := mul_nonneg (sub_nonneg.mpr hb₁) (show 0 ≤ 3/2-b by linarith only [hb₁])
      nlinarith only [hh]
    have hr4 := pow_le_pow_left₀ (show (0:ℚ) ≤ 1/3 by norm_num) hr.1 4
    have hkQ : (9000:ℚ) ≤ k := by exact_mod_cast hk
    have hErr : (4:ℚ)^2/k ≤ 1/450 := (div_le_iff₀ (by positivity)).2 (by linarith only [hkQ])
    have hm : 0 ≤ sliceMass i col B.val := by unfold sliceMass; positivity
    have hRebate : Schedule.normalizedRebate i (sliceMass i col B.val) ≤
        (3/4)*sliceMass i col B.val := (min_le_left ..).trans (mul_le_mul_of_nonneg_right hSlope hm)
    change _ ≤ max 0 (sliceMass i col B.val - Schedule.normalizedRebate i (sliceMass i col B.val))
    apply le_trans _ (le_max_right ..)
    norm_num at hr4 hErr hMass ⊢
    linarith only [hMass,hr4,hErr,hRebate]
  have h := (sum_le_sum (s := J) (fun B _ => hFloor B)).trans hPrice
  simp only [sum_const,nsmul_eq_mul] at h
  have h' : (J.card:ℚ) ≤ 1000 := by linarith only [h]
  exact_mod_cast h'

end
end SubadditiveProphet.Refined
