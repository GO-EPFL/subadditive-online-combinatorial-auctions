import SubadditiveProphet.Construction.HitEvents
import SubadditiveProphet.Construction.SliceCover
import SubadditiveProphet.HitAssociation

namespace SubadditiveProphet.Construction
open Finset CommonPartition IndependentTests Filter Topology
open scoped BigOperators
noncomputable section

variable {k q : ℕ}

def freeze (col : Column k q) (i : Fin k) (x : Good k q) : Good k q := Function.update x col i

private def frozenEquiv (col : Column k q) (i : Fin k) : Good k q ≃ Fin k × slice col i where
  toFun x := ⟨x col, ⟨freeze col i x, mem_slice.mpr (Function.update_self ..)⟩⟩
  invFun p := freeze col p.1 p.2.val
  left_inv x := by
    funext l
    by_cases hl : l = col
    · subst l; simp [freeze]
    · simp [freeze,Function.update_of_ne hl]
  right_inv p := by
    apply Prod.ext
    · simp [freeze]
    · apply Subtype.ext
      funext l
      by_cases hl : l = col
      · subst l
        have h := mem_slice.mp p.2.property
        simpa [freeze] using h.symm
      · simp [freeze,Function.update_of_ne hl]

theorem expect_freeze (col : Column k q) (i : Fin k) (f : Good k q → ℚ) :
    (𝔼 x, f (freeze col i x)) = 𝔼 x ∈ slice col i, f x := by
  letI : Nonempty (Fin k) := ⟨i⟩
  calc
    _ = 𝔼 p : Fin k × slice col i, f p.2.val :=
      Fintype.expect_equiv (frozenEquiv col i) _ _ (fun _ => rfl)
    _ = 𝔼 y : slice col i, f y.val := by
      rw [← univ_product_univ, expect_product]
      exact Fintype.expect_const (ι := Fin k) (𝔼 y : slice col i, f y.val)
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, expect_eq_sum_div_card, Fintype.card_coe,
        Finset.univ_eq_attach, Finset.sum_attach]

structure SliceDescription (i : Fin k) (col : Column k q) where
  own : Path k q
  rival : RivalPiece k q
  own_at : own i = col
  eligible : rival.admissible i col

namespace SliceDescription
variable {i : Fin k} {col : Column k q}

def accepts (d : SliceDescription i col) (Q : TestOracle k q) : Prop :=
  (∀ j < i, ¬Q (d.own j) j) ∧ d.rival.acceptsIn i Q

def realizes (d : SliceDescription i col) (B : Finset (Good k q)) : Prop :=
  ∀ x, x ∈ B ↔ x col = i ∧ d.accepts (fun l h => x l = h)

theorem of_offered {B : Finset (Good k q)} (hB : offered i col B) :
    ∃ d : SliceDescription i col, d.realizes B := by
  obtain ⟨s,p,hs,hp,h⟩ := hB
  exact ⟨⟨s,p,hs,hp⟩, fun x => (h x).trans (by simp [accepts,predecessors,RivalPiece.acceptsIn_word])⟩

def paths (d : SliceDescription i col) : List (Path k q) := d.own :: d.rival.paths

theorem paths_length (d : SliceDescription i col) : d.paths.length ≤ 3 := by
  have h := d.rival.paths_length_le
  unfold paths
  simp only [List.length_cons]
  omega

theorem accepts_congr (d : SliceDescription i col) {X Y : TestOracle k q}
    (h : ∀ r ∈ d.paths, ∀ j, X (r j) j ↔ Y (r j) j) : d.accepts X ↔ d.accepts Y := by
  unfold accepts
  simp only [h d.own (by simp [paths])]
  exact and_congr_right fun _ => d.rival.acceptsIn_congr i (fun r hr => h r (by simp [paths,hr]))

theorem accepts_antitone (d : SliceDescription i col) {X Y : TestOracle k q}
    (h : ∀ l j, X l j → Y l j) (hy : d.accepts Y) : d.accepts X :=
  ⟨fun j hj hx => hy.1 j hj (h _ _ hx), d.rival.acceptsIn_antitone i h hy.2⟩

theorem accepts_only_fixed (d : SliceDescription i col) :
    d.accepts (fun l j => l = col ∧ j = i) :=
  ⟨fun _ hj hx => hj.ne hx.2, d.rival.acceptsIn_only_fixed i col d.eligible⟩

end SliceDescription

/-- The bit at the slice's column is fixed. Other active bits are drawn from
the hit array and inactive ones are false. -/
def sliceOracle (i : Fin k) (col : Column k q) (A : Column k q → Finset (Fin k))
    (z : Finset (Σ l, A l)) (l : Column k q) (j : Fin k) : Prop :=
  if l = col then j = i else ∃ h : j ∈ A l, Sigma.mk l ⟨j,h⟩ ∈ z

theorem sliceOracle_mono {i : Fin k} {col : Column k q} {A : Column k q → Finset (Fin k)}
    {z t : Finset (Σ l, A l)} (h : z ⊆ t) {l : Column k q} {j : Fin k} :
    sliceOracle i col A z l j → sliceOracle i col A t l j := by
  unfold sliceOracle
  split_ifs
  · exact id
  · exact fun ⟨hj,hm⟩ => ⟨hj,h hm⟩

theorem sliceOracle_empty {i : Fin k} {col : Column k q} {A : Column k q → Finset (Fin k)}
    (l : Column k q) (j : Fin k) : sliceOracle i col A ∅ l j ↔ l = col ∧ j = i := by
  unfold sliceOracle
  split_ifs with h <;> simp [h]

theorem sliceOracle_word {i : Fin k} {col : Column k q} {A : Column k q → Finset (Fin k)}
    (x : Good k q) (l : Column k q) (j : Fin k) (h : l ≠ col → j ∈ A l) :
    sliceOracle i col A (sigmaHitsEquiv (fun l => observedHits (A l) (x l))) l j ↔
      freeze col i x l = j := by
  unfold sliceOracle
  split_ifs with hl
  · subst l
    simp [freeze,eq_comm]
  · simp only [sigmaHitsEquiv, Equiv.coe_fn_mk, mem_sigma, mem_univ, true_and, mem_observedHits,
      freeze, Function.update_of_ne hl]
    exact ⟨fun ⟨_,he⟩ => he.symm, fun he => ⟨h hl, he.symm⟩⟩

private theorem categorical_expect_freeze {i : Fin k} {col : Column k q}
    (hk : 0 < k) (A : Column k q → Finset (Fin k))
    (f : Finset (Σ l, A l) → ℚ) (g : Good k q → ℚ)
    (h : ∀ x : Good k q, f (sigmaHitsEquiv (fun l => observedHits (A l) (x l))) = g (freeze col i x)) :
    (categoricalColumns hk A).expect f = 𝔼 x ∈ slice col i, g x := by
  rw [categoricalColumns, Law.expect_pushforward, uniform_columns_expect, ← expect_freeze]
  exact expect_congr rfl (fun x _ => h x)

private theorem expect_indicator_card {α : Type} [DecidableEq α] (S T : Finset α) (h : T ⊆ S) :
    (𝔼 x ∈ S, if x ∈ T then (1:ℚ) else 0) = (T.card:ℚ)/S.card := by
  rw [expect_eq_sum_div_card, sum_ite_mem, inter_eq_right.mpr h, sum_const, nsmul_eq_mul, mul_one]

/-- A decreasing slice event determined by a bounded list of test paths. -/
structure SliceTest (i : Fin k) (col : Column k q) (width : ℕ) where
  paths : List (Path k q)
  paths_length : paths.length ≤ width
  accepts : TestOracle k q → Prop
  accepts_congr : ∀ {X Y : TestOracle k q},
    (∀ r ∈ paths, ∀ j, X (r j) j ↔ Y (r j) j) → (accepts X ↔ accepts Y)
  accepts_antitone : ∀ {X Y : TestOracle k q}, (∀ l j, X l j → Y l j) → accepts Y → accepts X
  accepts_only_fixed : accepts (fun l j => l = col ∧ j = i)

def SliceTest.realizes {i : Fin k} {col : Column k q} {width : ℕ}
    (d : SliceTest i col width) (B : Finset (Good k q)) : Prop :=
  ∀ x, x ∈ B ↔ x col = i ∧ d.accepts (fun l h => x l = h)

def SliceDescription.toSliceTest {i : Fin k} {col : Column k q} (d : SliceDescription i col) :
    SliceTest i col 3 :=
  ⟨d.paths, d.paths_length, d.accepts, d.accepts_congr, d.accepts_antitone, d.accepts_only_fixed⟩

private theorem slice_subset_of_realizes {i : Fin k} {col : Column k q} {width : ℕ}
    (d : SliceTest i col width) {B : Finset (Good k q)} (hd : d.realizes B) : B ⊆ slice col i :=
  fun x hx => mem_slice.mpr ((hd x).mp hx).1

private theorem accepts_in_observed {i : Fin k} {col : Column k q} {width : ℕ}
    (d : SliceTest i col width) (ps : Finset (Path k q)) (hps : ∀ r ∈ d.paths, r ∈ ps)
    (x : Good k q) {B : Finset (Good k q)} (hB : d.realizes B) :
    d.accepts (sliceOracle i col (activeLabels col ps)
      (sigmaHitsEquiv (fun l => observedHits (activeLabels col ps l) (x l)))) ↔ freeze col i x ∈ B := by
  rw [hB (freeze col i x)]
  simp only [freeze, Function.update_self, true_and]
  exact d.accepts_congr (fun r hr j => sliceOracle_word x (r j) j (mem_activeLabels (hps r hr)))

private theorem one_zero_mem (p : Prop) [Decidable p] : (if p then (1:ℚ) else 0) ∈ Set.Icc 0 1 := by
  split_ifs <;> norm_num

/-- Every allowed nonsingleton piece covers a uniform positive part of the
slice, once the number of stages is sufficiently large. -/
theorem tested_slice_mass_lower {i : Fin k} {col : Column k q} {width : ℕ} (hk : 1 < k)
    {B : Finset (Good k q)} (d : SliceTest i col width) (hd : d.realizes B) :
    (Schedule.r k)^width - (width : ℚ)^2/k ≤ (B.card : ℚ) / (slice col i).card := by
  classical
  have hk' : 0 < k := by omega
  let ps := d.paths.toFinset
  let A := activeLabels col ps
  let f (t : Finset (Σ l, A l)) : ℚ := if t = ∅ then 1 else 0
  let g (t : Finset (Σ l, A l)) : ℚ := if d.accepts (sliceOracle i col A t) then 1 else 0
  have hP : (categoricalColumns hk' A).expect f ≤ (categoricalColumns hk' A).expect g := by
    apply Law.expect_mono
    intro t
    by_cases ht : t = ∅
    · subst t
      have hx := d.accepts_only_fixed
      have h := (d.accepts_congr (X := sliceOracle i col A ∅) (Y := fun l j => l = col ∧ j = i)
        (fun r _ j => sliceOracle_empty (r j) j)).mpr hx
      simp [f,g,h]
    · simp [f,g,ht]
      split_ifs <;> norm_num
  have heq : (categoricalColumns hk' A).expect g = (B.card : ℚ)/(slice col i).card := by
    rw [categorical_expect_freeze (i := i) (col := col) hk' A g (fun x => if x∈B then 1 else 0) (fun x => by
      have he := accepts_in_observed d ps (fun r h => List.mem_toFinset.mpr h) x hd
      dsimp only [g]
      by_cases h : freeze col i x ∈ B
      · rw [if_pos (he.mpr h), if_pos h]
      · rw [if_neg (mt he.mp h), if_neg h])]
    exact expect_indicator_card _ _ (slice_subset_of_realizes d hd)
  have hcard : ps.card ≤ width := (List.toFinset_card_le _).trans d.paths_length
  have hmax l : (A l).card ≤ width := (activeLabels_card_le col ps l).trans hcard
  have hsum : ∑ l, (A l).card ≤ k*width := (activeLabels_card_sum_le col ps).trans (Nat.mul_le_mul_left _ hcard)
  have herr := columnError_le hk' A hmax hsum
  have herr' := (abs_le.mp (categorical_columns_expect_error hk' A f (fun t => one_zero_mem (t=∅)))).1
  rw [show _ = (Schedule.w k)^Fintype.card (Σ l, A l) from independentHits_expect_empty _ _] at herr'
  have hσ : Fintype.card (Σ l, A l) ≤ width*k := by simpa [Nat.mul_comm] using hsum
  have hw₀ := (Schedule.w_pos (show 1 < k by omega)).le
  have hw₁ := (Schedule.w_lt_one hk').le
  have hq := pow_le_pow_of_le_one hw₀ hw₁ hσ
  rw [Nat.mul_comm width k, pow_mul, ← Schedule.r] at hq
  linarith only [hP,heq,herr,herr',hq]

theorem offered_slice_mass_lower {i : Fin k} {col : Column k q} (hk : 900 ≤ k)
    (hr : (1/3:ℚ) ≤ Schedule.r k) {B : Finset (Good k q)} (hB : offered i col B) :
    (1/100:ℚ) ≤ (B.card : ℚ) / (slice col i).card := by
  obtain ⟨d,hd⟩ := SliceDescription.of_offered hB
  have h := tested_slice_mass_lower (by omega) d.toSliceTest hd
  have hr' := pow_le_pow_left₀ (show 0 ≤ (1/3:ℚ) by norm_num) hr 3
  have hkQ : (900:ℚ) ≤ k := by exact_mod_cast hk
  have hdiv : (9:ℚ)/k ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  norm_num at hr' h
  linarith only [h,hdiv,hr']

private theorem indicator_product {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    (xs.map fun a => if P a then (1:ℚ) else 0).prod = if ∀ a ∈ xs, P a then 1 else 0 := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : P a <;> simp [h, ih]

private theorem paths_flatMap_length_le {i : Fin k} {col : Column k q} {α : Type} {width : ℕ}
    (xs : List α) (d : α → SliceTest i col width) :
    (xs.flatMap fun b => (d b).paths).length ≤ width*xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have hb := (d b).paths_length
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [Nat.mul_succ]
    omega

def sliceOverlapError (k : ℕ) : ℚ := (1001:ℚ)*3000^2/k

/-- For any bounded family of bulk pieces, the categorical intersection of
their complements has at least the independent-product mass up to a uniform
error tending to zero. -/
theorem tested_slice_overlap {i : Fin k} {col : Column k q} {width N : ℕ} (hk : 0 < k)
    {offeredPiece : Finset (Good k q) → Prop}
    (J : Finset {B : Finset (Good k q) // offeredPiece B}) (hJ : J.card ≤ N)
    (describe : ∀ B, offeredPiece B → ∃ d : SliceTest i col width, d.realizes B) :
    (∏ b ∈ J, (1-(b.val.card : ℚ)/(slice col i).card)) - ((N:ℚ)+1)*((width*N:ℕ):ℚ)^2/k ≤
      (((slice col i) \ J.biUnion Subtype.val).card : ℚ)/(slice col i).card := by
  classical
  let xs := J.toList
  let d (b : {B : Finset (Good k q) // offeredPiece B}) := (describe b.val b.prop).choose
  have hd (b) : (d b).realizes b.val := (describe b.val b.prop).choose_spec
  let ps := (xs.flatMap fun b => (d b).paths).toFinset
  let A := activeLabels col ps
  let P := categoricalColumns hk A
  let miss b (t : Finset (Σ l, A l)) : ℚ := if ¬(d b).accepts (sliceOracle i col A t) then 1 else 0
  have hm b : Monotone (miss b) := by
    intro x y hxy
    by_cases hx : (d b).accepts (sliceOracle i col A x)
    · simpa only [miss,not_not.mpr hx,if_false] using (one_zero_mem (¬(d b).accepts (sliceOracle i col A y))).1
    · have hy := mt (fun h => (d b).accepts_antitone (fun _ _ => sliceOracle_mono hxy) h) hx
      simp [miss,hx,hy]
  have hWord b (hb : b ∈ xs) (x : Good k q) :
      (d b).accepts (sliceOracle i col A (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) ↔
        freeze col i x ∈ b.val :=
    accepts_in_observed (d b) ps
      (fun r hr => List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨b,hb,hr⟩)) x (hd b)
  have hslice : (0:ℚ) < ((slice col i).card : ℚ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hMarginal b (hb : b ∈ xs) : P.expect (miss b) = 1-(b.val.card : ℚ)/(slice col i).card := by
    calc
      _ = 𝔼 x ∈ slice col i, if x ∈ b.val then (0:ℚ) else 1 := by
        apply categorical_expect_freeze
        intro x
        simp [miss,hWord b hb x]
      _ = 𝔼 x ∈ slice col i, if x ∈ (slice col i) \ b.val then (1:ℚ) else 0 := by
        apply expect_congr rfl
        intro x hx
        by_cases he : x ∈ b.val <;> simp [hx,he]
      _ = _ := by
        have hsub := slice_subset_of_realizes (d b) (hd b)
        rw [expect_indicator_card _ _ sdiff_subset, card_sdiff_of_subset hsub,
          Nat.cast_sub (card_le_card hsub), sub_div, div_self hslice.ne']
  let leftover := (slice col i) \ J.biUnion Subtype.val
  let fs := xs.map miss
  have hJoint : P.expect (fun t => (fs.map fun f => f t).prod) = (leftover.card:ℚ)/(slice col i).card := by
    rw [← expect_indicator_card _ _ (sdiff_subset : leftover ⊆ slice col i)]
    apply categorical_expect_freeze
    intro x
    simp only [fs, List.map_map]
    change (xs.map fun b => if ¬(d b).accepts (sliceOracle i col A
      (sigmaHitsEquiv (fun l => observedHits (A l) (x l)))) then (1:ℚ) else 0).prod = _
    rw [indicator_product]
    have he : (∀ b ∈ xs, ¬(d b).accepts (sliceOracle i col A
          (sigmaHitsEquiv (fun l => observedHits (A l) (x l))))) ↔ freeze col i x ∈ leftover := by
      constructor
      · intro h
        refine mem_sdiff.mpr ⟨mem_slice.mpr (Function.update_self ..), ?_⟩
        intro hbad
        obtain ⟨b,hb,hmem⟩ := mem_biUnion.mp hbad
        have hb' : b ∈ xs := by simpa [xs] using hb
        exact h b hb' ((hWord b hb' x).mpr hmem)
      · intro h b hb hb'
        exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨b,by simpa [xs] using hb,(hWord b hb x).mp hb'⟩)
    change _ = if freeze col i x ∈ leftover then (1:ℚ) else 0
    by_cases h : freeze col i x ∈ leftover
    · rw [if_pos (he.mpr h), if_pos h]
    · rw [if_neg (mt he.mp h), if_neg h]
  have hProd : (fs.map P.expect).prod = ∏ b ∈ J, (1-(b.val.card : ℚ)/(slice col i).card) := by
    simp only [fs,List.map_map]
    change (xs.map fun b => P.expect (miss b)).prod = _
    rw [List.map_congr_left hMarginal]
    exact J.prod_map_toList _
  have h := categorical_columns_harris hk A fs
    (fun f hf => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp hf; exact hm b)
    (fun f hf t => by obtain ⟨b,_,rfl⟩ := List.mem_map.mp hf; exact one_zero_mem _)
  change (fs.map P.expect).prod ≤ P.expect (fun t => (fs.map fun f => f t).prod) + _ at h
  rw [hProd,hJoint] at h
  have hlen : fs.length = J.card := by simp [fs,xs]
  have hps : ps.card ≤ width*N := by
    have h₁ := (List.toFinset_card_le _).trans (paths_flatMap_length_le xs d)
    have hx : xs.length ≤ N := by simpa [xs] using hJ
    exact h₁.trans (Nat.mul_le_mul_left width hx)
  have herr := columnError_le hk A (fun l => (activeLabels_card_le col ps l).trans hps)
    ((activeLabels_card_sum_le col ps).trans (Nat.mul_le_mul_left _ hps))
  have hmul : ((fs.length:ℚ)+1)*columnError A ≤ ((N:ℚ)+1)*((width*N:ℕ):ℚ)^2/k := by
    have h' : (fs.length:ℚ)+1 ≤ (N:ℚ)+1 := by
      rw [hlen]
      exact_mod_cast Nat.succ_le_succ hJ
    rw [mul_div_assoc]
    exact mul_le_mul h' herr (columnError_nonneg A) (by positivity)
  linarith only [h,hmul]

theorem offered_slice_overlap {i : Fin k} {col : Column k q} (hk : 0 < k)
    (J : Finset {B : Finset (Good k q) // offered i col B}) (hJ : J.card ≤ 1000) :
    (∏ b ∈ J, (1-(b.val.card : ℚ)/(slice col i).card)) - sliceOverlapError k ≤
      (((slice col i) \ J.biUnion Subtype.val).card : ℚ)/(slice col i).card := by
  have h := tested_slice_overlap (width := 3) hk J hJ (fun _ hB => by
    obtain ⟨d,hd⟩ := SliceDescription.of_offered hB
    exact ⟨d.toSliceTest,hd⟩)
  norm_num [sliceOverlapError] at h ⊢
  exact h

theorem full_slice_estimate :
    ∃ sliceError : ℕ → ℝ, Tendsto sliceError atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ lower : Fin (n+2) → ℚ,
        (∀ i (col : Column (n+2) ((n+2)^12)), lower i ≤ (sliceValue i col).value (slice col i)) ∧
        (market n).goods * (1 - Dstar - 3*H - sliceError n) ≤ ((∑ i, lower i : ℚ) : ℝ) := by
  apply eventual_full_slice_lower (E := sliceOverlapError)
  · have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((1001:ℝ)*3000^2)
    simpa [sliceOverlapError, div_eq_mul_inv] using h
  · have hr : ((1/3:ℚ):ℝ) < r := by norm_num; linarith [r_coarse.1]
    filter_upwards [eventually_ge_atTop 900, Schedule.tendsto_r.eventually_const_lt hr] with k hk hk'
    refine ⟨by unfold sliceOverlapError; positivity, fun i col => ⟨?_,?_⟩⟩
    · intro B hB
      exact offered_slice_mass_lower hk (Rat.cast_le.mp hk'.le) hB
    · intro J hJ
      exact offered_slice_overlap (show 0 < k by omega) J hJ

end
end SubadditiveProphet.Construction
