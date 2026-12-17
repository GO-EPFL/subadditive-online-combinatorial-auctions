import SubadditiveProphet.Construction.History
import SubadditiveProphet.Relabel
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

namespace SubadditiveProphet.Construction
open Finset CommonPartition Filter Topology
noncomputable section
variable {k q : ℕ} [NeZero k]

/-- A common-column auction whose terminal valuation charges regular records
at a common opening price. -/
structure BellmanInputs (k q : ℕ) (width : ℕ := 3) where
  localValue : Fin k → Column k q → Valuation (Good k q)
  value_on_slice : ∀ i w X, (localValue i w).value X = (localValue i w).value (X ∩ slice w i)
  value_le_card : ∀ i w X, (localValue i w).value X ≤ X.card
  finalValue : Valuation (Good k q)
  price : ℚ
  final_le_price : ∀ S, finalValue.value S ≤ price
  record_cap : ∀ (R : SalesRecord k q), R.regularFor width → ∀ S ⊆ R.leftover,
    (∑ i, (localValue i (R.witness i)).value (R.sold i)) + finalValue.value S ≤ price

namespace BellmanInputs

variable {width : ℕ} [NeZero width] (A : BellmanInputs k q width)

def earlyBuyer (hq : 0 < q) (i : Fin k) : Buyer (Good k q) :=
  sliceBuyer A.localValue i hq

def game (hq : 0 < q) (xs : List (Fin k)) (S : Finset (Good k q)) : ℚ :=
  online (xs.map (fun i => A.earlyBuyer hq i) ++ [rareBuyer (A.finalValue) k (Nat.pos_of_ne_zero (NeZero.ne k))]) S

omit [NeZero k] [NeZero width] in
private theorem witness (hq : 0 < q) (i : Fin k) (t : Fin q) (X : Finset (Good k q)) :
    ∃ w : Column k q, w i=t ∧
      ((A.earlyBuyer hq i).valuation t).value X = (A.localValue i w).value (X ∩ slice w i) := by
  classical
  letI : Nonempty {w : Column k q // usable i t w} := ⟨⟨fun _ => t,rfl⟩⟩
  obtain ⟨w,_,hw⟩ := exists_mem_eq_sup' (univ_nonempty (α := {w : Column k q // usable i t w}))
    (fun w => (A.localValue i w.val).value X)
  exact ⟨w, w.property, hw.trans (A.value_on_slice i w.val X)⟩

omit [NeZero k] [NeZero width] in
private theorem early_le_card (hq : 0 < q) (i : Fin k) (t : Fin q) (X : Finset (Good k q)) :
    ((A.earlyBuyer hq i).valuation t).value X ≤ X.card := by
  obtain ⟨w,_,hw⟩ := A.witness hq i t X
  rw [hw]
  exact (A.value_le_card i w _).trans (Nat.cast_le.mpr (card_le_card inter_subset_left))

omit [NeZero width] in
private theorem game_crude (hq : 0 < q)
    (xs : List (Fin k)) (S : Finset (Good k q)) : A.game hq xs S ≤ S.card+A.price := by
  induction xs generalizing S with
  | nil =>
    rw [show A.game hq [] S = A.finalValue.value S by simp [game, online_rareBuyer]]
    exact (A.final_le_price S).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  | cons i xs ih =>
    change (Law.uniform q hq).expect _ ≤ _
    rw [← (Law.uniform q hq).expect_const ((S.card:ℚ)+A.price)]
    apply Law.expect_mono
    intro t
    apply sup'_le univ_nonempty
    intro X _
    have hc : (((S \ X.val).card : ℚ) + X.val.card) = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp X.property)
    exact (add_le_add (A.early_le_card hq i t X.val) (ih (S \ X.val))).trans (by linarith)

omit [NeZero width] in
private theorem uniform_exception {n : ℕ} (hn : 0 < n) (B : Finset (Fin n)) (C M : ℚ) :
    (Law.uniform n hn).expect (fun t => C + if t ∈ B then M else 0) = C + B.card*M/n := by
  calc
    _ = (Law.uniform n hn).expect (fun _ => C) +
        ∑ t : Fin n, if t ∈ B then (1/(n:ℚ))*M else 0 := by
      simp only [Law.expect, Law.uniform, mul_add, sum_add_distrib, mul_ite, mul_zero]
    _ = _ := by
      rw [Law.expect_const, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      ring

private abbrev inventory (k q : ℕ) : ℚ := Fintype.card (Good k q)
def stepError (width k q : ℕ) : ℚ := (k*(1+width*k^7) : ℕ)*inventory k q/q

private theorem history_bound (hq : 0 < q)
    (xs : List (Fin k)) (ordered : xs.Pairwise (· < ·)) (H : History k q width)
    (afterSeen : ∀ a ∈ H.seen, ∀ j ∈ xs, a < j) (cover : ∀ a, a ∈ H.seen ∨ a ∈ xs)
    (S : Finset (Good k q)) (free : H.Free S) (budget : H.creditFor A.localValue+S.card ≤ inventory k q) :
    A.game hq xs S ≤ A.price-H.creditFor A.localValue+xs.length*stepError width k q := by
  classical
  induction xs generalizing H S with
  | nil =>
    obtain ⟨R,hc,hs⟩ := H.finishFor A.localValue (by simpa using cover)
    have hh := A.record_cap R.val R.property S (hs S free)
    rw [hc] at hh
    have hlast := online_rareBuyer A.finalValue k (Nat.pos_of_ne_zero (NeZero.ne k)) S
    rw [← hlast] at hh
    change online [rareBuyer (A.finalValue) k (Nat.pos_of_ne_zero (NeZero.ne k))] S ≤
      A.price-H.creditFor A.localValue+(0:ℚ)*stepError width k q
    linarith only [hh]
  | cons i xs ih =>
    let B := H.forbidden.image (fun w => w i)
    let C := A.price-H.creditFor A.localValue+xs.length*stepError width k q
    have hgood : ∀ t : Fin q, best S (fun X => ((A.earlyBuyer hq i).valuation t).value X.val+
        A.game hq xs (S \ X.val)) ≤ C + if t ∈ B then inventory k q else 0 := by
      intro t
      apply sup'_le univ_nonempty
      intro X _
      have hsub := mem_powerset.mp X.property
      have hcard : ((S \ X.val).card : ℚ) + X.val.card = S.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have hE : 0 ≤ (xs.length:ℚ)*stepError width k q := by unfold stepError inventory; positivity
      by_cases bad : t ∈ B
      · rw [if_pos bad]
        apply (add_le_add (A.early_le_card hq i t X.val) (A.game_crude hq xs _)).trans
        dsimp [C]; linarith
      · rw [if_neg bad,add_zero]
        obtain ⟨w,ht,he⟩ := A.witness hq i t X.val
        have hw : w ∉ H.forbidden := fun hh => bad (mem_image.mpr ⟨w,hh,ht⟩)
        let T := X.val ∩ slice w i
        have hTS : T ⊆ S := inter_subset_left.trans hsub
        have hi (a) (ha : a ∈ H.seen) := afterSeen a ha i (List.mem_cons_self)
        have fresh : H.Free T := fun a ha => (free a ha).mono_right hTS
        let H' := H.extend hi w hw T inter_subset_right fresh
        have hc := H.extend_creditFor A.localValue hi hw (T := T) inter_subset_right fresh
        change H'.creditFor A.localValue = _ at hc
        have htail := List.pairwise_cons.mp ordered
        have hsep : ∀ a ∈ H'.seen, ∀ j ∈ xs, a < j := by
          intro a ha j hj
          rcases mem_insert.mp ha with e | ha
          · exact e ▸ htail.1 j hj
          · exact afterSeen a ha j (List.mem_cons_of_mem _ hj)
        have hcover (a) : a ∈ H'.seen ∨ a ∈ xs := by
          rcases cover a with h | h
          · exact Or.inl (mem_insert_of_mem h)
          · rcases List.mem_cons.mp h with e | h
            · exact Or.inl (mem_insert.mpr (Or.inl e))
            · exact Or.inr h
        have hf : H'.Free (S \ X.val) := by
          intro a ha
          by_cases e : a=i
          · subst a
            change Disjoint (Function.update H.sold i T i) _
            rw [Function.update_self]
            exact disjoint_left.mpr fun x hx hrem => (mem_sdiff.mp hrem).2 (mem_inter.mp hx).1
          · have ha' := (mem_insert.mp ha).resolve_left e
            change Disjoint (Function.update H.sold i T a) _
            rw [Function.update_of_ne e]
            exact (free a ha').mono_right sdiff_subset
        have hb : H'.creditFor A.localValue+(S \ X.val).card ≤ inventory k q := by
          rw [hc,←he]
          linarith only [A.early_le_card hq i t X.val,hcard,budget]
        have hh := ih htail.2 H' hsep hcover (S \ X.val) hf hb
        dsimp [C]
        rw [he]
        linarith only [hc,hh]
    have hu := (Law.uniform q hq).expect_mono hgood
    rw [uniform_exception] at hu
    apply hu.trans
    have hB : (B.card : ℚ) ≤ (k*(1+width*k^7) : ℕ) := by
      exact_mod_cast (card_image_le.trans H.forbidden_card : B.card ≤ _)
    have hq' : (0:ℚ) ≤ q := Nat.cast_nonneg _
    have he : B.card*inventory k q/q ≤ stepError width k q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)) hq'
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    dsimp [C]
    linarith only [he, show ((xs.length:ℚ)+1)*stepError width k q=xs.length*stepError width k q+stepError width k q by ring]

theorem game_bound (hq : 0 < q) :
    A.game hq (List.finRange k) univ ≤ A.price + k * stepError width k q := by
  classical
  let H : History k q width :=
    ⟨∅, fun _ _ => ⟨0, hq⟩, fun _ => ∅, by simp [Set.InjOn],
      by simp, by simp, by simp⟩
  have ordered : (List.finRange k).Pairwise (· < ·) := by
    rw [← List.ofFn_id, List.pairwise_ofFn]
    exact fun _ _ h => h
  have h := A.history_bound hq (List.finRange k) ordered H
    (by simp [H]) (fun i => Or.inr (List.mem_finRange i)) univ
    (by simp [History.Free, H]) (by simp [History.creditFor, H, inventory])
  simpa [History.creditFor, H] using h

end BellmanInputs

private def originalInputs (hk : 0 < k) (hP : 0 ≤ openingPrice k q)
    (cap : ∀ (R : RegularRecord k q) (S : Finset (Good k q)), S ⊆ R.val.leftover →
      recordCredit R.val + online [rareBuyer (lastValue k q) k hk] S ≤ openingPrice k q) :
    BellmanInputs k q where
  localValue := sliceValue
  value_on_slice i w X := by
    simp [sliceValue, Valuation.scale, Valuation.restrictTo, Valuation.add]
  value_le_card i w X := (sliceValue_le_card i w X).trans
    (Nat.cast_le.mpr (card_le_card inter_subset_left))
  finalValue := lastValue k q
  price := openingPrice k q
  final_le_price S := by
    classical
    letI := Fintype.ofFinite (Option (RegularRecord k q))
    have h := (finalMenu k q).value_le_piece (none : Option (RegularRecord k q)) (S := S) (subset_univ S)
    change (lastValue k q).value S ≤ max 0 (openingPrice k q) at h
    simpa only [max_eq_right hP] using h
  record_cap R hR S hS := by
    simpa only [recordCredit, online_rareBuyer] using cap ⟨R,hR⟩ S hS

private def normalizedError (k : ℕ) : ℝ := 1 / (k : ℝ)^10 + 3 / (k : ℝ)^3

private theorem normalizedError_tendsto : Tendsto normalizedError atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h' := (h.pow 10).add ((h.pow 3).const_mul 3)
  unfold normalizedError
  simpa [normalizedError, div_eq_mul_inv] using h'

/-- The normalized online optimum is at most the limiting opening price plus a
vanishing error. The per-stage exception includes all previous witnesses and
the protected columns of all previous sale sets. -/
theorem online_welfare_estimate :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ((market n).onlineValue : ℝ) ≤ (market n).goods * (opening + e n) := by
  refine ⟨fun n => (Schedule.opening (n+2) : ℝ) - opening + normalizedError (n+2), ?_, ?_⟩
  · simpa [Function.comp_def] using ((Schedule.tendsto_opening.sub_const opening).add normalizedError_tendsto).comp
      (tendsto_add_atTop_nat 2)
  · have hEventually := (tendsto_add_atTop_nat 2).eventually
      (eventually_price_floor.and regular_online_cap_eventually)
    filter_upwards [hEventually] with n hn
    let k := n+2
    let q := k^12
    have hk : 0 < k := by dsimp [k]; omega
    have hq : 0 < q := pow_pos hk _
    letI : NeZero k := ⟨hk.ne'⟩
    let equiv := Fintype.equivFin (Good k q)
    have hP : 0 ≤ openingPrice k q :=
      mul_nonneg (Nat.cast_nonneg _) ((Schedule.c_nonneg hk).trans hn.1.2)
    let A := originalInputs hk hP (hn.2 q hk)
    have hmarket : (market n).onlineValue = A.game hq (List.finRange k) univ := by
      change online ((List.ofFn (fun i : Fin k => earlyBuyer i hq) ++
        [rareBuyer (lastValue k q) k hk]).map (Buyer.relabel equiv)) univ = _
      rw [online_relabel, map_univ_equiv, List.ofFn_eq_map]
      rfl
    have h := A.game_bound hq
    rw [← hmarket] at h
    have hreal : ((market n).onlineValue : ℝ) ≤
        (Fintype.card (Good k q) : ℝ) * (Schedule.opening k + normalizedError k) := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      calc
        _ ≤ ((openingPrice k q + k * BellmanInputs.stepError 3 k q : ℚ) : ℝ) := by exact_mod_cast h
        _ = _ := by
          unfold openingPrice BellmanInputs.stepError BellmanInputs.inventory normalizedError q
          push_cast
          field_simp
    change ((market n).onlineValue : ℝ) ≤
      (Fintype.card (Good k q) : ℝ) * (opening + ((Schedule.opening k : ℝ) - opening + normalizedError k))
    linarith only [hreal]

end
end SubadditiveProphet.Construction
