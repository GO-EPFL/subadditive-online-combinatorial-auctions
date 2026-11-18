import SubadditiveProphet.SetCover

namespace SubadditiveProphet
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

namespace Valuation

def cardinal : Valuation α where
  value S := S.card
  normalized := by simp
  monotone X Y h := by exact Nat.cast_le.mpr (card_le_card h)
  subadditive X Y := by exact_mod_cast card_union_le X Y

def scale (v : Valuation α) (a : ℚ) (ha : 0 ≤ a) : Valuation α where
  value S := a * v.value S
  normalized := by simp [v.normalized]
  monotone _ _ h := mul_le_mul_of_nonneg_left (v.monotone h) ha
  subadditive X Y := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left (v.subadditive X Y) ha

def add (v w : Valuation α) : Valuation α where
  value S := v.value S+w.value S
  normalized := by simp [v.normalized,w.normalized]
  monotone _ _ h := add_le_add (v.monotone h) (w.monotone h)
  subadditive X Y := by linarith [v.subadditive X Y,w.subadditive X Y]

def restrictTo (v : Valuation α) (H : Finset α) : Valuation α where
  value S := v.value (S ∩ H)
  normalized := by simp [v.normalized]
  monotone _ _ h := v.monotone (inter_subset_inter_right h)
  subadditive X Y := by simpa [union_inter_distrib_right] using v.subadditive (X ∩ H) (Y ∩ H)

def maximum {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Valuation α) : Valuation α where
  value S := univ.sup' univ_nonempty fun i => (v i).value S
  normalized := by simp [fun i => (v i).normalized]
  monotone X Y h := by
    apply sup'_le
    intro i _
    exact ((v i).monotone h).trans (le_sup' (fun j => (v j).value Y) (mem_univ i))
  subadditive X Y := by
    apply sup'_le
    intro i _
    exact ((v i).subadditive X Y).trans (add_le_add
      (le_sup' (fun j => (v j).value X) (mem_univ i))
      (le_sup' (fun j => (v j).value Y) (mem_univ i)))

def relabel {β : Type} [DecidableEq β] (v : Valuation α) (e : α ≃ β) : Valuation β where
  value S := v.value (S.map e.symm.toEmbedding)
  normalized := by simp [v.normalized]
  monotone _ _ h := v.monotone (map_subset_map.mpr h)
  subadditive X Y := by simpa [map_union] using v.subadditive (X.map e.symm.toEmbedding) (Y.map e.symm.toEmbedding)

end Valuation

def Law.uniform (n : ℕ) (hn : 0 < n) : Law (Fin n) where
  mass _ := 1/(n : ℚ)
  nonneg _ := by positivity
  total := by simp [nsmul_eq_mul, Nat.ne_of_gt hn]

def rareBuyer (v : Valuation α) (k : ℕ) (hk : 0 < k) : Buyer α where
  typeCount := 2
  law := {
    mass := fun i => if i=0 then 1-1/(k : ℚ) else 1/(k : ℚ)
    nonneg := by
      intro i
      have h : (1:ℚ) ≤ k := by exact_mod_cast hk
      split <;> first | positivity | exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h |>.trans_eq (by norm_num))
    total := by simp [Fin.sum_univ_two] }
  valuation i := if i=0 then v.scale 0 (by norm_num) else v.scale k (by positivity)

theorem online_single (b : Buyer α) (S : Finset α) :
    online [b] S = b.law.expect (fun i => (b.valuation i).value S) := by
  apply congrArg b.law.expect
  funext i
  apply le_antisymm
  · apply sup'_le
    intro X _
    simpa [online] using (b.valuation i).monotone (mem_powerset.mp X.property)
  · simpa [online] using le_best S (fun X => (b.valuation i).value X.val)
      (⟨S, mem_powerset.mpr (Subset.rfl)⟩ : Action S)

theorem online_rareBuyer (v : Valuation α) (k : ℕ) (hk : 0 < k) (S : Finset α) :
    online [rareBuyer v k hk] S = v.value S := by
  rw [online_single]
  let B := rareBuyer v k hk
  change (∑ i : Fin 2, B.law.mass i * (B.valuation i).value S) = _
  rw [Fin.sum_univ_two]
  simp [B,rareBuyer, Valuation.scale, Nat.ne_of_gt hk]

end
end SubadditiveProphet
