import SubadditiveProphet.Valuations

namespace SubadditiveProphet
open Finset
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def Buyer.relabel (e : α ≃ β) (b : Buyer α) : Buyer β :=
  { b with valuation := fun t => (b.valuation t).relabel e }

omit [DecidableEq α] [DecidableEq β] in
private theorem best_map (e : β ≃ α) (S : Finset β) (f : Finset α → ℚ) :
    best S (fun a => f (a.val.map e.toEmbedding)) =
      best (S.map e.toEmbedding) (fun a => f a.val) := by
  apply le_antisymm
  · apply Finset.sup'_le univ_nonempty
    intro x _
    exact le_best _ (fun a => f a.val) ⟨x.val.map e.toEmbedding,
      mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp x.property))⟩
  · apply Finset.sup'_le univ_nonempty
    intro x _
    have hx := (map_subset_map (f := e.symm.toEmbedding)).mpr (mem_powerset.mp x.property)
    have hy : x.val.map e.symm.toEmbedding ⊆ S := by simpa [map_map] using hx
    simpa [map_map] using le_best _ (fun a => f (a.val.map e.toEmbedding))
      (⟨x.val.map e.symm.toEmbedding,mem_powerset.mpr hy⟩ : Action S)

theorem online_relabel (e : α ≃ β) (bs : List (Buyer α)) (S : Finset β) :
    online (bs.map (Buyer.relabel e)) S = online bs (S.map e.symm.toEmbedding) := by
  induction bs generalizing S with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,online]
    apply congrArg b.law.expect
    funext t
    simp only [Buyer.relabel,Valuation.relabel,ih,Finset.map_sdiff]
    exact best_map e.symm S (fun X => (b.valuation t).value X+online bs (S.map e.symm.toEmbedding \ X))

theorem hindsight_relabel (e : α ≃ β) (vs : List (Valuation α)) (S : Finset β) :
    hindsight (vs.map (fun v => v.relabel e)) S = hindsight vs (S.map e.symm.toEmbedding) := by
  induction vs generalizing S with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,hindsight,ih,Finset.map_sdiff]
    change best S (fun X => v.value (X.val.map e.symm.toEmbedding) + _) = _
    exact best_map e.symm S (fun X => v.value X+hindsight vs (S.map e.symm.toEmbedding \ X))

private theorem expectation_relabel (e : α ≃ β) (bs : List (Buyer α)) (f : List (Valuation β) → ℚ) :
    profileExpectation (bs.map (Buyer.relabel e)) f =
      profileExpectation bs (fun vs => f (vs.map (fun v => v.relabel e))) := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,profileExpectation,Buyer.relabel,ih]

theorem prophet_relabel (e : α ≃ β) (bs : List (Buyer α)) (S : Finset β) :
    prophet (bs.map (Buyer.relabel e)) S = prophet bs (S.map e.symm.toEmbedding) := by
  simp [prophet,expectation_relabel,hindsight_relabel]

end
end SubadditiveProphet
