import SubadditiveProphet.Refined.TwoPairOracle
import SubadditiveProphet.Refined.TwoComplementaryModel

namespace SubadditiveProphet.Refined.TwoBaseline
open Finset CommonPartition Construction IndependentTests
noncomputable section
variable {k q : ℕ}

def pairBulkEvent (W : Fin 2 → Construction.Path k q) (s t : Fin k)
    (d₀ : BulkHitTest s (W 0 s)) (d₁ : BulkHitTest t (W 1 t)) (X : Construction.TestOracle k q) : Prop :=
  Construction.soleIn (W 0) s X ∧ Construction.soleIn (W 1) t X ∧ d₀.accepts X ∧ d₁.accepts X

/-- Conditioning the two displayed columns gives an exact factor `1/k²`.
The other bit reports are compared uniformly on a common path set. -/
theorem actual_joint_mass_lower (R : Fin 2 → RegularRecord k q) (s t : Fin k)
    (hk : 1 < k) (hC : twoPaths R 0 s ≠ twoPaths R 1 t)
    (hS : s ∉ synchronousDates (twoPaths R)) (hT : t ∉ synchronousDates (twoPaths R))
    (B : Fin 2 → Fin k → Finset (Good k q))
    (d₀ : BulkHitTest s (twoPaths R 0 s)) (d₁ : BulkHitTest t (twoPaths R 1 t))
    (hB₀ : ∀ x, x ∈ B 0 s ↔ x (twoPaths R 0 s) = s ∧ d₀.accepts (fun c a => x c = a))
    (hB₁ : ∀ x, x ∈ B 1 t ↔ x (twoPaths R 1 t) = t ∧ d₁.accepts (fun c a => x c = a))
    (P : Finset (Construction.Path k q)) (h₀ : d₀.paths ⊆ P) (h₁ : d₁.paths ⊆ P)
    (hP : ∀ j, twoPaths R j ∈ P) :
    let W := twoPaths R
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt s.isLt))
    let hW := model_label_mem R P hP
    let M := StageMasks.prefixTests hW 0 s ∪ StageMasks.deficit hW 0 s
    let N := StageMasks.prefixTests hW 1 t ∪ StageMasks.deficit hW 1 t
    let q₀ := forcedMean (by positivity : 0 ≤ p) hp' M {pathTest (W 1) (hW 1) t}
      (fun bits => testIndicator d₀.accepts (modelOracle R 0 s P bits))
    let q₁ := forcedMean (by positivity : 0 ≤ p) hp' N {pathTest (W 0) (hW 0) s}
      (fun bits => testIndicator d₁.accepts (modelOracle R 1 t P bits))
    p^2*((SubadditiveProphet.Schedule.r k)^2*q₀*q₁-((P.card:ℚ)^2/k+2*P.card/k)) ≤
      inventoryMass (outsideJointAt W B (s,t)) := by
  classical
  let W := twoPaths R
  let A := activeFiberLabels ∅ P
  let hW := model_label_mem R P hP
  let K := pairColumns W s t
  let a := pairAnchors W s t
  let V := outsideJointAt W B (s,t)
  let F := testIndicator (pairBulkEvent W s t d₀ d₁)
  let p : ℚ := 1/k
  have hk₀ : 0 < k := by omega
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk₀)
  let μ := independentHits (α := (Σ c, A c)) p hp hp'
  let T := allPairTests W hW
  let M := StageMasks.prefixTests hW 0 s ∪ StageMasks.deficit hW 0 s
  let N := StageMasks.prefixTests hW 1 t ∪ StageMasks.deficit hW 1 t
  let f₀ (bits : Finset (Σ c, A c)) := testIndicator d₀.accepts (modelOracle R 0 s P bits)
  let f₁ (bits : Finset (Σ c, A c)) := testIndicator d₁.accepts (modelOracle R 1 t P bits)
  let hit₀ : Finset (Σ c, A c) := {pathTest (W 0) (hW 0) s}
  let hit₁ : Finset (Σ c, A c) := {pathTest (W 1) (hW 1) t}
  let q₀ := forcedMean hp hp' M hit₁ f₀
  let q₁ := forcedMean hp hp' N hit₀ f₁
  have hAnchor₀ : a (W 0 s) = s := by simp [a,pairAnchors]
  have hDistinct : W 0 s ≠ W 1 t := hC
  have hAnchor₁ : a (W 1 t) = t := by unfold a pairAnchors; exact if_neg hDistinct.symm
  have hV : V ⊆ fixedFiber K a := by
    intro x hx
    obtain ⟨hx₀,hx₁⟩ := (mem_filter.mp (mem_inter.mp hx).1).2
    apply mem_fixedFiber.mpr
    intro c hc
    simp only [K,pairColumns,mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl
    · rw [hAnchor₀]; exact (hx₀ s).mpr rfl
    · rw [hAnchor₁]; exact (hx₁ t).mpr rfl
  have hReal (x : Good k q) (hx : x ∈ fixedFiber K a) : F (fun c d => x c = d) = saleIndicator V x := by
    have hx₀ := (mem_fixedFiber.mp hx) (W 0 s) (by simp [K,pairColumns])
    have hx₁ := (mem_fixedFiber.mp hx) (W 1 t) (by simp [K,pairColumns])
    rw [hAnchor₀] at hx₀
    rw [hAnchor₁] at hx₁
    change x (twoPaths R 0 s) = s at hx₀
    change x (twoPaths R 1 t) = t at hx₁
    unfold F testIndicator saleIndicator
    apply if_congr _ rfl rfl
    simp [V,outsideJointAt,solePairGoods,pairBulkEvent,Construction.soleIn,Construction.sole,hB₀,hB₁,hx₀,hx₁, and_assoc]
  have hCong {X Y} (H : ∀ r ∈ P, ∀ a, X (r a) a ↔ Y (r a) a) : F X = F Y := by
    apply testIndicator_congr
    have hD₀ := d₀.accepts_congr (fun r hr => H r (h₀ hr))
    have hD₁ := d₁.accepts_congr (fun r hr => H r (h₁ hr))
    have hPath (j : Fin 2) (i : Fin k) : X (W j i) i ↔ Y (W j i) i := H (W j) (hP j) i
    simp only [pairBulkEvent,Construction.soleIn,hD₀,hD₁,hPath]
  have hErr := fiber_event_mass_error hk₀ K a P F (testIndicator_bounds _) (@hCong) V hV hReal
  have hK : K.card = 2 := by simp [K,pairColumns,hDistinct]
  dsimp only at hErr
  rw [hK] at hErr
  push_cast at hErr
  change |inventoryMass V-p^2*μ.expect (fun z => F (pairReport W s t z))| ≤
    p^2*((P.card:ℚ)^2/k+2*P.card/k) at hErr
  have h₁' := noHit_joint_lower hp hp' M N T hit₁ hit₀
    (stageMasks_subset_allPairTests W hW 0 s) (stageMasks_subset_allPairTests W hW 1 t) f₀ f₁
    (modelBulk_antitone R 0 s P d₀) (modelBulk_antitone R 1 t P d₁)
    (fun _ => (testIndicator_bounds _ _).1) (fun _ => (testIndicator_bounds _ _).1)
  have hCompare (z : Finset (Σ c, A c)) :
      (if Disjoint z T then f₀ (z ∪ hit₁)*f₁ (z ∪ hit₀) else 0) ≤ F (pairReport W s t z) := by
    by_cases hz : Disjoint z T
    · obtain ⟨hZ₀,hZ₁⟩ := pairReport_sole_of_disjoint W hW s t hC hS hT z hz
      have hD₀ := d₀.accepts_congr (fun r _ a => pairReport_eq_insert_rival W hW s t hC z (r a) a)
      have hD₁ := d₁.accepts_congr (fun r _ a => pairReport_eq_insert_focal W hW s t hC z (r a) a)
      have hU₀ : z ∪ hit₁ = insert (pathTest (W 1) (hW 1) t) z := by ext x; simp [hit₁,or_comm]
      have hU₁ : z ∪ hit₀ = insert (pathTest (W 0) (hW 0) s) z := by ext x; simp [hit₀,or_comm]
      simp only [if_pos hz,f₀,f₁,hU₀,hU₁,modelOracle]
      rw [← testIndicator_congr hD₀,← testIndicator_congr hD₁,← testIndicator_product]
      unfold F
      have hEq : (d₀.accepts (pairReport W s t z) ∧ d₁.accepts (pairReport W s t z)) ↔
          pairBulkEvent W s t d₀ d₁ (pairReport W s t z) := by simp [pairBulkEvent,hZ₀,hZ₁]
      simp only [testIndicator,hEq]
      exact le_rfl
    · rw [if_neg hz]
      exact (testIndicator_bounds _ _).1
  have hJoint := h₁'.trans (μ.expect_mono hCompare)
  have hQ₀ : 0 ≤ q₀ := (forcedMean_bounds hp hp' M hit₁ f₀ (fun _ => testIndicator_bounds _ _)).1
  have hQ₁ : 0 ≤ q₁ := (forcedMean_bounds hp hp' N hit₀ f₁ (fun _ => testIndicator_bounds _ _)).1
  have hPow : (SubadditiveProphet.Schedule.r k)^2 ≤ (1-p)^T.card := by
    unfold SubadditiveProphet.Schedule.r
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr hp') (by linarith only [hp])
      (by simpa [Nat.mul_comm] using allPairTests_card_le W hW)
  have hLower := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPow hQ₀) hQ₁).trans hJoint)
  have hHigh := mul_le_mul_of_nonneg_left hLower (sq_nonneg p)
  have hErr' := (abs_le.mp hErr).1
  change p^2*((SubadditiveProphet.Schedule.r k)^2*q₀*q₁-((P.card:ℚ)^2/k+2*P.card/k)) ≤ inventoryMass V
  nlinarith only [hErr',hHigh]

end
end SubadditiveProphet.Refined.TwoBaseline
