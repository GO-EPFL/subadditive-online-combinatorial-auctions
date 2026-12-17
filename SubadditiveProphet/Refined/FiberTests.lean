import SubadditiveProphet.Refined.FixedFiber
import SubadditiveProphet.Refined.ConditionalBits
import SubadditiveProphet.Construction.SliceProbability

namespace SubadditiveProphet.Refined
open Finset CommonPartition Projection IndependentTests
open Construction (TestOracle pathLabels)
noncomputable section
variable {k q : ℕ}

def activeFiberLabels (K : Finset (Column k q)) (P : Finset (Construction.Path k q))
    (c : Column k q) : Finset (Fin k) := if c ∈ K then ∅ else P.biUnion fun r => pathLabels r c

theorem mem_activeFiberLabels {K : Finset (Column k q)} {P : Finset (Construction.Path k q)}
    {r : Construction.Path k q} (hr : r ∈ P) {i : Fin k} (hK : r i ∉ K) : i ∈ activeFiberLabels K P (r i) := by
  rw [activeFiberLabels,if_neg hK]
  exact mem_biUnion.mpr ⟨r,hr,(Construction.mem_pathLabels ..).mpr rfl⟩

private theorem activeFiberLabels_card_le (K : Finset (Column k q)) (P : Finset (Construction.Path k q))
    (c : Column k q) : (activeFiberLabels K P c).card ≤ P.card := by
  unfold activeFiberLabels
  split_ifs
  · simp
  · simpa only [mul_one] using card_biUnion_le_card_mul P (fun r => pathLabels r c) 1
      (fun r _ => Construction.pathLabels_card_le_one r c)

private theorem activeFiberLabels_total (K : Finset (Column k q)) (P : Finset (Construction.Path k q)) :
    ∑ c, (activeFiberLabels K P c).card ≤ k*P.card := by
  have h (c : Column k q) : (activeFiberLabels K P c).card ≤ ∑ r ∈ P, (pathLabels r c).card := by
    unfold activeFiberLabels
    split_ifs
    · simp
    · exact card_biUnion_le
  calc
    _ ≤ ∑ c, ∑ r ∈ P, (pathLabels r c).card := sum_le_sum (fun c _ => h c)
    _ = _ := by rw [sum_comm]; simp [Construction.sum_pathLabels_card,Nat.mul_comm]

def fixedTestOracle (K : Finset (Column k q)) (x : Good k q) (A : Column k q → Finset (Fin k))
    (bits : Finset (Σ c, A c)) : TestOracle k q :=
  fun c i => if c ∈ K then x c = i else ∃ h : i ∈ A c, Sigma.mk c ⟨i,h⟩ ∈ bits

theorem fixedTestOracle_mono (K : Finset (Column k q)) (x : Good k q) (A : Column k q → Finset (Fin k))
    {S T : Finset (Σ c, A c)} (h : S ⊆ T) (c : Column k q) (i : Fin k) :
    fixedTestOracle K x A S c i → fixedTestOracle K x A T c i := by
  unfold fixedTestOracle
  split_ifs
  · exact id
  · exact fun ⟨ha,hm⟩ => ⟨ha,h hm⟩

theorem fixedTestOracle_word (K : Finset (Column k q)) (x y : Good k q) (A : Column k q → Finset (Fin k))
    (c : Column k q) (i : Fin k) (h : c ∉ K → i ∈ A c) :
    fixedTestOracle K x A (sigmaHitsEquiv fun l => observedHits (A l) (y l)) c i ↔ splice K x y c = i := by
  unfold fixedTestOracle splice
  split_ifs with hl
  · rfl
  · simp only [sigmaHitsEquiv,Equiv.coe_fn_mk,mem_sigma,mem_univ,true_and,mem_observedHits]
    exact ⟨fun ⟨_,he⟩ => he.symm,fun he => ⟨h hl,he.symm⟩⟩

/-- On an arbitrary prescribed fiber, replace the relevant categorical
labels by independent bits at total error bounded by the path count. -/
theorem fiber_expect_error (hk : 0 < k) (K : Finset (Column k q)) (anchor : Good k q)
    (P : Finset (Construction.Path k q)) (F : TestOracle k q → ℚ)
    (hF : ∀ X, F X ∈ Set.Icc 0 1)
    (hDepends : ∀ {X Y}, (∀ r ∈ P, ∀ i, X (r i) i ↔ Y (r i) i) → F X = F Y) :
    let A := activeFiberLabels ∅ P
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    |proj K (fun y => F (fun c i => y c = i)) anchor -
        (independentHits p (by positivity) hp').expect (fun bits => F (fixedTestOracle K anchor A bits))| ≤
      (P.card:ℚ)^2/k := by
  classical
  dsimp only
  let A := activeFiberLabels ∅ P
  have hErr := categorical_columns_expect_error hk A (fun bits => F (fixedTestOracle K anchor A bits))
    (fun _ => hF _)
  have hCat : (categoricalColumns hk A).expect (fun bits => F (fixedTestOracle K anchor A bits)) =
      proj K (fun y => F (fun c i => y c = i)) anchor := by
    rw [categoricalColumns, Law.expect_pushforward, uniform_columns_expect]
    exact expect_congr rfl (fun y _ => hDepends (fun r hr i =>
      fixedTestOracle_word K anchor y A (r i) i (fun _ => mem_activeFiberLabels hr (notMem_empty _))))
  rw [← hCat]
  exact hErr.trans (columnError_le hk A (activeFiberLabels_card_le ∅ P) (activeFiberLabels_total ∅ P))

def insertedTestOracle (K : Finset (Column k q)) (x : Good k q) (A : Column k q → Finset (Fin k))
    (bits : Finset (Σ c, A c)) : TestOracle k q :=
  fun c i => (c ∈ K ∧ x c = i) ∨ ∃ h : i ∈ A c, Sigma.mk c ⟨i,h⟩ ∈ bits

/-- Inserting just the prescribed hits, without deleting conflicting
labels in those columns, adds at most one hit probability per such label
to the coupling error. -/
theorem fiber_expect_insert_error (hk : 0 < k) (K : Finset (Column k q)) (anchor : Good k q)
    (P : Finset (Construction.Path k q)) (F : TestOracle k q → ℚ)
    (hF : ∀ X, F X ∈ Set.Icc 0 1)
    (hDepends : ∀ {X Y}, (∀ r ∈ P, ∀ i, X (r i) i ↔ Y (r i) i) → F X = F Y) :
    let A := activeFiberLabels ∅ P
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    |proj K (fun y => F (fun c i => y c = i)) anchor -
        (independentHits p (by positivity) hp').expect (fun bits => F (insertedTestOracle K anchor A bits))| ≤
      (P.card:ℚ)^2/k+(K.card:ℚ)*P.card/k := by
  classical
  dsimp only
  let A := activeFiberLabels ∅ P
  let I : Finset (Σ c, A c) := K.sigma fun _ => univ
  have hC : I.card ≤ K.card*P.card := by
    unfold I
    rw [card_sigma]
    calc
      _ ≤ ∑ _ ∈ K, P.card := sum_le_sum (fun c _ => by
        simpa only [card_univ,Fintype.card_coe] using activeFiberLabels_card_le ∅ P c)
      _ = _ := by simp
  have hEq (z : Finset (Σ c, A c)) (hz : Disjoint z I) :
      F (fixedTestOracle K anchor A z) = F (insertedTestOracle K anchor A z) := by
    apply hDepends
    intro r _ i
    by_cases hh : r i ∈ K
    · have hn : ¬∃ h : i ∈ A (r i), Sigma.mk (r i) ⟨i,h⟩ ∈ z := by
        rintro ⟨h,hz'⟩
        exact disjoint_left.mp hz hz' (mem_sigma.mpr ⟨hh,mem_univ _⟩)
      simp only [fixedTestOracle,insertedTestOracle,hh,if_pos,true_and,hn,or_false]
    · simp only [fixedTestOracle,insertedTestOracle,hh,if_false,false_and,false_or]
  let p : ℚ := 1/k
  have hp : 0 ≤ p := by positivity
  have hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
  have hIns := independentHits_discrepancy_le hp hp' I
    (fun bits => F (fixedTestOracle K anchor A bits)) (fun bits => F (insertedTestOracle K anchor A bits))
    (fun _ => hF _) (fun _ => hF _) hEq
  have hBound := mul_le_mul_of_nonneg_right (show (I.card:ℚ) ≤ (K.card:ℚ)*P.card by exact_mod_cast hC) hp
  have hMain := fiber_expect_error hk K anchor P F hF hDepends
  refine (abs_sub_le _ _ _).trans (add_le_add hMain (hIns.trans ?_))
  simpa only [p,mul_one_div] using hBound

theorem fiber_event_mass_error (hk : 0 < k) (K : Finset (Column k q)) (anchor : Good k q)
    (P : Finset (Construction.Path k q)) (F : TestOracle k q → ℚ)
    (hF : ∀ X, F X ∈ Set.Icc 0 1)
    (hDepends : ∀ {X Y}, (∀ r ∈ P, ∀ i, X (r i) i ↔ Y (r i) i) → F X = F Y)
    (B : Finset (Good k q)) (hB : B ⊆ fixedFiber K anchor)
    (hReal : ∀ x ∈ fixedFiber K anchor, F (fun c i => x c = i) = Construction.saleIndicator B x) :
    let A := activeFiberLabels ∅ P
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hk)
    |Construction.inventoryMass B - p^K.card*
        (independentHits p (by positivity) hp').expect (fun bits => F (insertedTestOracle K anchor A bits))| ≤
      p^K.card*((P.card:ℚ)^2/k+(K.card:ℚ)*P.card/k) := by
  classical
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  dsimp only
  have hp : 0 ≤ (1/(k:ℚ))^K.card := by positivity
  have h := fiber_expect_insert_error hk K anchor P F hF hDepends
  have hProj : proj K (fun y => F (fun c i => y c = i)) anchor = proj K (Construction.saleIndicator B) anchor := by
    unfold proj
    apply expect_congr rfl
    intro y _
    exact hReal (splice K anchor y) (mem_fixedFiber.mpr (fun c hc => by simp only [splice,if_pos hc]))
  rw [hProj] at h
  rw [inventoryMass_eq_fiber_expect hk K anchor hB,← mul_sub,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left h hp

theorem slice_event_mass_error (i : Fin k) (col : Column k q)
    (P : Finset (Construction.Path k q)) (F : TestOracle k q → ℚ)
    (hF : ∀ X, F X ∈ Set.Icc 0 1)
    (hDepends : ∀ {X Y}, (∀ r ∈ P, ∀ d, X (r d) d ↔ Y (r d) d) → F X = F Y)
    (B : Finset (Good k q)) (hB : B ⊆ slice col i)
    (hReal : ∀ x ∈ slice col i, F (fun c d => x c = d) = Construction.saleIndicator B x) :
    let p : ℚ := 1/k
    let hp' : p ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast (Nat.zero_lt_of_lt i.isLt))
    |Construction.sliceMass i col B - (independentHits p (by positivity) hp').expect
        (fun bits => F (insertedTestOracle {col} (fun _ => i) (activeFiberLabels ∅ P) bits))| ≤
      (P.card:ℚ)^2/k+(P.card:ℚ)/k := by
  classical
  dsimp only
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hFixed : fixedFiber {col} (fun _ => i) = slice col i := by ext x; simp [mem_fixedFiber,mem_slice]
  have h := fiber_event_mass_error hk {col} (fun _ => i) P F hF hDepends B
    (hFixed ▸ hB) (fun x hx => hReal x (hFixed ▸ hx))
  let m : ℚ := (slice col i).card
  let M : ℚ := Fintype.card (Good k q)
  have hm : 0 < m := Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ => i,mem_slice.mpr rfl⟩)
  have hM : 0 < M := Nat.cast_pos.mpr (Construction.inventoryGoods_pos hk)
  have hRatio : m/M = 1/k := Construction.slice_inventoryMass i col
  have hMass : Construction.inventoryMass B = (1/(k:ℚ))*Construction.sliceMass i col B := by
    rw [← hRatio]
    change (B.card:ℚ)/M = m/M*((B.card:ℚ)/m)
    field_simp [hm.ne',hM.ne']
  dsimp only at h
  rw [hMass,card_singleton,pow_one,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1:ℚ)/k)] at h
  simp only [Nat.cast_one,one_mul] at h
  exact le_of_mul_le_mul_left h (by positivity : (0:ℚ) < 1/k)

end
end SubadditiveProphet.Refined
