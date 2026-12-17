import SubadditiveProphet.Refined.Assembly
import SubadditiveProphet.Refined.ThreeNominalLimit
import SubadditiveProphet.Refined.Pricing
import SubadditiveProphet.Refined.ThreeScalarSubdivision
import SubadditiveProphet.Refined.ThreeScalarArithmetic
import SubadditiveProphet.Refined.ThreeOverlapProfile

namespace SubadditiveProphet.Refined.ThreeRecords
open Finset Filter Topology CommonPartition

noncomputable section

variable {k q : ℕ}

def coverTriple (J : Finset (RegularRecord k q)) (hJ : J.card=3) : Fin 3 ↪ RegularRecord k q :=
  (Fintype.equivFinOfCardEq (by simpa using hJ : Fintype.card J=3)).symm.toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem coverTriple_map (J : Finset (RegularRecord k q)) (hJ : J.card=3) :
    (univ : Finset (Fin 3)).map (coverTriple J hJ)=J := by
  classical
  let f := (Fintype.equivFinOfCardEq (by simpa using hJ : Fintype.card J=3)).symm
  have hf : coverTriple J hJ = f.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩ := rfl
  ext j
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_map.mp h
    rw [hf]
    exact (f a).property
  · intro hj
    exact mem_map.mpr ⟨f.symm ⟨j,hj⟩,mem_univ _,by simp [hf]⟩

theorem coverTriple_covers (J : Finset (RegularRecord k q)) (hJ : J.card=3)
    (hcover : (univ : Finset (Good k q)) ⊆ J.biUnion (fun R => R.val.leftover)) :
    (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (coverTriple J hJ j).val.leftover) := by
  intro x hx
  obtain ⟨R,hR,hL⟩ := mem_biUnion.mp (hcover hx)
  rw [← coverTriple_map J hJ] at hR
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hR
  exact mem_biUnion.mpr ⟨j,hj,hL⟩

theorem coverTriple_price (J : Finset (RegularRecord k q)) (hJ : J.card=3) :
    (∑ j : Fin 3, (finalMenu k q).price (some (coverTriple J hJ j)) / Fintype.card (Good k q) : ℚ) =
      ∑ R ∈ J, (finalMenu k q).price (some R) / Fintype.card (Good k q) := by
  let f (R : RegularRecord k q) : ℚ := (finalMenu k q).price (some R) / Fintype.card (Good k q)
  calc
    _ = ∑ R ∈ (univ : Finset (Fin 3)).map (coverTriple J hJ), f R :=
      (sum_map (univ : Finset (Fin 3)) (coverTriple J hJ) f).symm
    _ = _ := by rw [coverTriple_map]

/-- The exact finite target for the three-record ledger before replacing
the nominal stage average and opening by their limits. -/
def UniformThreeStageBound : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, 6144 ∣ k → ∀ (q : ℕ) (R : Fin 3 → RegularRecord k q),
      (univ : Finset (Good k q)) ⊆ univ.biUnion (fun j => (R j).val.leftover) →
      3*((Schedule.openingOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ))+
        c^3+3*normalizedDateSum univ (nominalStageRebate (k := k))+threeRecordSlack-e k ≤
        ((∑ j : Fin 3, (finalMenu k q).price (some (R j)) / Fintype.card (Good k q):ℚ):ℝ)

/-- Transfer a uniform finite stage estimate to the actual size-three
finset covers on the cofinal aligned family used by final assembly. -/
theorem aligned_three_cover_of_stage_bound (hStage : UniformThreeStageBound) :
    AlignedCoverBound (· = 3) := by
  obtain ⟨e,he,hE⟩ := hStage
  have hc : Tendsto (fun k : ℕ => (SubadditiveProphet.Schedule.c k:ℝ)) atTop (𝓝 c) := by
    simpa [SubadditiveProphet.Schedule.c,c] using
      (tendsto_const_nhds (x := (1:ℝ))).sub SubadditiveProphet.Schedule.tendsto_r
  let nominal (k : ℕ) := 3*((Schedule.openingOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ))+
    c^3+3*normalizedDateSum univ (nominalStageRebate (k := k))+threeRecordSlack
  let goal : ℝ := baseCover+3*complementaryCredit
  have hConst : 3*(opening-c)+c^3+3*twoRivalIntegral+threeRecordSlack=goal := by
    have h := three_budget_identity
    unfold threeRecordBudget at h
    unfold goal opening
    linarith only [h]
  have hN : Tendsto nominal atTop (𝓝 goal) := by
    rw [← hConst]
    have h := ((((openingOnGrid_tendsto.sub hc).const_mul (3:ℝ)).const_add (c^3)).add
      (nominalStageRebate_average_limit.const_mul (3:ℝ))).const_add threeRecordSlack
    simpa [nominal,add_comm,add_left_comm,add_assoc] using h
  let E (k : ℕ) := e k+|nominal k-goal|
  have hErr : Tendsto E atTop (𝓝 0) := by
    simpa [E] using he.add ((hN.sub_const goal).abs)
  have hshift : Tendsto (fun n => gridIndex n+2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp gridIndex_tendsto
  refine ⟨fun n => E (gridIndex n+2),hErr.comp hshift,?_⟩
  filter_upwards [hshift.eventually hE] with n hn
  dsimp only
  intro J hJ hcover
  let k := gridIndex n+2
  have hk : 6144 ∣ k := by rw [show k=6144*(n+1) from gridIndex_stages n]; exact dvd_mul_right ..
  have h := hn hk (k^12) (coverTriple J hJ) (coverTriple_covers J hJ hcover)
  rw [coverTriple_price J hJ] at h
  have hAbs := neg_abs_le (nominal k-goal)
  change goal-E k ≤ _
  change nominal k-e k ≤ _ at h
  unfold E
  linarith only [h,hAbs]


/-- Per-rectangle finite estimate. It isolates the local-to-global
ledger assembly from the certification of geometric coverage. -/
def UniformRectangleThreeBound : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, ∀ n m : ℕ, n*m=k → ThreeScalarReplay.MeshSupported n →
      ∀ (q : ℕ) (B : ThreeScalarReplay.Bounds) (policy : ThreeScalarReplay.Policy)
        (T : ThreeScalarReplay.Thresholds) (R : Fin 3 → RegularRecord (n*m) q),
        B.WellFormed →
        ThreeScalarReplay.passes B (ThreeScalarReplay.makeGrid n) policy T = true →
        let W (j : Fin 3) := (R j).val.witness
        B.has (SubadditiveProphet.Budgets.ThreeInventory.commonFraction W)
          (SubadditiveProphet.Budgets.ThreeInventory.pairOnlyFraction W) →
        (univ : Finset (Good (n*m) q)) ⊆ univ.biUnion (fun j => (R j).val.leftover) →
        3*((Schedule.openingOnGrid k:ℝ)-(SubadditiveProphet.Schedule.c k:ℝ))+
          c^3+3*normalizedDateSum univ (nominalStageRebate (k := k))+threeRecordSlack-e k ≤
          ((∑ j : Fin 3, (finalMenu (n*m) q).price (some (R j)) / Fintype.card (Good (n*m) q):ℚ):ℝ)

theorem uniform_three_stage_bound_of_tree (tree : ThreeScalarReplay.ProposedSubdivision)
    (hMesh : tree.supported) (hTree : tree.Valid ThreeScalarReplay.makeGrid ThreeScalarReplay.domain)
    (hLocal : UniformRectangleThreeBound) : UniformThreeStageBound := by
  obtain ⟨e,he,h⟩ := hLocal
  refine ⟨e,he,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k h hk
  intro hAlign q R hCover
  let W (j : Fin 3) := (R j).val.witness
  let x := SubadditiveProphet.Budgets.ThreeInventory.commonFraction W
  let y := SubadditiveProphet.Budgets.ThreeInventory.pairOnlyFraction W
  have hTri := SubadditiveProphet.Budgets.ThreeInventory.empirical_fractions_triangle (W := W) hk
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨hTri.1,by linarith only [hTri.2.1,hTri.2.2]⟩
  have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨hTri.2.1,by linarith only [hTri.1,hTri.2.2]⟩
  obtain ⟨B,n,p,T,hB,hXY,hn,hPass⟩ := tree.accepted_rectangle ThreeScalarReplay.domain
    ThreeScalarReplay.domain_wellFormed hMesh hTree (ThreeScalarReplay.domain_has hx hy)
  have hn' : n∣6144 := hn.parameters.2.2.1
  obtain ⟨m,hm⟩ := hn'.trans hAlign
  subst k
  exact h n m rfl hn q B p T R hB hPass hXY hCover

/-- Entire three-record assembly from a checked tree and the per-rectangle
finite cover estimate. Both premises can be built independently. -/
theorem aligned_three_cover_of_checked_rectangles (tree : ThreeScalarReplay.ProposedSubdivision)
    (hMesh : tree.supported) (hTree : tree.Valid ThreeScalarReplay.makeGrid ThreeScalarReplay.domain)
    (hLocal : UniformRectangleThreeBound) : AlignedCoverBound (· = 3) :=
  aligned_three_cover_of_stage_bound (uniform_three_stage_bound_of_tree tree hMesh hTree hLocal)


private def withinLimits (upper : ℤ) (B : ThreeScalarReplay.Bounds) : Prop :=
  0≤B.x0 ∧ B.x0≤B.x1 ∧ B.x1≤upper ∧ 0≤B.y0 ∧ B.y0≤B.y1 ∧ B.y1≤upper

private theorem uniform_signed_slope_bound_at (upper : ℤ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (B : ThreeScalarReplay.Bounds) (n : ℕ)
      (policy : ThreeScalarReplay.Policy), withinLimits upper B → ThreeScalarReplay.MeshSupported n →
      let grid := ThreeScalarReplay.makeGrid n
      let acc := ThreeScalarReplay.computeAcc B grid (ThreeScalarReplay.conditions B grid) policy
      |((ThreeDyadic.value acc.wmax:ℚ):ℝ)|≤C := by
  classical
  let U := Set.Icc (0:ℤ) upper
  let endpoints : Set (ℤ×ℤ×ℤ×ℤ) := U ×ˢ (U ×ˢ (U ×ˢ U))
  let meshes : Set ℕ := Set.Icc 1 2048
  let policies : Set ThreeScalarReplay.Policy := {.omit,.bestConstant,.earlyPair}
  let S := endpoints ×ˢ (meshes ×ˢ policies)
  let slope (a : (ℤ×ℤ×ℤ×ℤ) × (ℕ×ThreeScalarReplay.Policy)) : ℝ :=
    let B : ThreeScalarReplay.Bounds := ⟨a.1.1,a.1.2.1,a.1.2.2.1,a.1.2.2.2⟩
    let grid := ThreeScalarReplay.makeGrid a.2.1
    let acc := ThreeScalarReplay.computeAcc B grid (ThreeScalarReplay.conditions B grid) a.2.2
    |((ThreeDyadic.value acc.wmax:ℚ):ℝ)|
  have hU : U.Finite := Set.finite_Icc _ _
  have hM : meshes.Finite := Set.finite_Icc _ _
  have hP : policies.Finite := Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton _))
  have hS : S.Finite := (hU.prod (hU.prod (hU.prod hU))).prod (hM.prod hP)
  obtain ⟨C,hC⟩ := (hS.image slope).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro B n policy hB hn
  obtain ⟨hx,hxx,hX,hy,hyy,hY⟩ := hB
  have hp : policy∈policies := by cases policy <;> simp [policies]
  have hm : n∈meshes := ⟨hn.parameters.1,Nat.le_of_dvd (by decide) hn.2⟩
  have ha : ((B.x0,B.x1,B.y0,B.y1),(n,policy)) ∈ S := by
    change (((0≤B.x0 ∧ B.x0≤upper) ∧ ((0≤B.x1 ∧ B.x1≤upper) ∧
      ((0≤B.y0 ∧ B.y0≤upper) ∧ (0≤B.y1 ∧ B.y1≤upper)))) ∧ n∈meshes ∧ policy∈policies)
    exact ⟨⟨⟨hx,hxx.trans hX⟩,⟨⟨hx.trans hxx,hX⟩,⟨⟨hy,hyy.trans hY⟩,hy.trans hyy,hY⟩⟩⟩,hm,hp⟩
  exact (hC ⟨_,ha,rfl⟩).trans (le_max_right _ _)

/-- The signed prefix diagonal is bounded uniformly in the market size.
The finite search domain for this bound is never evaluated. -/
theorem exists_uniform_signed_slope_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (B : ThreeScalarReplay.Bounds) (n : ℕ)
      (policy : ThreeScalarReplay.Policy), B.WellFormed → ThreeScalarReplay.MeshSupported n →
      let grid := ThreeScalarReplay.makeGrid n
      let acc := ThreeScalarReplay.computeAcc B grid (ThreeScalarReplay.conditions B grid) policy
      |((ThreeDyadic.value acc.wmax:ℚ):ℝ)|≤C :=
  uniform_signed_slope_bound_at ThreeDyadic.unit

end
end SubadditiveProphet.Refined.ThreeRecords
