import SubadditiveProphet.Budgets.FiveHitUniform
import SubadditiveProphet.Budgets.FiveCost
import SubadditiveProphet.Budgets.BasicBranches

/-! Combine scalar five-record bounds with actual finite-market costs. -/
namespace SubadditiveProphet.Budgets
open Finset Filter Topology CommonPartition Construction
noncomputable section

/-- The three scalar certificates used in the small-unanimity branch. -/
def FiveSmallScalarBound : Prop :=
  ∀ x z s m : ℝ, 0≤x → x≤1/5 → 0≤z → z≤1 → 0≤s → s≤1 → 0≤m → m≤1 →
    x+3*z/5≤s → x+z/3≤m → m≤s → x+z≤1 →
    G < 5*baseBudget (Real.exp (-x))+fivePremium x z s m+
      max (harrisHitBound 5 (Real.exp (-x))) (max (fivePairedBudget x s m) (fiveSharedBudget x z))

theorem uniform_five_small_near_basic_budget (scalar : FiveSmallScalarBound) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0<k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), J.card=5 →
        let W := fun j => (R j).val.witness
        ((unanimousDates J W).card:ℝ)/k≤1/5 →
        G < (inventoryMass (nearJointHitGoods J W):ℝ) →
        G-e k ≤ (basicBudget hk J R J:ℝ) := by
  obtain ⟨a,ha,HA⟩ := uniform_five_basic_cost
  obtain ⟨b,hb,HB⟩ := uniform_five_hit_bounds
  obtain ⟨d,hd,HD⟩ := uniform_harris_hit_of_near 5
  refine ⟨fun k => a k+max (b k) (d k),by simpa using ha.add (hb.max hd),?_⟩
  filter_upwards [HA,HB,HD] with k KA KB KD hk q ι hι J R hJ W hx hNear
  obtain ⟨l,r₁,hl,ht,l',r',hl',hm⟩ := exists_ranked_five_pairs J W hJ
  let E := unanimousDates J W
  let Z := fourOneDates J W
  let M := fiveOutside J l r₁
  let S := (pairDates W l r₁).card
  let T := (pairDates W l' r').card
  let x : ℝ := (E.card:ℝ)/k
  let z : ℝ := (Z.card:ℝ)/k
  let s : ℝ := (S:ℝ)/k
  let m : ℝ := (T:ℝ)/k
  let u := Real.exp (-x)
  have hk' : 0<(k:ℝ) := by positivity
  have hcard (P : Finset (Fin k)) : P.card≤k := by simpa using card_le_univ P
  have hunit (P : Finset (Fin k)) : ((P.card:ℝ)/k)≤1 :=
    (div_le_one hk').2 (by exact_mod_cast hcard P)
  have hT : T≤S := ht (l',r') (by
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hl'
    exact mem_offDiag.mpr ⟨fiveOutside_subset J l r₁ h₁,fiveOutside_subset J l r₁ h₂,h₃⟩)
  obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hl
  have hE := five_date_count_bound J W hJ
  have hSD := five_main_coincidence_constraint J W hJ S ht
  have hTD := five_outside_coincidence_constraint (S := M) W hJ (fiveOutside_subset J l r₁)
    (card_fiveOutside h₁ h₂ h₃ hJ) T hm
  have hxz : x+z≤1 := by
    unfold x z
    rw [← add_div]
    apply (div_le_one hk').2
    exact_mod_cast hE
  have hxs : x+3*z/5≤s := by
    have H : 20*(E.card:ℝ)+12*(Z.card:ℝ)≤20*(S:ℝ) := by exact_mod_cast hSD
    unfold x z s
    field_simp
    linarith only [H]
  have hxm : x+z/3≤m := by
    have H : 6*(E.card:ℝ)+2*(Z.card:ℝ)≤6*(T:ℝ) := by exact_mod_cast hTD
    unfold x z m
    field_simp
    linarith only [H]
  have hms : m≤s := div_le_div_of_nonneg_right (by exact_mod_cast hT) hk'.le
  have hMain := scalar x z s m (by unfold x; positivity) hx (by unfold z; positivity) (hunit Z)
    (by unfold s; positivity) (hunit (pairDates W l r₁)) (by unfold m; positivity)
    (hunit (pairDates W l' r')) hxs hxm hms hxz
  have hBase := KA q ι J R hk l r₁ hJ hl T hT ht hm
  dsimp only at hBase
  change 5*baseBudget u+fivePremium x z s m+(inventoryMass (jointHitGoods J W):ℝ)-a k ≤ _ at hBase
  have hPS := KB q ι J W l r₁ l' r' hJ hl hl'
  dsimp only at hPS
  change max (fivePairedBudget x s m) (fiveSharedBudget x z)-b k ≤ _ at hPS
  have hHa := KD q ι J W ⟨l,h₁⟩ (by omega) 0 le_rfl (by linarith only [hNear])
  rw [neg_div,hJ,Nat.cast_ofNat,sub_zero] at hHa
  have hHit : max (harrisHitBound 5 u) (max (fivePairedBudget x s m) (fiveSharedBudget x z))-
      max (b k) (d k) ≤ (inventoryMass (jointHitGoods J W):ℝ) := by
    rw [← max_sub_sub_right]
    exact max_le
      ((sub_le_sub_left (le_max_right ..) _).trans hHa)
      ((sub_le_sub_left (le_max_left ..) _).trans hPS)
  linarith only [hMain,hBase,hHit]

theorem uniform_five_through_seven_high_near (scalar : FiveSmallScalarBound) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (hk : 0<k) (q : ℕ) (ι : Type) [DecidableEq ι]
        (J : Finset ι) (R : ι → RegularRecord k q), 5≤J.card → J.card≤7 →
        G < (inventoryMass (nearJointHitGoods J (fun j => (R j).val.witness)):ℝ) →
        G-e k ≤ (basicBudget hk J R J:ℝ) := by
  obtain ⟨a,ha,HA⟩ := uniform_five_small_near_basic_budget scalar
  obtain ⟨b,hb,HB⟩ := uniform_harris_near_basic_budget 7
  refine ⟨fun k => max (a k) (b k),by simpa using ha.max hb,?_⟩
  filter_upwards [HA,HB] with k KA KB hk q ι hι J R hlo hhi hNear
  let W := fun j => (R j).val.witness
  let x : ℝ := ((unanimousDates J W).card:ℝ)/k
  by_cases hSmall : J.card=5 ∧ x≤1/5
  · exact (sub_le_sub_left (le_max_left ..) _).trans (KA hk q ι J R hSmall.1 hSmall.2 hNear)
  have hLarge : (J.card=5 ∧ 1/5≤x) ∨ J.card=6 ∨ J.card=7 := by
    by_cases h5 : J.card=5
    · exact Or.inl ⟨h5,le_of_lt (lt_of_not_ge (fun h => hSmall ⟨h5,h⟩))⟩
    · right
      omega
  have h := KB q ι J J R hk Subset.rfl hhi hLarge 0 le_rfl (by linarith only [hNear])
  rw [sub_zero] at h
  exact (sub_le_sub_left (le_max_right ..) _).trans h

end
end SubadditiveProphet.Budgets
