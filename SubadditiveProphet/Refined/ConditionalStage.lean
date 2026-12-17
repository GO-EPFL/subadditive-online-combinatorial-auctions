import SubadditiveProphet.Refined.ConditionalBits

namespace SubadditiveProphet.Refined
open Finset IndependentTests
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def forcedMean {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (M S : Finset α) (f : Finset α → ℚ) : ℚ :=
  (independentHits p hp hp').expect (fun z => f ((z \ M) ∪ S))

theorem forcedMean_bounds {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (M S : Finset α)
    (f : Finset α → ℚ) (hf : ∀ z, f z ∈ Set.Icc 0 1) : forcedMean hp hp' M S f ∈ Set.Icc 0 1 := by
  unfold forcedMean
  constructor
  · rw [← (independentHits (α := α) p hp hp').expect_const (0:ℚ)]
    exact Law.expect_mono _ (fun _ => (hf _).1)
  · rw [← (independentHits (α := α) p hp hp').expect_const (1:ℚ)]
    exact Law.expect_mono _ (fun _ => (hf _).2)

theorem expectation_le_forcedMean_empty {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (M : Finset α)
    (f : Finset α → ℚ) (hf : Antitone f) :
    (independentHits p hp hp').expect f ≤ forcedMean hp hp' M ∅ f := by
  unfold forcedMean
  simpa only [union_empty] using expect_le_expect_erase hp hp' M f hf

theorem forcedMean_covariance {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (M I J : Finset α)
    (f : Finset α → ℚ) (hf : Antitone f) :
    let E (z : Finset α) := Disjoint z (M ∪ I) ∧ (z ∩ J).card ≤ 1
    forcedMean hp hp' (M ∪ I) ∅ f * (independentHits p hp hp').expect (fun z => if E z then 1 else 0) ≤
      (independentHits p hp hp').expect (fun z => if E z then f z else 0) := by
  classical
  dsimp only
  let Q (z : Finset α) : ℚ := if (z ∩ J).card ≤ 1 then 1 else 0
  have hQ : Antitone Q := by
    intro a b hab
    by_cases hb : (b ∩ J).card ≤ 1
    · have ha := (card_le_card (inter_subset_inter hab Subset.rfl)).trans hb
      simp [Q,ha,hb]
    · by_cases ha : (a ∩ J).card ≤ 1 <;> simp [Q,ha,hb]
  have h := antitone_conditional_no_hit hp hp' (M ∪ I) f Q hf hQ
  have hL : (fun z : Finset α => if Disjoint z (M ∪ I) then Q z else 0) =
      fun z => if Disjoint z (M ∪ I) ∧ (z ∩ J).card ≤ 1 then 1 else 0 := by
    funext z
    by_cases hD : Disjoint z (M ∪ I) <;> by_cases hJ : (z ∩ J).card ≤ 1 <;> simp [Q,hD,hJ]
  have hR : (fun z : Finset α => if Disjoint z (M ∪ I) then f z*Q z else 0) =
      fun z => if Disjoint z (M ∪ I) ∧ (z ∩ J).card ≤ 1 then f z else 0 := by
    funext z
    by_cases hD : Disjoint z (M ∪ I) <;> by_cases hJ : (z ∩ J).card ≤ 1 <;> simp [Q,hD,hJ]
  dsimp only at h
  rw [hL,hR] at h
  unfold forcedMean
  simp only [union_empty]
  rw [expect_erase_eq_residual]
  exact h

/-- Averaging the loss due to one inserted hit in the rival window costs
at most the covariance budget after the prefix tests have been erased. -/
theorem forcedMean_single_deficit {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (M I : Finset α) (hMI : Disjoint M I) (hI : I.Nonempty)
    (f : Finset α → ℚ) (hf : Antitone f) {baseline : ℚ}
    (hBaseline : baseline ≤ (independentHits p hp hp').expect f) :
    let q0 := forcedMean hp hp' (M ∪ I) ∅ f
    (1-(1-p)^I.card)*((∑ t : ↥I, (q0-forcedMean hp hp' (M ∪ I) {t.val} f))/(I.card:ℚ)) ≤ q0-baseline := by
  classical
  let L := Function.Embedding.subtype (fun x => x ∈ I)
  let R := Function.Embedding.subtype (fun x => x ∉ I)
  let G (u : Finset α) := f (u \ M)
  have hG : Antitone G := fun _ _ hab => hf (sdiff_subset_sdiff hab Subset.rfl)
  have hB : baseline ≤ (independentHits p hp hp').expect G :=
    hBaseline.trans (expect_le_expect_erase hp hp' M f hf)
  have hMean (a : Finset ↥I) :
      (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} => G (a.map L ∪ b.map R)) =
        forcedMean hp hp' (M ∪ I) (a.map L) f := by
    let g (z : Finset α) := G (a.map L ∪ z)
    change (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} => g (b.map R)) = _
    rw [← expect_erase_eq_residual hp hp' I g]
    unfold forcedMean
    congr 1
    funext z
    unfold g G
    congr 1
    ext x
    have hn : x ∈ a.map L → x ∉ M := by
      rintro hx
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact fun hy => disjoint_left.mp hMI hy y.property
    simp only [mem_sdiff,mem_union,not_or]
    tauto
  have h := overwritten_single_hit_deficit hp hp' I hI G hG hB
  dsimp only at h ⊢
  let Q (a : Finset ↥I) := (independentHits p hp hp').expect (fun b : Finset {x // x ∉ I} =>
    G (a.map L ∪ b.map R))
  change (1-(1-p)^I.card)*((∑ j : ↥I, (Q ∅-Q {j}))/(I.card:ℚ)) ≤ Q ∅-baseline at h
  have hEq : Q = fun a => forcedMean hp hp' (M ∪ I) (a.map L) f := funext hMean
  rw [hEq] at h
  simpa only [map_empty,map_singleton,L,Function.Embedding.subtype_apply] using h

theorem forcedMean_antitone_mask {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) {M N : Finset α}
    (hMN : M ⊆ N) (S : Finset α) (f : Finset α → ℚ) (hf : Antitone f) :
    forcedMean hp hp' M S f ≤ forcedMean hp hp' N S f := by
  unfold forcedMean
  apply Law.expect_mono
  intro z
  exact hf (union_subset_union (sdiff_subset_sdiff Subset.rfl hMN) Subset.rfl)

set_option maxHeartbeats 600000 in
/-- Positive association on the remaining bits gives the product of the
two stage marginal lower bounds after the other hits are suppressed. -/
theorem noHit_joint_lower {p : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (M N T K L : Finset α) (hM : M ⊆ T) (hN : N ⊆ T)
    (f g : Finset α → ℚ) (hf : Antitone f) (hg : Antitone g)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) :
    (1-p)^T.card*forcedMean hp hp' M K f*forcedMean hp hp' N L g ≤
      (independentHits p hp hp').expect (fun z => if Disjoint z T then f (z ∪ K)*g (z ∪ L) else 0) := by
  classical
  have h := independentHits_prescribe_no_hit hp hp' T (fun z => f (z ∪ K)*g (z ∪ L))
  have hNull {n : Finset α} (g : Finset α → ℚ) (h : ∀ z, 0 ≤ g z) : 0 ≤ forcedMean hp hp' n ∅ g := by
    unfold forcedMean
    rw [← (independentHits (α := α) p hp hp').expect_const (0:ℚ)]
    exact Law.expect_mono _ (fun _ => h _)
  let fn (z : Finset α) := f (z ∪ K)
  let gn (z : Finset α) := g (z ∪ L)
  have h₀ : 0 ≤ forcedMean hp hp' N L g := by simpa [forcedMean,gn] using hNull (n := N) gn (fun z => hg0 _)
  have h₁ : 0 ≤ forcedMean hp hp' T K f := by simpa [forcedMean,fn] using hNull (n := T) fn (fun z => hf0 _)
  have hMono := mul_le_mul (forcedMean_antitone_mask hp hp' hM K f hf)
    (forcedMean_antitone_mask hp hp' hN L g hg) h₀ h₁
  let e := Function.Embedding.subtype (fun x => x ∉ T)
  let hF (u : Finset {x // x ∉ T}) := fn (u.map e)
  let hG (u : Finset {x // x ∉ T}) := gn (u.map e)
  have hf' : Antitone hF := fun a b hab => hf (union_subset_union (map_subset_map.mpr hab) Subset.rfl)
  have hg' : Antitone hG := fun a b hab => hg (union_subset_union (map_subset_map.mpr hab) Subset.rfl)
  have hProd := harris_hits_antitone hp hp' hF hG hf' hg'
  have hEF : forcedMean hp hp' T K f = (independentHits p hp hp').expect hF :=
    expect_erase_eq_residual hp hp' T fn
  have hEG : forcedMean hp hp' T L g = (independentHits p hp hp').expect hG :=
    expect_erase_eq_residual hp hp' T gn
  rw [← hEF,← hEG] at hProd
  rw [h,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hMono.trans hProd) (pow_nonneg (sub_nonneg.mpr hp') _)

/-- For a Bernoulli window of expected hit count at most one, the chance
of at least one hit is at least half its expected count. -/
theorem half_hit_count_le {p : ℚ} (hp : 0 ≤ p) (hp' : p < 1) (n : ℕ)
    (hN : (n:ℚ)*p ≤ 1) : (n:ℚ)*p/2 ≤ 1-(1-p)^n := by
  have hw : 0 < 1-p := sub_pos.mpr hp'
  have hpw : 1+p ≤ (1-p)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hw).mpr
    nlinarith only [sq_nonneg p]
  have hBern := one_add_mul_le_pow (show (-2:ℚ) ≤ p by linarith only [hp]) n
  have hInv := hBern.trans (pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ 1+p) hpw n)
  rw [inv_pow] at hInv
  rw [← one_div] at hInv
  have hProd := (le_div_iff₀ (pow_pos hw n)).mp hInv
  have hNon : 0 ≤ (n:ℚ)*p := by positivity
  have hOne : (1-p)^n ≤ 1 := pow_le_one₀ hw.le (by linarith only [hp])
  have h' : (n:ℚ)*p*(1-(1-p)^n) ≤ 1-(1-p)^n := mul_le_of_le_one_left (sub_nonneg.mpr hOne) hN
  nlinarith only [hProd,h',hNon]

theorem normalized_mean_loss_le {p e loss budget : ℚ} (hp : 0 ≤ p) (hp' : p < 1)
    (n : ℕ) (hn : 0 < n) (hN : (n:ℚ)*p ≤ 1) (he : 0 ≤ e) (hl : 0 ≤ loss)
    (h : e*((1-(1-p)^n)*(loss/(n:ℚ))) ≤ budget) : e*(p*loss) ≤ 2*budget := by
  have hHalf := half_hit_count_le hp hp' n hN
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  have hA := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHalf (div_nonneg hl hn'.le)) he
  have hEq : (n:ℚ)*p/2*(loss/(n:ℚ)) = (p*loss)/2 := by field_simp [hn'.ne']
  rw [hEq] at hA
  linarith only [hA,h]

end
end SubadditiveProphet.Refined
