import SubadditiveProphet.Budgets.ThreeSelector

/-! Uniform finite residue grid for the symmetric three-date selector. -/
namespace SubadditiveProphet.Budgets.ThreeSelector
open Finset Interval Filter Topology Real
open scoped BigOperators
noncomputable section

private theorem scale_pos : 0 < (expScale : ℝ) := by norm_num [expScale]

private theorem r_enclosure :
    (rFloor:ℝ)/expScale ≤ r ∧ r ≤ (rCeil:ℝ)/expScale := by
  have h := Box.contains_expPoint (-1) 24 (by decide) (by norm_num)
  have hw := h.weaken (J := ⟨(rFloor:ℚ)/expScale,(rCeil:ℚ)/expScale⟩)
    (by decide +kernel) (by decide +kernel)
  simp only [Box.Contains] at hw
  push_cast at hw
  simpa [r] using hw

private theorem correction_enclosure : correction ≤ (eCeil:ℝ)/expScale := by
  have h := Box.contains_expPoint (3/500) 15 (by decide) (by norm_num)
  have hw := h.weaken (J := ⟨1,(eCeil:ℚ)/expScale⟩) (by decide +kernel) (by decide +kernel)
  have hb := hw.2
  change exp (((3/500 : ℚ):ℝ)) ≤ (((eCeil:ℚ)/expScale:ℚ):ℝ) at hb
  push_cast at hb
  simpa only [correction] using hb
theorem weightUnits_le_quota {i : ℕ} (hi : i < bins) :
    (weightUnits i : ℝ)/weightScale ≤ quota ((i:ℝ)/500) := by
  let s : ℝ := (i:ℝ)/500
  let a : ℕ := expScale-(gridUnits i+1)
  let d : ℕ := rCeil*eCeil*(bins-i)^2
  let n : ℕ := (rCeil+expScale)*a*500^2
  have hSub : 0 < bins-i := Nat.sub_pos_of_lt hi
  have hd : 0 < (d:ℝ) := by
    have hSub' : 0 < ((bins-i:ℕ):ℝ) := by exact_mod_cast hSub
    dsimp [d]
    push_cast
    exact mul_pos (by norm_num [rCeil,eCeil]) (sq_pos_of_pos hSub')
  have hW : 0 < (weightScale:ℝ) := by norm_num [weightScale]
  have hNat : weightUnits i*d ≤ weightScale*n := by
    have he : weightUnits i = min weightScale (weightScale*n/d) := by
      simp only [weightUnits,n,a,d,mul_assoc]
    rw [he]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have hfrac : (weightUnits i : ℝ)/weightScale ≤ (n:ℝ)/d := by
    apply (div_le_iff₀ hW).mpr
    calc
      _ ≤ ((weightScale:ℝ)*(n:ℝ))/d := (le_div_iff₀ hd).mpr (by exact_mod_cast hNat)
      _ = _ := by ring
  have hBin : ((bins-i:ℕ):ℝ) = 500*(horizon-s) := by
    rw [Nat.cast_sub hi.le]
    norm_num [bins,horizon,s]
    ring
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : 0 < horizon-s := by nlinarith only [hBin, show 0 < ((bins-i:ℕ):ℝ) by exact_mod_cast hSub]
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < correction := by unfold correction; positivity
  have hR : 0 < (rCeil:ℝ) := by norm_num [rCeil]
  have hE : 0 < (eCeil:ℝ) := by norm_num [eCeil]
  have hqeq : (n:ℝ)/d =
      ((1+1/((rCeil:ℝ)/expScale))*((a:ℝ)/expScale))/(((eCeil:ℝ)/expScale)*(horizon-s)^2) := by
    dsimp [n,d]
    push_cast
    rw [hBin]
    field_simp [hR.ne', hE.ne', scale_pos.ne', hs₁.ne']
    ring
  have ha : (a:ℝ)/expScale ≤ 1-exp (-s) := by
    by_cases h : gridUnits i+1 ≤ expScale
    · dsimp [a]
      rw [Nat.cast_sub h,sub_div,div_self scale_pos.ne']
      exact sub_le_sub_left (by simpa only [s,neg_div,Nat.cast_add,Nat.cast_one] using (grid_enclosure i hi.le).2) 1
    · have h' : expScale ≤ gridUnits i+1 := (Nat.lt_of_not_ge h).le
      have hs := exp_le_one_iff.mpr (by linarith : -s ≤ 0)
      simp [a,Nat.sub_eq_zero_of_le h',sub_nonneg.mpr hs]
  have hcoef : 1+1/((rCeil:ℝ)/expScale) ≤ 2*(1+c/(2*r)) := by
    calc
      _ ≤ 1+1/r := add_le_add le_rfl (one_div_le_one_div_of_le hr r_enclosure.2)
      _ = _ := by unfold c; field_simp [hr.ne']; ring
  have hn₀ : 0 ≤ ((1+1/((rCeil:ℝ)/expScale))*((a:ℝ)/expScale)) := by
    exact mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
  have hn_le : (1+1/((rCeil:ℝ)/expScale))*((a:ℝ)/expScale) ≤
      2*(1+c/(2*r))*(1-exp (-s)) := by
    have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
    exact mul_le_mul hcoef ha (div_nonneg (Nat.cast_nonneg _) scale_pos.le) (by positivity)
  have hd_le := mul_le_mul_of_nonneg_right correction_enclosure (sq_nonneg (horizon-s))
  rw [hqeq] at hfrac
  exact hfrac.trans (div_le_div₀ (hn₀.trans hn_le) hn_le (mul_pos he (sq_pos_of_pos hs₁)) hd_le)

theorem quota_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < horizon) : quota s ≤ quota t := by
  have hgap : 0 < horizon-t := sub_pos.mpr ht
  have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < correction := by unfold correction; positivity
  have hcoef : 0 ≤ 2*(1+c/(2*r)) := by positivity
  have hn := mul_nonneg hcoef (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith : -s ≤ 0)))
  have hmon := mul_le_mul_of_nonneg_left (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hst)) 1) hcoef
  have hd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hgap.le (sub_le_sub_left hst _) 2) he.le
  exact div_le_div₀ (hn.trans hmon) hmon (mul_pos he (sq_pos_of_pos hgap)) hd

theorem weightUnits_le_one (i : ℕ) : (weightUnits i : ℝ)/weightScale ≤ 1 := by
  have hW : 0 < (weightScale:ℝ) := by norm_num [weightScale]
  apply (div_le_one hW).mpr
  exact_mod_cast (show weightUnits i ≤ weightScale from min_le_left _ _)

/-- Every occupied cell on a section obeys the section's quota. The choice
of the minimum bin makes the construction symmetric. -/
theorem cell_fraction_le_quota {i j h : ℕ} {s : ℝ} (hcell : i+j+h+3 ≤ bins)
    (hs : (i:ℝ)/500 ≤ s) (hs' : s < horizon) :
    (weightUnits (min i (min j h)):ℝ)/weightScale ≤ quota s := by
  let m := min i (min j h)
  have hmi : m ≤ i := min_le_left _ _
  have hm : m < bins := by omega
  have hh : (m:ℝ)/500 ≤ s := by
    apply le_trans _ hs
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmi) (by norm_num)
  exact (weightUnits_le_quota hm).trans (quota_mono (by positivity) hh hs')

private theorem twice_triangle_size (u : ℕ) : 2*(∑ j ∈ range u, (u-j)) = u*(u+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [sum_range_succ, show u.succ-u = 1 by omega]
      have he : (∑ j ∈ range u, (u.succ-j)) = (∑ j ∈ range u, (u-j)) + u := by
        calc
          _ = ∑ j ∈ range u, ((u-j)+1) := by
            apply sum_congr rfl
            intro j hj
            have hj' := mem_range.mp hj
            omega
          _ = _ := by simp [sum_add_distrib]
      rw [he]
      calc
        _ = 2*(∑ j ∈ range u, (u-j)) + 2*u + 2 := by ring
        _ = _ := by rw [ih]; ring

/-- Total section area when each cell provides its indicated fraction
uniformly along the fixed coordinate. -/
def sectionArea (i : ℕ) : ℝ :=
  (∑ j ∈ range (133-i), ∑ h ∈ range (133-i-j), (weightUnits (min i (min j h)):ℝ)/weightScale)/500^2

theorem section_area_cap {i : ℕ} {s : ℝ} (hi : i < bins) (hs : (i:ℝ)/500 ≤ s) :
    sectionArea i ≤ (1+c/(2*r))*(1-exp (-s))/correction := by
  let s₀ : ℝ := (i:ℝ)/500
  let u : ℕ := 133-i
  have hi' : i < 135 := hi
  have hiReal : (i:ℝ) < 135 := by exact_mod_cast hi'
  have hs₀ : 0 ≤ s₀ := by dsimp [s₀]; positivity
  have hs₁ : s₀ < horizon := by unfold horizon; dsimp [s₀]; linarith only [hiReal]
  have hgap : 0 < horizon-s₀ := sub_pos.mpr hs₁
  have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < correction := by unfold correction; positivity
  have hq : 0 ≤ quota s₀ := by
    unfold quota
    have hu : 0 ≤ 1-exp (-s₀) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    positivity
  have hEach : (∑ j ∈ range u, ∑ h ∈ range (u-j),
      (weightUnits (min i (min j h)):ℝ)/weightScale) ≤ (∑ j ∈ range u, ((u-j:ℕ):ℝ))*quota s₀ := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    calc
      _ ≤ ∑ _h ∈ range (u-j), quota s₀ := by
        apply sum_le_sum
        intro h hh
        have hb : i+j+h+3 ≤ bins := by
          have hj' := mem_range.mp hj
          have hh' := mem_range.mp hh
          dsimp [u] at hj' hh'
          unfold bins
          omega
        exact cell_fraction_le_quota hb le_rfl hs₁
      _ = _ := by simp [nsmul_eq_mul]
  have hU₀ : u ≤ bins-i := by dsimp [u,bins]; omega
  have hU₁ : u+1 ≤ bins-i := by dsimp [u,bins]; omega
  have htri : (∑ j ∈ range u, ((u-j:ℕ):ℝ)) ≤ (((bins-i:ℕ):ℝ)^2/2) := by
    have hprod : (u:ℝ)*((u:ℝ)+1) ≤ ((bins-i:ℕ):ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast hU₀) (by exact_mod_cast hU₁) (by positivity) (Nat.cast_nonneg _)
    have hsz : 2*(∑ j ∈ range u, ((u-j:ℕ):ℝ)) = (u:ℝ)*((u:ℝ)+1) := by exact_mod_cast twice_triangle_size u
    linarith only [hsz,hprod]
  have hbin : ((bins-i:ℕ):ℝ) = 500*(horizon-s₀) := by
    rw [Nat.cast_sub hi.le]
    norm_num [bins,horizon,s₀]
    ring
  calc
    _ ≤ (∑ j ∈ range u, ((u-j:ℕ):ℝ))*quota s₀/500^2 :=
      div_le_div_of_nonneg_right hEach (by positivity)
    _ ≤ (((bins-i:ℕ):ℝ)^2/2)*quota s₀/500^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htri hq) (by positivity)
    _ = (1+c/(2*r))*(1-exp (-s₀))/correction := by
      rw [hbin]
      unfold quota
      field_simp [hgap.ne',he.ne']
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ he.le
      have hExp : exp (-s) ≤ exp (-s₀) := exp_le_exp.mpr (neg_le_neg hs)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hExp 1) (by positivity)

theorem area_rebate_headroom {i : ℕ} {s j : ℝ} (hi : i < bins) (hs : (i:ℝ)/500 ≤ s)
    (hj : r^3*c/2*exp (-s)*(1-exp (-s)) ≤ j) :
    r^2*exp (-s)*correction*sectionArea i ≤
      (r*exp (-s))*(r-r*exp (-s))+j/r^2 := by
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < correction := by unfold correction; positivity
  calc
    _ ≤ r^2*exp (-s)*correction*((1+c/(2*r))*(1-exp (-s))/correction) :=
      mul_le_mul_of_nonneg_left (section_area_cap hi hs) (by positivity)
    _ = (r*exp (-s))*(r-r*exp (-s))+(r^3*c/2*exp (-s)*(1-exp (-s)))/r^2 := by
      field_simp [hr.ne',he.ne']
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hj (sq_nonneg _))


/-- Omit the partial block at the edge of each date bin. This leaves the
same number of complete residue blocks in every bin. -/
def residueBlocks (k : ℕ) : ℕ := (k/500-1)/weightScale

def binStart (k : ℕ) (i : Fin bins) : ℕ := (k*i.val+499)/500

abbrev WithinBin (k : ℕ) := Fin (residueBlocks k) × Fin weightScale

abbrev EncodedDate (k : ℕ) := Fin bins × WithinBin k

private theorem weightScale_pos : 0 < weightScale := by decide

private theorem blocks_fit (k : ℕ) :
    (residueBlocks k)*weightScale ≤ k/500-1 :=
  Nat.div_mul_le_self _ _

private theorem bin_end (k : ℕ) (i : Fin bins) (hk : 500 ≤ k) :
    binStart k i+(residueBlocks k)*weightScale ≤ k*(i.val+1)/500 := by
  have hb := blocks_fit k
  have h := Nat.mod_lt (k*i.val) (by decide : 0 < 500)
  have h' := Nat.mod_add_div (k*i.val) 500
  have hk' := Nat.mod_add_div k 500
  have hkmod := Nat.mod_lt k (by decide : 0 < 500)
  unfold binStart
  rw [Nat.mul_succ]
  omega

private theorem local_offset_lt (k : ℕ) (a : WithinBin k) :
    a.1.val*weightScale+a.2.val < residueBlocks k*weightScale := by
  have ha : a.1.val+1 ≤ residueBlocks k := a.1.isLt
  have hb := a.2.isLt
  have h := Nat.mul_le_mul_right weightScale ha
  rw [Nat.add_mul,one_mul] at h
  omega

/-- Sparse bin embedding, keeping both coordinates within each complete
residue block and leaving all retained dates in the menu's horizon. -/
def decodeDate {k : ℕ} (hk : 500 ≤ k) (a : EncodedDate k) : Fin k :=
  ⟨binStart k a.1+a.2.1.val*weightScale+a.2.2.val,by
    have hb := bin_end k a.1 hk
    have hc := local_offset_lt k a.2
    have hi : a.1.val+1 ≤ 135 := a.1.isLt
    have hm := Nat.mul_le_mul_left k hi
    omega⟩

theorem decodeDate_lower {k : ℕ} (hk : 500 ≤ k) (a : EncodedDate k) :
    (a.1.val:ℝ)/500 ≤ ((decodeDate hk a).val:ℝ)/k := by
  have hd : k*a.1.val ≤ 500*(decodeDate hk a).val := by
    have h := Nat.mod_lt (k*a.1.val+499) (by decide : 0 < 500)
    have h' := Nat.mod_add_div (k*a.1.val+499) 500
    change k*a.1.val ≤ 500*(binStart k a.1+a.2.1.val*weightScale+a.2.2.val)
    unfold binStart
    omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  apply (le_div_iff₀ hk').mpr
  have he : (k:ℝ)*(a.1.val:ℝ) ≤ 500*((decodeDate hk a).val:ℝ) := by exact_mod_cast hd
  linarith only [he]

theorem decodeDate_upper {k : ℕ} (hk : 500 ≤ k) (a : EncodedDate k) :
    (((decodeDate hk a).val:ℝ)+1)/k ≤ ((a.1.val:ℝ)+1)/500 := by
  have he := bin_end k a.1 hk
  have hloc := local_offset_lt k a.2
  have hd : (decodeDate hk a).val+1 ≤ k*(a.1.val+1)/500 := by
    change binStart k a.1+a.2.1.val*weightScale+a.2.2.val+1 ≤ _
    omega
  have hm : 500*((decodeDate hk a).val+1) ≤ k*(a.1.val+1) := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  apply (div_le_iff₀ hk').mpr
  have hc : (500:ℝ)*(((decodeDate hk a).val:ℝ)+1) ≤ (k:ℝ)*((a.1.val:ℝ)+1) := by exact_mod_cast hm
  linarith only [hc]

theorem decodeDate_injective {k : ℕ} (hk : 500 ≤ k) : Function.Injective (decodeDate hk) := by
  intro a b hab
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hbin : a.1 = b.1 := by
    apply Fin.ext
    rcases lt_trichotomy a.1.val b.1.val with h | h | h
    · exfalso
      have hle : ((a.1.val:ℝ)+1) ≤ (b.1.val:ℝ) := by exact_mod_cast h
      have hh := (div_lt_div_of_pos_right (lt_add_one ((decodeDate hk a).val:ℝ)) hk').trans_le
        (decodeDate_upper hk a)
      rw [hab] at hh
      linarith only [hh,decodeDate_lower hk b,hle]
    · exact h
    · exfalso
      have hle : ((b.1.val:ℝ)+1) ≤ (a.1.val:ℝ) := by exact_mod_cast h
      have hh := (div_lt_div_of_pos_right (lt_add_one ((decodeDate hk b).val:ℝ)) hk').trans_le
        (decodeDate_upper hk b)
      rw [←hab] at hh
      linarith only [hh,decodeDate_lower hk a,hle]
  have ho := congrArg Fin.val hab
  change binStart k a.1+a.2.1.val*weightScale+a.2.2.val =
    binStart k b.1+b.2.1.val*weightScale+b.2.2.val at ho
  rw [hbin] at ho
  have hseg : a.2.1.val*weightScale+a.2.2.val = b.2.1.val*weightScale+b.2.2.val := by omega
  have hr := congrArg (fun n : ℕ => n%weightScale) hseg
  simp only [Nat.mul_add_mod_of_lt a.2.2.isLt,Nat.mul_add_mod_of_lt b.2.2.isLt] at hr
  have hbl : a.2.1.val = b.2.1.val := by
    rw [hr] at hseg
    exact Nat.eq_of_mul_eq_mul_right weightScale_pos (Nat.add_right_cancel hseg)
  exact Prod.ext hbin (Prod.ext (Fin.ext hbl) (Fin.ext hr))

def dateEmbedding {k : ℕ} (hk : 500 ≤ k) : EncodedDate k ↪ Fin k :=
  ⟨decodeDate hk,decodeDate_injective hk⟩

theorem decodeDate_in_horizon {k : ℕ} (hk : 500 ≤ k) (a : EncodedDate k) :
    100*((decodeDate hk a).val+1) ≤ 27*k := by
  have hi : a.1.val+1 ≤ 135 := a.1.isLt
  have hm := Nat.mul_le_mul_left k hi
  have hend := bin_end k a.1 hk
  have hor := local_offset_lt k a.2
  change 100*(binStart k a.1+a.2.1.val*weightScale+a.2.2.val+1) ≤ 27*k
  omega

/-- With one residue fixed, the within-cell selector keeps the same number
of pairs for every row of either free bin. -/
theorem within_bin_pairs_card (k w : ℕ) (hw : w ≤ weightScale) (a : Fin weightScale) :
    Fintype.card {p : WithinBin k × WithinBin k // (a+p.1.2+p.2.2).val < w} =
      (residueBlocks k)^2*(weightScale*w) := by
  let e : {p : WithinBin k × WithinBin k // (a+p.1.2+p.2.2).val < w} ≃
      (Fin (residueBlocks k) × Fin (residueBlocks k)) ×
        {p : Fin weightScale × Fin weightScale // (a+p.1+p.2).val < w} :=
    { toFun := fun p => ((p.val.1.1,p.val.2.1),⟨(p.val.1.2,p.val.2.2),p.property⟩)
      invFun := fun p => ⟨((p.1.1,p.2.val.1),(p.1.2,p.2.val.2)),p.2.property⟩
      left_inv := by rintro ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨i,j⟩,⟨⟨a,b⟩,h⟩⟩; rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    residue_selected_pairs_card weightScale_pos hw]
  ring

private theorem cell_kernel_pos {i j h : ℕ} (hcell : i+j+h+3 ≤ bins) :
    0 < kernelUnits i j h := by
  have hbin : i+j+h+3 ≤ 135 := hcell
  have bound_at (n : ℕ) (hn : n < 136) : 996184991944 ≤ gridUnits n + 1827862371*n :=
    of_decide_eq_true (List.all_eq_true.mp grid_affine_certificate n (List.mem_range.mpr hn))
  have ha := bound_at (i+1) (by omega)
  have hb := bound_at (j+1) (by omega)
  have hc := bound_at (h+1) (by omega)
  have hsum : 2741793555747 ≤ gridUnits (i+1)+gridUnits (j+1)+gridUnits (h+1) := by omega
  have hp := (by decide +kernel : eCeil*expScale < rFloor*2741793555747).trans_le
    (Nat.mul_le_mul_left _ hsum)
  exact Nat.sub_pos_of_lt hp

private def rowCells (i : ℕ) : Finset (ℕ × ℕ) :=
  (range (133-i) ×ˢ range (133-i)).filter fun p => p.1+p.2 < 133-i

private theorem mem_rowCells {i : ℕ} {p : ℕ × ℕ} :
    p ∈ rowCells i ↔ i+p.1+p.2+3 ≤ bins := by
  simp only [rowCells,mem_filter,mem_product,mem_range,bins]
  omega

private theorem sum_rowCells {α : Type} [AddCommMonoid α] (i : ℕ) (f : ℕ × ℕ → α) :
    ∑ p ∈ rowCells i, f p = ∑ j ∈ range (133-i), ∑ h ∈ range (133-i-j), f (j,h) := by
  classical
  unfold rowCells
  rw [sum_filter,sum_product]
  simp_rw [←sum_filter]
  apply sum_congr rfl
  intro j _
  have he : (range (133-i)).filter (fun h => j+h<133-i) = range (133-i-j) := by
    ext h
    simp only [mem_filter,mem_range]
    omega
  rw [he]

private def withBin (j : ℕ) : Fin bins := ⟨j%bins,Nat.mod_lt _ (by decide)⟩

private def labelPair (k : ℕ) (p : ℕ × ℕ) : (WithinBin k × WithinBin k) ↪ (EncodedDate k × EncodedDate k) where
  toFun a := ((withBin p.1,a.1),(withBin p.2,a.2))
  inj' := fun _ _ h => Prod.ext (congrArg (Prod.snd ∘ Prod.fst) h) (congrArg (Prod.snd ∘ Prod.snd) h)

private def withinCell (k : ℕ) (a : Fin weightScale) (w : ℕ) : Finset (WithinBin k × WithinBin k) :=
  univ.filter fun p => (a+p.1.2+p.2.2).val < w

private theorem withinCell_card (k w : ℕ) (hw : w ≤ weightScale) (a : Fin weightScale) :
    (withinCell k a w).card = (residueBlocks k)^2*(weightScale*w) := by
  let e : (withinCell k a w) ≃ {p : WithinBin k × WithinBin k // (a+p.1.2+p.2.2).val < w} :=
    Equiv.subtypeEquivRight (fun p => by simp [withinCell])
  rw [←Fintype.card_coe,Fintype.card_congr e,within_bin_pairs_card k w hw]

/-- The selected pairs whose two free bins are specified by the labels. -/
private def cellPairs (k : ℕ) (a : EncodedDate k) (p : ℕ × ℕ) : Finset (EncodedDate k × EncodedDate k) :=
  (withinCell k a.2.2 (weightUnits (min a.1.val (min p.1 p.2)))).map (labelPair k p)

private theorem cellPairs_disjoint (k : ℕ) (a : EncodedDate k) :
    (rowCells a.1.val : Set (ℕ×ℕ)).PairwiseDisjoint (cellPairs k a) := by
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨d,_,hd⟩ := Finset.mem_map.mp hy
  change p ∈ rowCells a.1.val at hp
  change q ∈ rowCells a.1.val at hq
  have hp' := mem_rowCells.mp hp
  have hq' := mem_rowCells.mp hq
  have he₁ := congrArg (fun p : EncodedDate k × EncodedDate k => p.1.1.val) hd
  have he₂ := congrArg (fun p : EncodedDate k × EncodedDate k => p.2.1.val) hd
  change q.1%bins=p.1%bins at he₁
  change q.2%bins=p.2%bins at he₂
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he₁ he₂
  exact hne (Prod.ext he₁.symm he₂.symm)

/-- Retained pairs on the row at the given anchor, before date erasure. -/
def encodedRow (k : ℕ) (a : EncodedDate k) : Finset (EncodedDate k × EncodedDate k) :=
  (rowCells a.1.val).biUnion (cellPairs k a)

theorem mem_encodedRow {k : ℕ} {a b d : EncodedDate k} :
    (b,d) ∈ encodedRow k a ↔
      a.1.val+b.1.val+d.1.val+3 ≤ bins ∧
      (a.2.2+b.2.2+d.2.2).val < weightUnits (min a.1.val (min b.1.val d.1.val)) := by
  unfold encodedRow cellPairs
  constructor
  · intro h
    obtain ⟨p,hp,hp'⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp hp'
    have hC := mem_rowCells.mp hp
    have hb := congrArg (fun p : EncodedDate k × EncodedDate k => p.1.1.val) he
    have hd := congrArg (fun p : EncodedDate k × EncodedDate k => p.2.1.val) he
    have hx := congrArg (fun p : EncodedDate k × EncodedDate k => p.1.2.2) he
    have hy := congrArg (fun p : EncodedDate k × EncodedDate k => p.2.2.2) he
    change p.1%bins=b.1.val at hb
    change p.2%bins=d.1.val at hd
    change u.1.2=b.2.2 at hx
    change u.2.2=d.2.2 at hy
    rw [Nat.mod_eq_of_lt (by omega)] at hb hd
    rw [hb,hd] at hC
    have h := (mem_filter.mp hu).2
    rw [hb,hd,hx,hy] at h
    exact ⟨hC,h⟩
  · rintro ⟨hC,hW⟩
    refine mem_biUnion.mpr ⟨(b.1.val,d.1.val),mem_rowCells.mpr hC,?_⟩
    refine Finset.mem_map.mpr ⟨(b.2,d.2),mem_filter.mpr ⟨mem_univ _,hW⟩,?_⟩
    have hb : withBin b.1.val = b.1 := Fin.ext (Nat.mod_eq_of_lt b.1.isLt)
    have hd : withBin d.1.val = d.1 := Fin.ext (Nat.mod_eq_of_lt d.1.isLt)
    exact Prod.ext (Prod.ext hb rfl) (Prod.ext hd rfl)

theorem encodedRow_symm {k : ℕ} (a b d : EncodedDate k) :
    ((b,d) ∈ encodedRow k a ↔ (a,d) ∈ encodedRow k b) ∧
      ((b,d) ∈ encodedRow k a ↔ (d,b) ∈ encodedRow k a) := by
  simp only [mem_encodedRow]
  constructor
  · rw [add_comm a.1.val b.1.val,add_comm a.2.2 b.2.2,min_left_comm a.1.val b.1.val d.1.val]
  · rw [add_right_comm a.1.val b.1.val d.1.val,add_right_comm a.2.2 b.2.2 d.2.2,min_comm b.1.val d.1.val]

private theorem row_sum_by_cell (k : ℕ) (a : EncodedDate k) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ encodedRow k a, f p.1.1.val p.2.1.val) =
      (∑ j ∈ range (133-a.1.val), ∑ h ∈ range (133-a.1.val-j),
        (weightUnits (min a.1.val (min j h)):ℝ)*f j h) * ((residueBlocks k:ℝ)^2*(weightScale:ℝ)) := by
  unfold encodedRow
  rw [sum_biUnion (cellPairs_disjoint k a)]
  have he (p : ℕ × ℕ) (hp : p ∈ rowCells a.1.val) :
      ∑ t ∈ cellPairs k a p, f t.1.1.val t.2.1.val =
        (weightUnits (min a.1.val (min p.1 p.2)):ℝ)*f p.1 p.2*
          ((residueBlocks k:ℝ)^2*(weightScale:ℝ)) := by
    have h := mem_rowCells.mp hp
    have h₁ : p.1 < bins := by omega
    have h₂ : p.2 < bins := by omega
    unfold cellPairs
    rw [sum_map]
    have hf (b : WithinBin k × WithinBin k) :
        f ((labelPair k p b).1.1.val) ((labelPair k p b).2.1.val) = f p.1 p.2 := by
      change f (p.1%bins) (p.2%bins) = _
      rw [Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]
    simp only [hf,sum_const,nsmul_eq_mul]
    rw [withinCell_card k _ (by exact min_le_left _ _)]
    push_cast
    ring
  rw [sum_congr rfl he,←sum_mul,sum_rowCells]

def gridScale (k : ℕ) : ℝ := (500:ℝ)*weightScale*residueBlocks k/k

theorem gridScale_bounds (k : ℕ) (hk : 500 ≤ k) :
    0 ≤ gridScale k ∧ gridScale k ≤ 1 ∧
      1-gridScale k ≤ (500:ℝ)*(weightScale+2)/k := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hp := blocks_fit k
  have h₁ : 500*(residueBlocks k*weightScale) ≤ k := by omega
  have h₂ : k ≤ 500*(residueBlocks k*weightScale)+500*(weightScale+2) := by
    have hK := Nat.mod_lt k (by decide : 0 < 500)
    have hK' := Nat.mod_add_div k 500
    have hR := Nat.mod_lt (k/500-1) weightScale_pos
    have hR' := Nat.mod_add_div (k/500-1) weightScale
    norm_num [residueBlocks,weightScale] at hp hR hR' ⊢
    omega
  have h₁' : (500:ℝ)*((residueBlocks k:ℝ)*weightScale) ≤ k := by exact_mod_cast h₁
  have h₂' : (k:ℝ) ≤ 500*((residueBlocks k:ℝ)*weightScale)+500*((weightScale:ℝ)+2) := by exact_mod_cast h₂
  unfold gridScale
  refine ⟨by positivity,(div_le_one hk').mpr (by linarith only [h₁']),?_⟩
  rw [← div_self hk'.ne',← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [h₂']) hk'.le

theorem gridScale_tendsto : Tendsto gridScale atTop (𝓝 1) := by
  have hp : Tendsto (fun k : ℕ => 1-gridScale k) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k : ℕ => (500:ℝ)*(weightScale+2)/k) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 500] with k hk
      exact sub_nonneg.mpr (gridScale_bounds k hk).2.1
    · filter_upwards [eventually_ge_atTop 500] with k hk
      exact (gridScale_bounds k hk).2.2
    · simpa only [mul_one_div,mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        ((500:ℝ)*(weightScale+2))
  simpa only [sub_zero,sub_sub_cancel] using hp.const_sub (1:ℝ)

def encodedWeight {k : ℕ} (a b d : EncodedDate k) : ℝ :=
  (kernelUnits a.1.val b.1.val d.1.val:ℝ)/(expScale:ℝ)^2

theorem encodedRow_weight (k : ℕ) (a : EncodedDate k) :
    (∑ p ∈ encodedRow k a, encodedWeight a p.1 p.2)/(k:ℝ)^2 =
      (gridScale k)^2*(weightedSection a.1.val:ℝ) := by
  have hm : (weightScale:ℝ) ≠ 0 := by exact_mod_cast weightScale_pos.ne'
  have he := scale_pos.ne'
  unfold encodedWeight
  rw [row_sum_by_cell k a (fun j h => (kernelUnits a.1.val j h:ℝ)/(expScale:ℝ)^2)]
  unfold gridScale weightedSection
  push_cast
  rw [sectionUnits_eq]
  push_cast
  have hscale : (∑ j ∈ range (133-a.1.val), ∑ h ∈ range (133-a.1.val-j),
      (weightUnits (min a.1.val (min j h)):ℝ)*((kernelUnits a.1.val j h:ℝ)/(expScale:ℝ)^2)) =
      (∑ j ∈ range (133-a.1.val), ∑ h ∈ range (133-a.1.val-j),
      (weightUnits (min a.1.val (min j h)):ℝ)*(kernelUnits a.1.val j h:ℝ))/(expScale:ℝ)^2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    rw [sum_div]
    apply sum_congr rfl
    intro h _
    rw [mul_div_assoc]
  rw [hscale]
  have algebra (M X B m e : ℝ) (hm : m ≠ 0) (he : e ≠ 0) :
      (M/e^2*(B^2*m))/X^2 = (500*m*B/X)^2*(M/(m*e^2*250000)) := by
    by_cases hX : X=0
    · simp [hX]
    · field_simp [hm,he,hX]
      ring
  exact algebra _ _ _ _ _ hm he

theorem encodedRow_area (k : ℕ) (a : EncodedDate k) :
    ((encodedRow k a).card:ℝ)/(k:ℝ)^2 =
      (gridScale k)^2*sectionArea a.1.val := by
  have hm : (weightScale:ℝ) ≠ 0 := by exact_mod_cast weightScale_pos.ne'
  rw [card_eq_sum_ones]
  push_cast
  rw [row_sum_by_cell (f := fun _ _ => 1)]
  unfold gridScale sectionArea
  simp_rw [mul_one,←sum_div]
  field_simp [hm]

theorem encodedRow_horizon {k : ℕ} {a b d : EncodedDate k} (hk : 500 ≤ k)
    (h : (b,d) ∈ encodedRow k a) :
    encodedWeight a b d ≤ kernel
      (((decodeDate hk a).val:ℝ)/k) (((decodeDate hk b).val:ℝ)/k) (((decodeDate hk d).val:ℝ)/k) := by
  have hn := (mem_encodedRow.mp h).1
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hu (a : EncodedDate k) : ((decodeDate hk a).val:ℝ)/k ≤ ((a.1.val:ℝ)+1)/500 :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk'.le).trans (decodeDate_upper hk a)
  exact cell_kernel_lower hn (hu a) (hu b) (hu d) (cell_kernel_pos hn)

private def tuple {α : Type} (a : α) (p : α × α) : Fin 3 → α := ![a,p.1,p.2]

private def tupleEquiv (α : Type) : (Fin 3 → α) ≃ α × (α × α) :=
  { toFun := fun f => (f 0,(f 1,f 2))
    invFun := fun p => tuple p.1 p.2
    left_inv := by intro f; funext i; fin_cases i <;> rfl
    right_inv := by intro p; rfl }

def encodedTriples (k : ℕ) : Finset (Fin 3 → EncodedDate k) :=
  univ.filter fun p => (p 1,p 2) ∈ encodedRow k (p 0)

private theorem mem_encodedTriples {k : ℕ} {p : Fin 3 → EncodedDate k} :
    p ∈ encodedTriples k ↔ (p 1,p 2) ∈ encodedRow k (p 0) :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

def tripleWeight {k : ℕ} (p : Fin 3 → EncodedDate k) : ℝ := encodedWeight (p 0) (p 1) (p 2)

private theorem tripleWeight_nonneg {k : ℕ} (p : Fin 3 → EncodedDate k) : 0 ≤ tripleWeight p := by
  unfold tripleWeight encodedWeight
  positivity

private def swapped {α : Type} (j : Fin 3) : (Fin 3 → α) ≃ (Fin 3 → α) :=
  { toFun := fun p => p ∘ Equiv.swap 0 j
    invFun := fun p => p ∘ Equiv.swap 0 j
    left_inv := by intro p; funext i; simp [Function.comp_def]
    right_inv := by intro p; funext i; simp [Function.comp_def] }

private theorem swapped_value {α : Type} (p : Fin 3 → α) (j : Fin 3) :
    (swapped j p) 0 = p j := by simp [swapped]

private theorem swapped_mem {k : ℕ} (p : Fin 3 → EncodedDate k) (j : Fin 3) :
    swapped j p ∈ encodedTriples k ↔ p ∈ encodedTriples k := by
  simp only [mem_encodedTriples]
  fin_cases j
  · simp [swapped]
  · change ((p 0,p 2) ∈ encodedRow k (p 1)) ↔ _
    exact (encodedRow_symm (p 0) (p 1) (p 2)).1.symm
  · change ((p 1,p 0) ∈ encodedRow k (p 2)) ↔ _
    rw [(encodedRow_symm (p 2) (p 1) (p 0)).2]
    rw [← (encodedRow_symm (p 0) (p 2) (p 1)).1]
    exact (encodedRow_symm (p 0) (p 1) (p 2)).2.symm

private theorem swapped_weight {k : ℕ} (p : Fin 3 → EncodedDate k) (j : Fin 3) :
    tripleWeight (swapped j p) = tripleWeight p := by
  unfold tripleWeight encodedWeight
  fin_cases j
  · rfl
  · change (kernelUnits (p 1).1.val (p 0).1.val (p 2).1.val:ℝ)/(expScale:ℝ)^2 = _
    unfold kernelUnits
    rw [add_comm (gridUnits ((p 1).1.val+1)) (gridUnits ((p 0).1.val+1))]
  · change (kernelUnits (p 2).1.val (p 1).1.val (p 0).1.val:ℝ)/(expScale:ℝ)^2 = _
    unfold kernelUnits
    rw [add_right_comm (gridUnits ((p 2).1.val+1)) (gridUnits ((p 1).1.val+1)),
      add_comm (gridUnits ((p 2).1.val+1)) (gridUnits ((p 0).1.val+1)),
      add_right_comm (gridUnits ((p 0).1.val+1)) (gridUnits ((p 2).1.val+1))]

private theorem sum_triple_filter {k : ℕ} (D : EncodedDate k → Prop)
    [DecidablePred D] :
    (∑ p ∈ (encodedTriples k).filter (fun p => D (p 0)), tripleWeight p) =
      ∑ a ∈ univ.filter D, ∑ p ∈ encodedRow k a, encodedWeight a p.1 p.2 := by
  let e := tupleEquiv (EncodedDate k)
  have hL : (∑ p ∈ (encodedTriples k).filter (fun p => D (p 0)), tripleWeight p) =
      ∑ p : Fin 3 → EncodedDate k, if p ∈ encodedTriples k ∧ D (p 0) then tripleWeight p else 0 := by
    rw [←sum_filter]
    congr 1
    ext p
    simp
  have h := Fintype.sum_equiv e
    (fun p => if p ∈ encodedTriples k ∧ D (p 0) then tripleWeight p else 0)
    (fun a => if a.2 ∈ encodedRow k a.1 ∧ D a.1 then encodedWeight a.1 a.2.1 a.2.2 else 0)
    (fun p => by simp [e,tupleEquiv,mem_encodedTriples,tripleWeight])
  rw [hL,h,Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : D a
  · simp only [ha,and_true,if_true]
    rw [←sum_filter,filter_mem_eq_of_subset (subset_univ _)]
  · simp only [ha,and_false,if_false,sum_const_zero]

theorem encodedTriple_weight (k : ℕ) (hk : 500 ≤ k) :
    (∑ p ∈ encodedTriples k, tripleWeight p)/(k:ℝ)^3 = (gridScale k)^3*(weightedTotal:ℝ) := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hh := sum_triple_filter (k := k) (fun _ => True)
  simp only [filter_true_of_mem,implies_true] at hh
  rw [hh]
  have hrow (a : EncodedDate k) :
      ∑ p ∈ encodedRow k a, encodedWeight a p.1 p.2 =
        (gridScale k)^2*(weightedSection a.1.val:ℝ)*(k:ℝ)^2 :=
    (div_eq_iff (pow_ne_zero _ hk')).mp (encodedRow_weight k a)
  simp_rw [hrow,←sum_mul,←mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_sum]
  have hs : (∑ i : Fin bins, (weightedSection i.val:ℝ)) = 500*(weightedTotal:ℝ) := by
    have h := congrArg (fun n : ℚ => (n:ℝ)) weighted_total_eq_section_sum
    push_cast at h
    rw [Fin.sum_univ_eq_sum_range (fun i => (weightedSection i:ℝ))]
    linarith only [h]
  rw [hs]
  unfold gridScale
  push_cast
  field_simp

private theorem weighted_cap_nonneg : 0 ≤ (weightedSectionCap:ℝ) := by
  apply (Rat.cast_nonneg (K := ℝ)).mpr
  unfold weightedSectionCap
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem row_cap (k : ℕ) (hk : 500 ≤ k) (a : EncodedDate k) :
    (∑ p ∈ encodedRow k a, encodedWeight a p.1 p.2)/(k:ℝ)^2 ≤ (weightedSectionCap:ℝ) := by
  rw [encodedRow_weight]
  have hSec : (0:ℝ) ≤ weightedSection a.1.val := by unfold weightedSection; push_cast; positivity
  have hSc := gridScale_bounds k hk
  have hCap : (weightedSection a.1.val:ℝ) ≤ weightedSectionCap := by
    apply (Rat.cast_le (K := ℝ)).mpr
    unfold weightedSection weightedSectionCap
    exact div_le_div_of_nonneg_right (by exact_mod_cast section_le_cap a.1.isLt) (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left hSec (pow_le_one₀ hSc.1 hSc.2.1)).trans hCap

def decodedTuple {k : ℕ} (hk : 500 ≤ k) : (Fin 3 → EncodedDate k) ↪ (Fin 3 → Fin k) where
  toFun := fun p j => decodeDate hk (p j)
  inj' := fun _ _ h => funext fun j => decodeDate_injective hk (congrFun h j)

def selectTriples {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) : Finset (Fin 3 → Fin k) :=
  ((encodedTriples k).filter (fun p => ∀ j, decodedTuple hk p j ∉ D)).map (decodedTuple hk)

theorem selected_clean {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) {p : Fin 3 → Fin k}
    (hp : p ∈ selectTriples hk D) (j : Fin 3) : p j ∉ D := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hp
  exact (mem_filter.mp ht).2 j

theorem selected_horizon {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) {p : Fin 3 → Fin k}
    (hp : p ∈ selectTriples hk D) (j : Fin 3) : 100*((p j).val+1) ≤ 27*k := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hp
  exact decodeDate_in_horizon hk (t j)

theorem selected_swap {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) (p : Fin 3 → Fin k) (j : Fin 3) :
    p ∈ selectTriples hk D ↔ swapped j p ∈ selectTriples hk D := by
  have move (q : Fin 3 → Fin k) (h : q ∈ selectTriples hk D) : swapped j q ∈ selectTriples hk D := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp h
    refine Finset.mem_map.mpr ⟨swapped j t,mem_filter.mpr ⟨(swapped_mem t j).2 (mem_filter.mp ht).1,?_⟩,rfl⟩
    exact fun l => (mem_filter.mp ht).2 (Equiv.swap 0 j l)
  exact ⟨move p,fun h => (by simpa [swapped,Function.comp_def] using move _ h)⟩

def retainedEncoded {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) : Finset (Fin 3 → EncodedDate k) :=
  (encodedTriples k).filter (fun p => ∀ j, decodedTuple hk p j ∉ D)

private theorem erasure_one_axis {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) (j : Fin 3) :
    ∑ p ∈ (encodedTriples k).filter (fun p => decodedTuple hk p j ∈ D), tripleWeight p ≤
      (D.card:ℝ)*(k:ℝ)^2*(weightedSectionCap:ℝ) := by
  let aBad (a : EncodedDate k) : Prop := decodeDate hk a ∈ D
  have hswap : (∑ p ∈ (encodedTriples k).filter (fun p => decodedTuple hk p j ∈ D), tripleWeight p) =
      ∑ p ∈ (encodedTriples k).filter (fun p => aBad (p 0)), tripleWeight p := by
    apply Finset.sum_equiv (swapped j)
    · intro p
      simp only [mem_filter,swapped_mem,swapped_value]
      rfl
    · intro p _
      exact (swapped_weight p j).symm
  rw [hswap,sum_triple_filter aBad]
  let Q := (univ : Finset (EncodedDate k)).filter aBad
  have hQ : Q.card ≤ D.card := by
    rw [← card_map (dateEmbedding hk)]
    apply card_le_card
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    exact (mem_filter.mp ha).2
  have hkq : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hcap := weighted_cap_nonneg
  calc
    _ ≤ ∑ _a ∈ Q, (k:ℝ)^2*(weightedSectionCap:ℝ) := by
      apply sum_le_sum
      intro a _
      have h := (div_le_iff₀ (sq_pos_of_pos hkq)).mp (row_cap k hk a)
      simpa only [mul_comm] using h
    _ = (Q.card:ℝ)*((k:ℝ)^2*(weightedSectionCap:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (mul_nonneg (sq_nonneg _) hcap)

theorem retained_weight_lower {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) :
    (gridScale k)^3*(weightedTotal:ℝ)-3*((D.card:ℝ)/k)*(weightedSectionCap:ℝ) ≤
      (∑ p ∈ retainedEncoded hk D, tripleWeight p)/(k:ℝ)^3 := by
  classical
  let F := encodedTriples k
  let F' := retainedEncoded hk D
  let bad (p : Fin 3 → EncodedDate k) (j : Fin 3) := decodedTuple hk p j ∈ D
  have hsub : F' ⊆ F := filter_subset _ _
  have he : (∑ p ∈ F, tripleWeight p)-(∑ p ∈ F', tripleWeight p) =
      ∑ p ∈ F, if ∀ j, ¬bad p j then 0 else tripleWeight p := by
    have hi (p : Fin 3 → EncodedDate k) : (if ∀ j, ¬bad p j then 0 else tripleWeight p) =
      (if ¬∀ j, ¬bad p j then tripleWeight p else 0) := by split_ifs <;> simp_all
    simp_rw [hi]
    rw [←sum_sdiff_eq_sub hsub]
    rw [←sum_filter]
    congr 1
    ext p
    simp only [mem_filter,Finset.mem_sdiff,F',retainedEncoded,F,bad]
    tauto
  have hpt (p : Fin 3 → EncodedDate k) :
      (if ∀ j, ¬bad p j then 0 else tripleWeight p) ≤
        ∑ j : Fin 3, if bad p j then tripleWeight p else 0 := by
    by_cases hp : ∀ j, ¬bad p j
    · rw [if_pos hp]
      exact sum_nonneg (fun i _ => by split_ifs <;> simp [tripleWeight_nonneg])
    · rw [if_neg hp]
      push Not at hp
      obtain ⟨j,hj⟩ := hp
      have hsum := single_le_sum (f := fun j : Fin 3 => if bad p j then tripleWeight p else 0)
        (fun i _ => by split_ifs <;> simp [tripleWeight_nonneg]) (mem_univ j)
      simpa only [if_pos hj] using hsum
  have hlost : (∑ p ∈ F, tripleWeight p)-(∑ p ∈ F', tripleWeight p) ≤
      3*((D.card:ℝ)*(k:ℝ)^2*(weightedSectionCap:ℝ)) := by
    rw [he]
    calc
      _ ≤ ∑ p ∈ F, ∑ j : Fin 3, if bad p j then tripleWeight p else 0 :=
        sum_le_sum fun p _ => hpt p
      _ = ∑ j : Fin 3, ∑ p ∈ F.filter (fun p => bad p j), tripleWeight p := by
        rw [sum_comm]
        simp_rw [sum_filter]
      _ ≤ ∑ _j : Fin 3, (D.card:ℝ)*(k:ℝ)^2*(weightedSectionCap:ℝ) :=
        sum_le_sum fun j _ => erasure_one_axis hk D j
      _ = _ := by simp
  have hkq : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have heq : 3*((D.card:ℝ)*(k:ℝ)^2*(weightedSectionCap:ℝ))/(k:ℝ)^3 =
      3*((D.card:ℝ)/k)*(weightedSectionCap:ℝ) := by field_simp
  have h := div_le_div_of_nonneg_right hlost (pow_nonneg hkq.le 3)
  rw [sub_div,encodedTriple_weight k hk,heq] at h
  exact sub_le_comm.mp h

def selectorSection {k : ℕ} (F : Finset (Fin 3 → Fin k)) (j l r : Fin 3) (i : Fin k) : Finset (Fin k × Fin k) :=
  (F.filter (fun p => p j=i)).image (fun p => (p l,p r))

theorem section_clean {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) (j l r : Fin 3) (i : Fin k)
    {p : Fin k × Fin k} (hp : p ∈ selectorSection (selectTriples hk D) j l r i) :
    i ∉ D ∧ p.1 ∉ D ∧ p.2 ∉ D := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  exact ⟨he ▸ selected_clean hk D ht j,selected_clean hk D ht l,selected_clean hk D ht r⟩

theorem section_horizon {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) (j l r : Fin 3) (i : Fin k)
    {p : Fin k × Fin k} (hp : p ∈ selectorSection (selectTriples hk D) j l r i) :
    100*(i.val+1) ≤ 27*k ∧ 100*(p.1.val+1) ≤ 27*k ∧ 100*(p.2.val+1) ≤ 27*k := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  exact ⟨he ▸ selected_horizon hk D ht j, selected_horizon hk D ht l, selected_horizon hk D ht r⟩

private theorem arbitrary_row {k : ℕ} {p : Fin 3 → EncodedDate k} (hp : p ∈ encodedTriples k)
    {j l s : Fin 3} (hjl : j≠l) (hjs : j≠s) (hls : l≠s) :
    (p l,p s) ∈ encodedRow k (p j) := by
  have h₀₁₂ := mem_encodedTriples.mp hp
  have h₀₂₁ := (encodedRow_symm (p 0) (p 1) (p 2)).2.mp h₀₁₂
  have h₁₀₂ := (encodedRow_symm (p 0) (p 1) (p 2)).1.mp h₀₁₂
  have h₁₂₀ := (encodedRow_symm (p 1) (p 0) (p 2)).2.mp h₁₀₂
  have h₂₀₁ := (encodedRow_symm (p 0) (p 2) (p 1)).1.mp h₀₂₁
  have h₂₁₀ := (encodedRow_symm (p 2) (p 0) (p 1)).2.mp h₂₀₁
  fin_cases j <;> fin_cases l <;> fin_cases s <;> try contradiction
  all_goals first | exact h₀₁₂ | exact h₀₂₁ | exact h₁₀₂ | exact h₁₂₀ | exact h₂₀₁ | exact h₂₁₀

theorem section_area_le {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k))
    {j l s : Fin 3} (hjl : j≠l) (hjs : j≠s) (hls : l≠s) (i : Fin k) :
    ((selectorSection (selectTriples hk D) j l s i).card:ℝ)/(k:ℝ)^2 ≤
      (1+c/(2*r))*(1-exp (-((i.val:ℝ)/k)))/correction := by
  classical
  let A := selectorSection (selectTriples hk D) j l s i
  by_cases h : ∃ a : EncodedDate k, decodeDate hk a=i
  · obtain ⟨a,ha⟩ := h
    let e := (dateEmbedding hk).prodMap (dateEmbedding hk)
    have hsub : A ⊆ (encodedRow k a).map e := by
      intro p hp
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
      have hv' := (mem_filter.mp hv).1
      have hsame : v j=a := decodeDate_injective hk (he.trans ha.symm)
      refine Finset.mem_map.mpr ⟨(v l,v s),?_,rfl⟩
      rw [←hsame]
      exact arbitrary_row hv' hjl hjs hls
    have hcard := card_le_card hsub
    rw [card_map] at hcard
    have hdate := decodeDate_lower hk a
    rw [ha] at hdate
    have hcap := section_area_cap a.1.isLt hdate
    have ha₀ : 0 ≤ sectionArea a.1.val := by unfold sectionArea; positivity
    change (A.card:ℝ)/(k:ℝ)^2 ≤ _
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)).trans <|
      (encodedRow_area k a).le.trans <|
        (mul_le_of_le_one_left ha₀ (pow_le_one₀ (gridScale_bounds k hk).1
          (gridScale_bounds k hk).2.1)).trans hcap
  · have hempty : A=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨u,hu,_⟩ := mem_image.mp hp
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hu
      exact h ⟨v j,he⟩
    change (A.card:ℝ)/(k:ℝ)^2 ≤ _
    rw [hempty]
    simp only [card_empty,Nat.cast_zero,zero_div]
    have hc : 0 ≤ c := by unfold c; linarith [r_coarse.2]
    have hr : 0 < r := by unfold r; positivity
    have he : 0 ≤ 1-exp (-((i.val:ℝ)/k)) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact div_nonneg (mul_nonneg (by positivity) he) (exp_pos _).le

theorem retained_kernel_lower {k : ℕ} (hk : 500 ≤ k) (D : Finset (Fin k)) :
    (gridScale k)^3*(weightedTotal:ℝ)-3*((D.card:ℝ)/k)*(weightedSectionCap:ℝ) ≤
      (∑ p ∈ selectTriples hk D,
        kernel (((p 0).val:ℝ)/k) (((p 1).val:ℝ)/k) (((p 2).val:ℝ)/k))/(k:ℝ)^3 := by
  apply (retained_weight_lower hk D).trans
  unfold selectTriples
  rw [sum_map]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  apply sum_le_sum
  intro p hp
  exact encodedRow_horizon hk (mem_encodedTriples.mp (mem_filter.mp hp).1)

theorem eventual_selector_gain :
    ∀ᶠ k in atTop, ∀ (hk : 500 ≤ k) (D : Finset (Fin k)), (D.card:ℝ)/k ≤ 2/500 →
      beta < r^3*((∑ p ∈ selectTriples hk D,
        kernel (((p 0).val:ℝ)/k) (((p 1).val:ℝ)/k) (((p 2).val:ℝ)/k))/(k:ℝ)^3) := by
  have hCap := weighted_cap_nonneg
  have hr : 0 ≤ r^3 := by unfold r; positivity
  have hg : beta < r^3*((weightedTotal:ℝ)-3*(2/500)*(weightedSectionCap:ℝ)) :=
    selector_gain_after_erasure (x := 2/500) le_rfl le_rfl le_rfl
  have ht : Tendsto (fun k => r^3*((gridScale k)^3*(weightedTotal:ℝ)-3*(2/500)*(weightedSectionCap:ℝ)))
      atTop (𝓝 (r^3*((weightedTotal:ℝ)-3*(2/500)*(weightedSectionCap:ℝ)))) := by
    simpa only [one_pow,one_mul] using
      ((((gridScale_tendsto.pow 3).mul_const (weightedTotal:ℝ)).sub_const
        (3*(2/500)*(weightedSectionCap:ℝ))).const_mul (r^3))
  filter_upwards [ht.eventually_const_lt hg] with k h hk D hD
  apply h.trans_le
  apply mul_le_mul_of_nonneg_left _ hr
  have hdel : 3*((D.card:ℝ)/k)*(weightedSectionCap:ℝ) ≤ 3*(2/500)*(weightedSectionCap:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) hCap
  exact (sub_le_sub_left hdel _).trans (retained_kernel_lower hk D)

theorem selectorSection_card {k : ℕ} (F : Finset (Fin 3 → Fin k)) (j l s : Fin 3)
    (hjl : j≠l) (hjs : j≠s) (hls : l≠s) (i : Fin k) :
    (selectorSection F j l s i).card = (F.filter (fun p => p j=i)).card := by
  classical
  unfold selectorSection
  apply card_image_of_injOn
  intro p hp t ht he
  have h := (by decide : ∀ j l s : Fin 3, j≠l → j≠s → l≠s → ∀ a, a=j ∨ a=l ∨ a=s) j l s hjl hjs hls
  funext a
  rcases h a with rfl | rfl | rfl
  · exact (mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem sum_selector_sections {k : ℕ} (F : Finset (Fin 3 → Fin k)) (j l s : Fin 3)
    (hjl : j≠l) (hjs : j≠s) (hls : l≠s) (f : Fin k → ℚ) :
    (∑ i, ((selectorSection F j l s i).card:ℚ)*f i) = ∑ p ∈ F, f (p j) := by
  classical
  have he (i : Fin k) : ((selectorSection F j l s i).card:ℚ)*f i = ∑ _p ∈ F.filter (fun p => p j=i), f i := by
    rw [selectorSection_card F j l s hjl hjs hls,Finset.sum_const,nsmul_eq_mul]
  simp_rw [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp [eq_comm]

end
end SubadditiveProphet.Budgets.ThreeSelector
