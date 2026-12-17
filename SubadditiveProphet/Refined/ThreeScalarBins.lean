import SubadditiveProphet.Refined.ThreeScalarReplay
import SubadditiveProphet.Refined.ThreeDyadicExpSound
import SubadditiveProphet.Constants

namespace SubadditiveProphet.Refined.ThreeScalarReplay
open ThreeDyadic

private abbrev R (x : ℤ) : ℝ := (value x:ℚ)

private theorem R_add (a b : ℤ) : R (a+b)=R a+R b := by unfold R value; push_cast; ring
private theorem R_sub (a b : ℤ) : R (a-b)=R a-R b := by unfold R value; push_cast; ring
private theorem R_scale (a : ℤ) (n : ℤ) : R (n*a)=(n:ℝ)*R a := by
  unfold R value
  push_cast
  ring
private theorem R_unit : R unit=1 := by norm_num [R,value,unit]
private theorem R_mul_lower (a b : ℤ) : R (mul a b) ≤ R a*R b := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (value_mul_le a b)
  simpa only [Rat.cast_mul] using h
private theorem R_mul_upper (a b : ℤ) : R a*R b ≤ R (up a b) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (mul_le_value_up a b)
  simpa only [Rat.cast_mul] using h
private theorem R_div_upper (a b : ℤ) (hb : 0 < b) : R a/R b ≤ R (divHi a b) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (div_le_value_divHi a b hb)
  simpa only [Rat.cast_div] using h

private theorem r_bounds : R ThreeDyadic.r ≤ SubadditiveProphet.r ∧ SubadditiveProphet.r ≤ R rhi := by
  have h : value (-unit) = -1 := by norm_num [value,unit]
  simpa only [ThreeDyadic.r,rhi,h,Rat.cast_neg,Rat.cast_one,SubadditiveProphet.r] using
    exponential_sound (-unit) (by rw [h]; norm_num)

private theorem r_lower_nonneg : 0 ≤ R ThreeDyadic.r := by
  have h : 0 ≤ value ThreeDyadic.r := by decide +kernel
  exact Rat.cast_nonneg.mpr h

private theorem rhi_lt_one : rhi < unit := by decide +kernel

private theorem R_nDiv (n : ℕ) (hn : 0 < n) (hdvd : (n:ℤ) ∣ unit) :
    R (unit/n) = (1:ℝ)/n := by
  have h := Int.ediv_mul_cancel hdvd
  have hQ : ((unit/n:ℤ):ℚ)*(n:ℚ)=(unit:ℚ) := by exact_mod_cast h
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : (unit:ℚ) ≠ 0 := by norm_num [unit]
  have hQR : ((unit/n:ℤ):ℚ)/(unit:ℚ)=1/n := by
    field_simp [hn',hu]
    exact hQ
  simpa [R,value] using congrArg (fun x : ℚ => (x:ℝ)) hQR

/-- The bounds used in a single time bin, in real units. `V` is the
early multiplier or one, `a` is the basic one-rival mass, and `b=V*a`. -/
structure BinEnclosure (bin : Bin) (V a b : ℝ) : Prop where
  hNonneg : 0 ≤ R bin.h
  RbNonneg : 0 ≤ R bin.Rb
  hLo : R bin.h ≤ b*(2-b)
  X0Lo : R bin.X0lo ≤ SubadditiveProphet.r^2*b*(2-b)
  YHi : V*SubadditiveProphet.r^2*(b*(1-b)+a*(2-SubadditiveProphet.r)) ≤ R bin.Y
  deltaHi : V*SubadditiveProphet.r^2*a*(1-SubadditiveProphet.r+(V-1)*(1-b)) ≤ R bin.delta
  lossHi : (SubadditiveProphet.r/(1-SubadditiveProphet.r)) *
    (V*SubadditiveProphet.r^2*a*(1-SubadditiveProphet.r+(V-1)*(1-b))) ≤ R bin.loss
  sharpHi : SubadditiveProphet.r*(V*SubadditiveProphet.r^2*a) ≤ R bin.sharp
  slopeLo : R bin.slope ≤ V*SubadditiveProphet.r^2*a
  roomLo : R bin.room ≤ V*SubadditiveProphet.r^2*a*(2*V-V*b-(2-SubadditiveProphet.r))
  RbLo : R bin.Rb ≤ V*SubadditiveProphet.r^2

theorem makeBin_sound {n i : ℕ} (hi : i<n) (hdvd : (n:ℤ) ∣ unit)
    (s : ℝ) (hLeft : (i:ℝ)/n ≤ s) (hRight : s ≤ (i+1:ℝ)/n)
    (hExpLower : 0 ≤ exponential (-((i+1:ℕ):ℤ)*(unit/n)) false)
    (hBhalf : R (up (up rhi (exponential (-(i:ℤ)*(unit/n)) true))
      (if 16*i < 5*n then unit+window else unit)) ≤ 1/2)
    (hRoom : 0 ≤ 2*(if 16*i < 5*n then (21/16:ℝ) else 1) -
      (if 16*i < 5*n then (21/16:ℝ) else 1)*
        R (up (up rhi (exponential (-(i:ℤ)*(unit/n)) true))
          (if 16*i < 5*n then unit+window else unit)) -
      (2-R ThreeDyadic.r)) :
    let V : ℝ := if 16*i < 5*n then 21/16 else 1
    let a := SubadditiveProphet.r*Real.exp (-s)
    BinEnclosure (makeBin n i) V a (V*a) := by
  dsimp only
  let V : ℝ := if 16*i < 5*n then 21/16 else 1
  let a := SubadditiveProphet.r*Real.exp (-s)
  let b := V*a
  let v : ℤ := if 16*i < 5*n then unit+window else unit
  let ai := mul ThreeDyadic.r (exponential (-((i+1:ℕ):ℤ)*(unit/n)) false)
  let ah := up rhi (exponential (-(i:ℤ)*(unit/n)) true)
  let bi := mul ai v
  let bh := up ah v
  let rb := mul r2 v
  let rbh := up r2hi v
  let H := mul bi (2*unit-bi)
  have hn := Nat.zero_lt_of_lt hi
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hR : 0 ≤ SubadditiveProphet.r := (Real.exp_pos _).le
  have hRhi : 0 ≤ R rhi := hR.trans r_bounds.2
  have hv : R v=V := by
    dsimp [v,V]
    split_ifs
    · norm_num [R,value,window,unit]
    · exact R_unit
  have hV : 1 ≤ V := by unfold V; split_ifs <;> norm_num
  have hV₀ : 0 ≤ V := by linarith only [hV]
  have hV₁ : 0 ≤ V-1 := sub_nonneg.mpr hV
  have hcR : SubadditiveProphet.r < 1 := Real.exp_lt_one_iff.mpr (by norm_num [SubadditiveProphet.r])
  have hrhi1 : R rhi < 1 := by
    rw [← R_unit]
    exact Rat.cast_lt.mpr (div_lt_div_of_pos_right (by exact_mod_cast rhi_lt_one) (by norm_num [unit]))
  have hrlo₁ : R ThreeDyadic.r ≤ 1 := r_bounds.1.trans hcR.le
  have hExp Ridx (p : ℕ) (hp : p≤n) (he : Ridx = -(p:ℤ)*(unit/n)) :
      R (exponential Ridx false) ≤ Real.exp (-(p:ℝ)/n) ∧
      Real.exp (-(p:ℝ)/n) ≤ R (exponential Ridx true) := by
    have hArg : R Ridx = -(p:ℝ)/n := by
      rw [he]
      have hx := R_nDiv n hn hdvd
      unfold R value at hx ⊢
      push_cast at hx ⊢
      rw [mul_div_assoc, hx, mul_one_div]
    have hbound : |value Ridx|≤3 := by
      have h : |R Ridx|≤3 := by
        rw [hArg,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hn'.le),neg_div,neg_neg]
        exact ((div_le_one hn').mpr (by exact_mod_cast hp)).trans (by norm_num)
      exact_mod_cast h
    simpa only [hArg] using exponential_sound Ridx hbound
  have hL := (hExp (-(i:ℤ)*(unit/n)) i hi.le rfl).2
  have hU := (hExp (-((i+1:ℕ):ℤ)*(unit/n)) (i+1) hi rfl).1
  have hxlo := hU.trans (Real.exp_le_exp.mpr (by simpa only [neg_div,Nat.cast_add,Nat.cast_one] using neg_le_neg hRight))
  have hxhi := (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hLeft)).trans hL
  have ha₀ : 0 ≤ a := mul_nonneg hR (Real.exp_pos _).le
  have hai₀ : 0 ≤ R ai := by
    have h : 0 ≤ ai := Int.ediv_nonneg (Int.mul_nonneg (by decide +kernel) hExpLower) (by norm_num [unit])
    exact Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast h) (by norm_num [unit]))
  have hal : R ai ≤ a := (R_mul_lower _ _).trans
    (mul_le_mul r_bounds.1 hxlo (by exact_mod_cast (show 0 ≤ value (exponential (-((i+1:ℕ):ℤ)*(unit/n)) false)
      from div_nonneg (by exact_mod_cast hExpLower) (by norm_num [unit]))) hR)
  have hah : a ≤ R ah := (mul_le_mul r_bounds.2 hxhi (Real.exp_pos _).le hRhi).trans (R_mul_upper _ _)
  have hbl : R bi ≤ b := by
    refine (R_mul_lower _ _).trans ?_
    rw [hv]
    exact (mul_le_mul_of_nonneg_right hal hV₀).trans_eq (mul_comm _ _)
  have hbh : b ≤ R bh := by
    apply le_trans _ (R_mul_upper _ _)
    rw [hv, mul_comm]
    exact mul_le_mul_of_nonneg_left hah hV₀
  have hBi : 0 ≤ R bi := by
    have hv0 : 0 ≤ v := by dsimp [v]; split_ifs <;> norm_num [unit,window]
    have hai : 0 ≤ ai := by
      unfold ai mul
      exact Int.ediv_nonneg (Int.mul_nonneg (by decide +kernel) hExpLower) (by norm_num [unit])
    have h : 0 ≤ bi := Int.ediv_nonneg (Int.mul_nonneg hai hv0) (by norm_num [unit])
    exact Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast h) (by norm_num [unit]))
  have hb₀ : 0 ≤ b := mul_nonneg hV₀ ha₀
  have hbhalf : R bh ≤ (1/2:ℝ) := hBhalf
  have hbh1 : b ≤ (1/2:ℝ) := hbh.trans hbhalf
  have hh : R H ≤ b*(2-b) := by
    refine (R_mul_lower _ _).trans ?_
    rw [R_sub, R_scale, R_unit]
    norm_num only [Int.cast_ofNat,mul_one]
    have h' := mul_nonneg (sub_nonneg.mpr hbl) (show 0 ≤ 2-b-R bi by linarith only [hbl,hbh1])
    nlinarith only [h']
  have hr2 : R r2 ≤ SubadditiveProphet.r^2 := (R_mul_lower _ _).trans (by
    rw [pow_two]
    exact mul_le_mul r_bounds.1 r_bounds.1 r_lower_nonneg hR)
  have hr2hi : SubadditiveProphet.r^2 ≤ R r2hi := (by
    rw [pow_two]
    exact mul_le_mul r_bounds.2 r_bounds.2 hR hRhi : _ ≤ _).trans (R_mul_upper _ _)
  have hrb : R rb ≤ V*SubadditiveProphet.r^2 := by
    refine (R_mul_lower _ _).trans ?_
    rw [hv,mul_comm]
    exact mul_le_mul_of_nonneg_left hr2 hV₀
  have hrbh : V*SubadditiveProphet.r^2 ≤ R rbh := by
    refine le_trans ?_ (R_mul_upper _ _)
    rw [hv,mul_comm]
    exact mul_le_mul_of_nonneg_right hr2hi hV₀
  have hrb₀ : 0 ≤ R rb := by
    have hrZ : 0 ≤ ThreeDyadic.r := by decide +kernel
    have r2Z : 0 ≤ r2 := Int.ediv_nonneg (Int.mul_nonneg hrZ hrZ) (by norm_num [unit])
    have hvZ : 0 ≤ v := by dsimp [v]; split_ifs <;> norm_num [unit,window]
    have h : 0 ≤ rb := Int.ediv_nonneg (Int.mul_nonneg r2Z hvZ) (by norm_num [unit])
    exact Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast h) (by norm_num [unit]))
  have hH₀ : 0 ≤ R H := by
    have hBz : 0 ≤ bi := by
      have hbi : 0 ≤ value bi := Rat.cast_nonneg.mp hBi
      unfold value at hbi
      have h := (le_div_iff₀ (show (0:ℚ)<unit by norm_num [unit])).mp hbi
      rw [zero_mul] at h
      exact_mod_cast h
    have hBz' : bi ≤ 2*unit := by
      have hu : value bi ≤ 2 := (Rat.cast_le (K := ℝ)).mp (by
        have h := hbl.trans (hbh1.trans (by norm_num : (1/2:ℝ)≤2))
        norm_num at h ⊢
        exact h)
      unfold value at hu
      have h := (div_le_iff₀ (show (0:ℚ)<unit by norm_num [unit])).mp hu
      exact_mod_cast h
    have hZ : 0 ≤ H := Int.ediv_nonneg (Int.mul_nonneg hBz (sub_nonneg.mpr hBz')) (by norm_num [unit])
    exact Rat.cast_nonneg.mpr (div_nonneg (by exact_mod_cast hZ) (by norm_num [unit]))
  have hX0 : R (mul r2 H) ≤ SubadditiveProphet.r^2*b*(2-b) := by
    have h := mul_le_mul hr2 hh hH₀ (sq_nonneg SubadditiveProphet.r)
    exact (R_mul_lower _ _).trans (by simpa only [mul_assoc] using h)
  have hY1 : b*(1-b) ≤ R (up bh (unit-bh)) := by
    have h' := mul_nonneg (sub_nonneg.mpr hbh) (show 0 ≤ 1-b-R bh by linarith only [hbhalf,hbh])
    refine le_trans ?_ (R_mul_upper _ _)
    rw [R_sub,R_unit]
    nlinarith only [h']
  have hY2 : a*(2-SubadditiveProphet.r) ≤ R (up ah (2*unit-ThreeDyadic.r)) := by
    refine le_trans ?_ (R_mul_upper _ _)
    rw [R_sub,R_scale,R_unit]
    norm_num
    exact mul_le_mul hah (sub_le_sub_left r_bounds.1 _) (by linarith only [hcR]) (ha₀.trans hah)
  have hY : V*SubadditiveProphet.r^2*(b*(1-b)+a*(2-SubadditiveProphet.r)) ≤
      R (up rbh (up bh (unit-bh)+up ah (2*unit-ThreeDyadic.r))) := by
    refine le_trans ?_ (R_mul_upper _ _)
    rw [R_add]
    apply mul_le_mul hrbh (add_le_add hY1 hY2)
    · exact add_nonneg (mul_nonneg hb₀ (by linarith only [hbh1]))
        (mul_nonneg ha₀ (by linarith only [hcR]))
    · exact (mul_nonneg hV₀ (sq_nonneg _)).trans hrbh
  have hd0 : 0 ≤ 1-SubadditiveProphet.r+(V-1)*(1-b) :=
    add_nonneg (sub_nonneg.mpr hcR.le) (mul_nonneg hV₁ (by linarith only [hbh1]))
  have hd1 : (V-1)*(1-b) ≤ R (up (v-unit) (unit-bi)) := by
    refine le_trans ?_ (R_mul_upper _ _)
    rw [R_sub,R_sub,R_unit,hv]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hbl 1) hV₁
  have hd2 : a*(1-SubadditiveProphet.r+(V-1)*(1-b)) ≤
      R (up ah (unit-ThreeDyadic.r+up (v-unit) (unit-bi))) := by
    refine le_trans ?_ (R_mul_upper _ _)
    rw [R_add,R_sub,R_unit]
    exact mul_le_mul hah (add_le_add (sub_le_sub_left r_bounds.1 _) hd1) hd0 (ha₀.trans hah)
  let Δ := up rbh (up ah (unit-ThreeDyadic.r+up (v-unit) (unit-bi)))
  have hΔ : V*SubadditiveProphet.r^2*a*(1-SubadditiveProphet.r+(V-1)*(1-b)) ≤ R Δ := by
    unfold Δ
    refine le_trans ?_ (R_mul_upper _ _)
    rw [mul_assoc]
    exact mul_le_mul hrbh hd2 (mul_nonneg ha₀ hd0) ((mul_nonneg hV₀ (sq_nonneg _)).trans hrbh)
  have hΔ0 : 0 ≤ V*SubadditiveProphet.r^2*a*(1-SubadditiveProphet.r+(V-1)*(1-b)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hV₀ (sq_nonneg _)) ha₀) hd0
  have hLoss : (SubadditiveProphet.r/(1-SubadditiveProphet.r)) *
      (V*SubadditiveProphet.r^2*a*(1-SubadditiveProphet.r+(V-1)*(1-b))) ≤
      R (divHi (up Δ rhi) (unit-rhi)) := by
    have hunit : 0 < unit-rhi := sub_pos.mpr rhi_lt_one
    refine le_trans ?_ (R_div_upper _ _ hunit)
    rw [R_sub,R_unit,div_mul_eq_mul_div]
    have hn : SubadditiveProphet.r * _ ≤ R (up Δ rhi) :=
      (mul_le_mul r_bounds.2 hΔ hΔ0 hRhi).trans
        (by rw [mul_comm]; exact R_mul_upper _ _)
    exact div_le_div₀ ((mul_nonneg hR hΔ0).trans hn) hn
      (sub_pos.mpr hrhi1) (sub_le_sub_left r_bounds.2 _)
  have hSharp : SubadditiveProphet.r*(V*SubadditiveProphet.r^2*a) ≤ R (up rhi (up rbh ah)) := by
    have hs := (mul_le_mul hrbh hah ha₀ ((mul_nonneg hV₀ (sq_nonneg _)).trans hrbh)).trans
      (R_mul_upper rbh ah)
    exact (mul_le_mul r_bounds.2 hs (mul_nonneg (mul_nonneg hV₀ (sq_nonneg _)) ha₀) hRhi).trans
      (R_mul_upper _ _)
  have hq : R (mul rb ai) ≤ V*SubadditiveProphet.r^2*a := (R_mul_lower _ _).trans
    (mul_le_mul hrb hal hai₀ (mul_nonneg hV₀ (sq_nonneg _)))
  have hRoom' : 0 ≤ 2*V - V*R bh - (2-R ThreeDyadic.r) := hRoom
  have hroom : R (mul rb (mul ai (2*v-up v bh-(2*unit-ThreeDyadic.r)))) ≤
      V*SubadditiveProphet.r^2*a*(2*V-V*b-(2-SubadditiveProphet.r)) := by
    have hFactor : R (2*v-up v bh-(2*unit-ThreeDyadic.r)) ≤ 2*V-V*b-(2-SubadditiveProphet.r) := by
      have hTemp := (mul_le_mul_of_nonneg_left hbh hV₀).trans
        (show V*R bh ≤ R (up v bh) by rw [← hv]; exact R_mul_upper _ _)
      rw [R_sub,R_sub,R_scale,R_sub,R_scale,hv,R_unit]
      norm_num
      linarith only [hTemp,r_bounds.1]
    have hF₀ : 0 ≤ 2*V-V*b-(2-SubadditiveProphet.r) := by
      have hh' := mul_le_mul_of_nonneg_left hbh hV₀
      linarith only [hRoom',hh',r_bounds.1]
    have hInner := (R_mul_lower ai (2*v-up v bh-(2*unit-ThreeDyadic.r))).trans
      (mul_le_mul_of_nonneg_left hFactor hai₀)
    refine (R_mul_lower _ _).trans ?_
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hInner hrb₀) ?_
    exact mul_le_mul hrb (mul_le_mul_of_nonneg_right hal hF₀) (mul_nonneg hai₀ hF₀)
      (mul_nonneg hV₀ (sq_nonneg _))
  exact ⟨hH₀,hrb₀,hh,hX0,hY,hΔ,hLoss,hSharp,hq,hroom,hrb⟩


private theorem R_order {a b : ℤ} (h : a ≤ b) : R a ≤ R b := Rat.cast_le.mpr
  (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [unit]))

/-- The endpoint assumptions for a bin follow from the upper exponential's
monotonicity and two constant checks, for any aligned dyadic mesh. -/
theorem makeAlignedBin_sound {n i : ℕ} (hi : i<n) (hdvd : (n:ℤ) ∣ unit)
    (s : ℝ) (hLeft : (i:ℝ)/n ≤ s) (hRight : s ≤ (i+1:ℝ)/n) :
    let V : ℝ := if 16*i < 5*n then 21/16 else 1
    let a := SubadditiveProphet.r*Real.exp (-s)
    BinEnclosure (makeBin n i) V a (V*a) := by
  let bh := up (up rhi (exponential (-(i:ℤ)*(unit/n)) true))
    (if 16*i < 5*n then unit+window else unit)
  have hq : 0 ≤ unit/n := Int.ediv_nonneg (by norm_num [unit]) (by positivity)
  have hExp : 0 ≤ exponential (-((i+1:ℕ):ℤ)*(unit/n)) false :=
    exponential_lower_nonneg_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega) hq)
  have hExpArg : -(i:ℤ)*(unit/n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hq
  have hEarly : 16*i < 5*n → bh ≤ up (up rhi (exponential 0 true)) (unit+window) := by
    intro h
    dsimp [bh]
    rw [if_pos h]
    have hMono := exponential_upper_monotone_nonpos hExpArg (by norm_num)
    have hInner := up_mono_left_of_nonneg
      (a := exponential (-(i:ℤ)*(unit/n)) true) (b := exponential 0 true)
      (z := rhi) hMono (by decide +kernel)
    have hSwitch : ∀ a b, up a b = up b a := by intro a b; simp only [up,mul,neg_mul]; rw [mul_comm a b]
    rw [hSwitch rhi _,hSwitch rhi _]
    exact up_mono_left_of_nonneg hInner (by norm_num [unit,window])
  have hLate : ¬16*i < 5*n → bh ≤ up (up rhi (exponential (-window) true)) unit := by
    intro h
    have h56 : (5:ℤ)*(n:ℤ) ≤ 16*(i:ℤ) := by exact_mod_cast (le_of_not_gt h)
    have hm := mul_le_mul_of_nonneg_right h56 hq
    rw [mul_assoc,show (n:ℤ)*(unit/n)=unit by rw [mul_comm,Int.ediv_mul_cancel hdvd],
      mul_assoc,show 5*unit=16*window by decide +kernel] at hm
    have hw : -(i:ℤ)*(unit/n) ≤ -window := by
      rw [neg_mul]
      omega
    dsimp [bh]
    rw [if_neg h]
    have hMono := exponential_upper_monotone_nonpos hw (by norm_num [window,unit])
    have hInner := up_mono_left_of_nonneg
      (a := exponential (-(i:ℤ)*(unit/n)) true) (b := exponential (-window) true)
      (z := rhi) hMono (by decide +kernel)
    have hSwitch : ∀ a b, up a b = up b a := by intro a b; simp only [up,mul,neg_mul]; rw [mul_comm a b]
    rw [hSwitch rhi _,hSwitch rhi _]
    exact up_mono_left_of_nonneg hInner (by norm_num [unit])
  refine makeBin_sound hi hdvd s hLeft hRight hExp ?_ ?_
  · change R bh ≤ _
    by_cases h : 16*i < 5*n
    · exact (R_order (hEarly h)).trans (by
        have ht := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel :
          value (up (up rhi (exponential 0 true)) (unit+window)) ≤ (1:ℚ)/2)
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ht)
    · exact (R_order (hLate h)).trans (by
        have ht := (Rat.cast_le (K:=ℝ)).mpr (by decide +kernel :
          value (up (up rhi (exponential (-window) true)) unit) ≤ (1:ℚ)/2)
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using ht)
  · change 0 ≤ 2*(if 16*i < 5*n then (21/16:ℝ) else 1) -
      (if 16*i < 5*n then (21/16:ℝ) else 1)*R bh - (2-R ThreeDyadic.r)
    split_ifs with h
    · have hle := R_order (hEarly h)
      have hTest : (0:ℚ) ≤ 2*(21/16)-21/16*value (up (up rhi (exponential 0 true)) (unit+window))-
          (2-value ThreeDyadic.r) := by decide +kernel
      have hTest' : (0:ℝ) ≤ 2*(21/16)-21/16*R (up (up rhi (exponential 0 true)) (unit+window))-
          (2-R ThreeDyadic.r) := by
        have ht := (Rat.cast_le (K:=ℝ)).mpr hTest
        simpa only [Rat.cast_zero,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using ht
      linarith only [hle,hTest']
    · have hTest : up (up rhi (exponential (-window) true)) unit ≤ ThreeDyadic.r := by decide +kernel
      have hle := R_order ((hLate h).trans hTest)
      simp only [mul_one,one_mul]
      linarith only [hle]


/-- The selected stage slope is computed from nonnegative lower
enclosures, so clipping it by a nonnegative room preserves feasibility. -/
theorem makeBin_slope_nonneg (n i : ℕ) : 0 ≤ (makeBin n i).slope := by
  change 0 ≤ mul (mul r2 (if 16*i<5*n then unit+window else unit))
    (mul ThreeDyadic.r (exponential (-((i+1:ℕ):ℤ)*(unit/n)) false))
  have hV : 0 ≤ (if 16*i<5*n then unit+window else unit) := by
    split_ifs <;> norm_num [unit,window]
  have hq : 0 ≤ unit/n := Int.ediv_nonneg (by norm_num [unit]) (by positivity)
  have hExp := exponential_lower_nonneg_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (show -((i+1:ℕ):ℤ)≤0 by omega) hq)
  have hUnit : 0 ≤ unit := by norm_num [unit]
  have mul_nonneg' {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mul a b :=
    Int.ediv_nonneg (mul_nonneg ha hb) hUnit
  exact mul_nonneg' (mul_nonneg' (by decide +kernel) hV)
    (mul_nonneg' (by decide +kernel) hExp)

end SubadditiveProphet.Refined.ThreeScalarReplay
