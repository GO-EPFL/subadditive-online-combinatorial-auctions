import SubadditiveProphet.Budgets.FiveGridConstants

/-! A centered interval enclosure of the paired-hit budget. The exact
divided difference keeps the recurring survival variable correlated. -/
namespace SubadditiveProphet.Budgets
open Interval Grid
noncomputable section

def chordPairScore (u a b : ℝ) : ℝ :=
  5*baseChord u+1-u-G+(u-r)*(1+a/u)*(1+b/u)

def chordPairSlope (u v a b : ℝ) : ℝ :=
  let d := -(a+b)
  let p := a*b
  5*chordLinear-5*chordQuadratic*(u+v)-
    (d*r+p)/(u*v)+r*p*(u+v)/(u*v)^2

theorem chordPairScore_centered {u v a b : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    chordPairScore u a b = chordPairScore v a b+(u-v)*chordPairSlope u v a b := by
  unfold chordPairScore chordPairSlope baseChord
  field_simp [hu,hv,mul_ne_zero hu hv]
  ring

private def R : Grid := FiveGrid.rGrid
private def C : Grid := FiveGrid.cGrid
private def U : Grid := FiveGrid.uGrid
private def H₀ : Grid := FiveGrid.hGrid
private def G₀ : Grid := FiveGrid.gGrid

private theorem hR : R.Contains r := FiveGrid.rGrid_in
private theorem hC : C.Contains c := FiveGrid.cGrid_in
private theorem hU : U.Contains SubadditiveProphet.U := FiveGrid.uGrid_in
private theorem hH : H₀.Contains H := FiveGrid.hGrid_in
private theorem hG : G₀.Contains G := FiveGrid.gGrid_in

private def scale (a : ℚ) (I : Grid) : Grid := (Grid.pt a).mul I

private theorem scale_in {a : ℚ} {I : Grid} {x : ℝ} (h : I.Contains x) :
    (scale a I).Contains ((a:ℝ)*x) := (Grid.contains_pt a).mul h

private def lc : Grid := scale (17/8) (R.pow 3)
private def qc : Grid := scale (1/2) (R.pow 4)
private def cc : Grid :=
  ((((U.sub C).sub (scale 2 (R.pow 4))).add (scale (1/2) (R.pow 6))).add H₀).sub
    (scale (1/8) (R.pow 3))

private theorem hlc : lc.Contains chordLinear := by
  simpa [lc,chordLinear] using (scale_in (a := 17/8) (hR.pow 3))

private theorem hqc : qc.Contains chordQuadratic := by
  have h := scale_in (a := 1/2) (hR.pow 4)
  convert h using 2
  · rfl
  · unfold chordQuadratic
    push_cast
    ring

private theorem hcc : cc.Contains chordConstant := by
  have h := ((((hU.sub hC).sub (scale_in (a := 2) (hR.pow 4))).add
    (scale_in (a := 1/2) (hR.pow 6))).add hH).sub (scale_in (a := 1/8) (hR.pow 3))
  convert h using 2
  · rfl
  · unfold chordConstant
    push_cast
    ring

private def chordI (I : Grid) : Grid := (cc.add (lc.mul I)).sub (qc.mul (I.pow 2))

private theorem chordI_in {I : Grid} {u : ℝ} (hu : I.Contains u) :
    (chordI I).Contains (baseChord u) :=
  (hcc.add (hlc.mul hu)).sub (hqc.mul (hu.pow 2))

private def scoreAt (I A B : Grid) : Grid :=
  ((((scale 5 (chordI I)).add (Grid.pt 1)).sub I).sub G₀).add
    ((((I.sub R).mul ((Grid.pt 1).add (A.div I)))).mul ((Grid.pt 1).add (B.div I)))

private theorem scoreAt_in {I A B : Grid} {u a b : ℝ}
    (hu : I.Contains u) (hpos : 0 < I.lo) (ha : A.Contains a) (hb : B.Contains b) :
    (scoreAt I A B).Contains (chordPairScore u a b) := by
  have h := ((((scale_in (a := 5) (chordI_in hu)).add (Grid.contains_pt 1)).sub hu).sub hG).add
    (((hu.sub hR).mul ((Grid.contains_pt 1).add (ha.div hu hpos))).mul
      ((Grid.contains_pt 1).add (hb.div hu hpos)))
  simpa only [scoreAt,chordPairScore,Rat.cast_one,Rat.cast_ofNat] using h

private def slopeI (I J A B : Grid) : Grid :=
  let d := (A.add B).neg
  let p := A.mul B
  let den := I.mul J
  let su := I.add J
  (((scale 5 lc).sub ((scale 5 qc).mul su)).sub
    (((d.mul R).add p).div den)).add (((R.mul p).mul su).div (den.pow 2))

private theorem slopeI_in {I J A B : Grid} {u v a b : ℝ}
    (hu : I.Contains u) (hv : J.Contains v) (ha : A.Contains a) (hb : B.Contains b)
    (hp : 0 < (I.mul J).lo) (hp₂ : 0 < ((I.mul J).pow 2).lo) :
    (slopeI I J A B).Contains (chordPairSlope u v a b) := by
  let hd := (ha.add hb).neg
  let hP := ha.mul hb
  let hd₀ := hu.mul hv
  let hsu := hu.add hv
  have h := (((scale_in (a := 5) hlc).sub ((scale_in (a := 5) hqc).mul hsu)).sub
    (((hd.mul hR).add hP).div hd₀ hp)).add (((hR.mul hP).mul hsu).div (hd₀.pow 2) hp₂)
  simpa only [slopeI,chordPairSlope,Rat.cast_ofNat] using h

def centerGrid (I : Grid) : Grid :=
  let m := (I.lo+I.hi)/2
  ⟨m,m⟩

def centeredPairI (I A B : Grid) : Grid :=
  let J := centerGrid I
  (scoreAt J A B).add ((I.sub J).mul (slopeI I J A B))

theorem centeredPairI_in {I A B : Grid} {u a b : ℝ}
    (hu : I.Contains u) (hu₀ : 0 < I.lo) (ha : A.Contains a) (hb : B.Contains b)
    (hp₀ : 0 < (centerGrid I).lo) (hp : 0 < (I.mul (centerGrid I)).lo)
    (hp₂ : 0 < ((I.mul (centerGrid I)).pow 2).lo) :
    (centeredPairI I A B).Contains (chordPairScore u a b) := by
  let J := centerGrid I
  let v : ℝ := Grid.value J.lo
  have hv : J.Contains v := ⟨le_rfl,le_rfl⟩
  have hv₀ : 0 < v := hv.pos hp₀
  have hu' : 0 < u := hu.pos hu₀
  rw [chordPairScore_centered (u := u) (v := v) hu'.ne' hv₀.ne']
  exact (scoreAt_in hv hp₀ ha hb).add ((hu.sub hv).mul (slopeI_in hu hv ha hb hp hp₂))

end
end SubadditiveProphet.Budgets
