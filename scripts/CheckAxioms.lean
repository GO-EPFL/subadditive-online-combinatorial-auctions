import SubadditiveProphet
import Lean.Util.CollectAxioms

/-! Check the exact paper-facing statements and the foundational axioms of the public library. -/

namespace SubadditiveProphet.Verification

example : 0.443766804040881 < Refined.ratio ∧ Refined.ratio < 0.443766804040883 :=
  Refined.ratio_interval

example : HasStrictCompetitiveUpperBound 0.443766804040883 :=
  Refined.competitive_upper_bound

example : HasStrictCompetitiveUpperBound ((4 : ℝ) / 9 - 1 / 1500) :=
  Refined.competitive_upper_bound_gap

example : ∃ ε : ℝ, 0 < ε ∧ HasStrictCompetitiveUpperBound ((4 : ℝ) / 9 - ε) :=
  ⟨1 / 1500, by norm_num, Refined.competitive_upper_bound_gap⟩

example : 0.444210995037079 < rho ∧ rho < 0.444210995037080 := rho_interval
example : 0.444210995037080 < (4 : ℝ) / 9 := cutoff_lt_four_ninths
example : HasStrictCompetitiveUpperBound 0.444210995037080 :=
  Construction.competitive_upper_bound
private theorem upper_bound_with_explicit_gap :
    HasStrictCompetitiveUpperBound ((4 : ℝ) / 9 - 1 / 4300) := by
  obtain ⟨markets, hpos, hbound⟩ := Construction.competitive_upper_bound
  exact ⟨markets, hpos, hbound.trans (by norm_num [cutoff])⟩

example : ∃ ε : ℝ, 0 < ε ∧ HasStrictCompetitiveUpperBound ((4 : ℝ) / 9 - ε) :=
  ⟨1 / 4300, by norm_num, upper_bound_with_explicit_gap⟩

set_option maxRecDepth 2000 in
example : fourRecordLeaves.length = 337 := by decide
example : fourRecordLeaves.all Separation.passes = true := fourRecordLeaves_pass

end SubadditiveProphet.Verification

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let owner := env.header.moduleNames[idx.toNat]!
      if Name.isPrefixOf `SubadditiveProphet owner then
        let deps ← Lean.collectAxioms decl
        let unexpected := deps.filter (fun ax => !#[`propext, `Classical.choice, `Quot.sound].contains ax)
        unless unexpected.isEmpty do throwError "{decl} depends on {unexpected}"
        count := count + 1
  if count == 0 then throwError "No project declarations were loaded"
  logInfo m!"Axiom audit passed for {count} project declarations."
