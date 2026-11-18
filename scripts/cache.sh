#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.Exponential \
  Mathlib.Analysis.SpecialFunctions.Integrals.Basic \
  Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Topology.Order.LiminfLimsup
