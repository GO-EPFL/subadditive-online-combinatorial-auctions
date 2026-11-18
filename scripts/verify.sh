#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_sources.py
python3 search/verify-early-rebates.py
python3 search/export_lean.py --check
# Check the independent numerical modules in sequence to bound peak memory.
for module in ThreeArbitraryChecks ThreeCoverChecks ThreeCertificates FourCertificates FiveSmallProof; do
  lake build "+SubadditiveProphet.Budgets.${module}"
done
lake build
lake env lean -DwarningAsError=true scripts/CheckAxioms.lean
