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
# Build shared dependencies before running the independent interval batches.
replay_batches() {
  local assembly=$1 prefix=$2 jobs=$3
  awk -v prefix="$prefix" '$1 == "import" && index($2, prefix) == 1 { print "+" $2 }' "$assembly" |
    xargs -n 1 -P "$jobs" lake build
}

lake build +SubadditiveProphet.Refined.FourReplay
replay_batches SubadditiveProphet/Refined/FourData.lean SubadditiveProphet.Refined.FourData. 1

lake build +SubadditiveProphet.Refined.ThreeCertificate.FusedChecker +SubadditiveProphet.Refined.ThreeCertificate.GridCache
replay_batches SubadditiveProphet/Refined/ThreeCertificate/Certificate.lean SubadditiveProphet.Refined.ThreeCertificate.Checks 2

lake build +SubadditiveProphet.Refined.FiveCertificate.Certificate
lake build
lake env lean -DwarningAsError=true scripts/CheckAxioms.lean
