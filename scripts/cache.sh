#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
find SubadditiveProphet -name '*.lean' -exec awk '$1 == "import" && $2 ~ /^Mathlib([.]|$)/ { print $2 }' {} + |
  sort -u |
  xargs lake exe cache get
