#!/usr/bin/env bash
# Runs `lake comparator` of the project's toolchain: it compares the statements and all definitions
# behind them in Challenge.lean and Solution.lean, checks the axioms, and has the proofs checked by
# Lean's kernel and by the independent kernels of the toolchain.
# (`--paranoid` selects all of them.)
# Usage: scripts/verify-comparator.sh [NAME ...]   (default: every directory of AKMWComparator)
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null 2>&1 || { echo "error: bubblewrap (bwrap) is required" >&2; exit 1; }
[ $# -gt 0 ] || set -- $(cd AKMWComparator && ls -d */ | tr -d /)
for name in "$@"; do
  echo "== AKMWComparator/$name"
  lake comparator --config "AKMWComparator/$name/comparator.json" --paranoid
done
