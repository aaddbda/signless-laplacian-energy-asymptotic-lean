#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

PY="${PYTHON:-python3}"
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

echo "[1/5] Verifying SHA256 checksums..."
sha256sum -c SHA256SUMS.txt

echo "[2/5] Compiling C++17 search suite (-Wall -Wextra -Werror)..."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -fopenmp -Wall -Wextra -Werror -o "$tmp/qe_search" src/qe_search.cpp -lm

echo "[3/5] Checking exact symbolic bounds..."
"$PY" src/verify_exact_bounds.py --check

echo "[4/5] Checking 100-digit mpmath verification..."
"$PY" src/verify_mpmath.py --check

echo "[5/5] Building Lean 4.36.0 library & running axiom audit..."
(cd lean && lake build SignlessLaplacian && lake env lean Audit.lean)

echo "ALL CHECKS PASSED."
