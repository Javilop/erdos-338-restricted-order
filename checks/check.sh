#!/usr/bin/env bash
# Small exact or exhaustive checks. This job is independent of Lean.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B -c 'import sys; assert __debug__ and sys.version_info >= (3, 10)'
for name in finite difference triangular variation; do
  echo "Checking $name"
  python3 -IB "checks/$name-check.py"
done
(
  cd papers
  python3 -B check_width.py
  python3 -IB quadratics-check.py
  python3 -IB overlap-check.py
)
echo 'PASS all finite checks'
