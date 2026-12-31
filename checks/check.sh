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
for name in prefix11 ord2-list identity-check loeschian-check d11-check g1-check graph39 quartic-check; do
  echo "Checking papers/binary-checks/$name.py"
  python3 -IB "papers/binary-checks/$name.py"
done
echo "Checking papers/all-ranks-checks/rank_checks.py"
python3 -IB "papers/all-ranks-checks/rank_checks.py"
echo "Checking papers/binary-checks/poisson_checks.py"
python3 -IB "papers/binary-checks/poisson_checks.py"
echo "Checking papers/oracle-checks/oracle_checks.py"
python3 -IB "papers/oracle-checks/oracle_checks.py"
echo "Checking checks/shell-check.py"
python3 -IB checks/shell-check.py
echo 'Checking checks/comparison-check.py'
python3 -IB checks/comparison-check.py
echo 'Checking checks/pairs-check.py'
python3 -IB checks/pairs-check.py
echo 'Checking checks/shift-check.py'
python3 -IB checks/shift-check.py
echo 'Checking checks/lens-twins.py'
python3 -IBS checks/lens-twins.py
echo 'Checking checks/lens-star.py'
python3 -IBS checks/lens-star.py
echo 'PASS all finite checks'
