#!/usr/bin/env bash
# Run in a checkout with Tectonic and Poppler installed.
# Leave tracked PDFs unchanged.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
echo "Output directory $out"
for paper in paper.tex papers/*.tex; do
  base=$(basename "$paper" .tex)
  printf '\nCompiling %s\n' "$paper"
  tectonic --keep-logs --outdir "$out" "$paper"
  if grep -E 'Overfull|Missing character|LaTeX Warning:|Package .* Warning:' "$out/$base.log"; then
    echo "Inspect $out/$base.log"
    exit 1
  fi
  pdfinfo "$out/$base.pdf" | grep '^Pages:'
  pdftotext -layout "$out/$base.pdf" "$out/$base.txt"
  test -s "$out/$base.txt"
  if grep -F '??' "$out/$base.txt"; then exit 1; fi
done
