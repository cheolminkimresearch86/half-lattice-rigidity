#!/usr/bin/env bash
# Run in a disposable extraction of this manuscript directory.
set -euo pipefail
cd "$(dirname "$0")"
export TZ=UTC SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1
mkdir -p typesetting
for f in manuscript supplementary_material; do
  rm -f "$f.aux" "$f.out" "$f.bbl" "$f.blg" "$f.log"
  for ((p=1;p<=5;p++)); do
    pdflatex -halt-on-error -interaction=nonstopmode -file-line-error "$f.tex" >"typesetting/$f-$p.txt" || { tail -30 "typesetting/$f-$p.txt"; exit 1; }
    if [[ $f == manuscript && $p == 1 ]]; then bibtex manuscript > typesetting/bibtex.txt; fi
  done
  cp "$f.log" "typesetting/$f-final.log"
  if grep -E 'Overfull|Underfull|Missing character|undefined|multiply defined|Rerun to|LaTeX Error|Fatal error' "$f.log"; then echo "Inspect layout or cross-references"; exit 1; fi
  grep 'Output written' "$f.log"
done
