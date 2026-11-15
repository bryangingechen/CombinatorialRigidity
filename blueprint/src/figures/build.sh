#!/usr/bin/env bash
#
# blueprint/src/figures/build.sh — build the blueprint's figures.
#
# Each figure is one file NAME.tex in this directory holding a single
# `tikzpicture`. This script typesets it alone (xelatex, cropped by the
# `preview` package) to NAME.pdf, which the print build includes, and
# converts that to NAME.svg (pdftocairo, labels as outlines), which the
# web build includes. Both outputs are committed: the builds, CI's
# included, only read them, so neither needs TikZ-to-SVG support.
#
# Usage: build.sh [NAME ...]     (no argument: every figure)
# Needs xelatex with tikz and preview, and pdftocairo (poppler).

set -euo pipefail
cd "$( dirname -- "${BASH_SOURCE[0]}" )"
if ! command -v xelatex >/dev/null 2>&1; then
    export PATH="/Library/TeX/texbin:$PATH"
fi
# A fixed date keeps a rebuilt PDF's metadata from changing.
export SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1

if [ "$#" -gt 0 ]; then names=("$@"); else names=(); for f in *.tex; do names+=("${f%.tex}"); done; fi
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
for name in "${names[@]}"; do
    cat > "$tmp/$name.tex" <<WRAP
\\documentclass{article}
\\usepackage{amsmath,amssymb}
\\usepackage{tikz}
\\usepackage[active,tightpage]{preview}
\\PreviewEnvironment{tikzpicture}
\\setlength\\PreviewBorder{2pt}
\\begin{document}
\\input{$PWD/$name.tex}
\\end{document}
WRAP
    ( cd "$tmp" && xelatex -interaction=nonstopmode -halt-on-error "$name.tex" >"$name.log" 2>&1 ) \
        || { tail -30 "$tmp/$name.log"; echo "build.sh: $name failed" >&2; exit 1; }
    cp "$tmp/$name.pdf" "$name.pdf"
    pdftocairo -svg "$name.pdf" "$name.svg"
    echo "built $name.pdf $name.svg"
done
