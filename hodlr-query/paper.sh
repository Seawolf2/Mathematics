#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d "${TMPDIR:-/tmp}/re03-tex.XXXXXX")
# Keep diagnostic files in a temporary directory, and install only a finished PDF.
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="$temp" hodlr.tex >"$temp/build.txt" 2>&1 || { tail -60 "$temp/build.txt"; exit 1; }
if grep -E '^!|Warning:|Overfull|undefined references' "$temp/hodlr.log"; then
  echo "Review typesetting diagnostics in $temp"
  exit 1
fi
cp "$temp/hodlr.pdf" ./hodlr.pdf
{ pdflatex --version | head -n 1; latexmk --version | head -n 3; grep -A 1 'Output written on' "$temp/hodlr.log"; } >logs/latex.txt
cat logs/latex.txt
