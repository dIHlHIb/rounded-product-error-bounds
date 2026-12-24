#!/bin/sh
# Reproduces the values S_p and M_p of the paper and runs the checks. Takes a few seconds.
set -e
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/src"
: "${CC:=cc}"
python3 bounds.py 7 8 11 24 53
python3 test_bounds.py
out=$(mktemp -d)
"$CC" -std=c99 -O2 -ffp-contract=off exhaustive.c -o "$out/exhaustive"
"$out/exhaustive"
rm -f "$out/exhaustive"
rmdir "$out"
