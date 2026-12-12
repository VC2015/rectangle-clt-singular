#!/usr/bin/env bash
# Run through verify.sh for the pinned public Lean environment.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .build
OUT=$(mktemp -d "$PWD/.build/replay-XXXXXXXX")
mkdir -p "$OUT/SharpV9"
export LEAN_PATH="$OUT:$LEAN_PATH"
while read -r m; do
  echo "Checking $m"
  lean -j2 -o "$OUT/SharpV9/$m.olean" "SharpV9/$m.lean"
done < modules.txt
lean -j2 AuditSupport.lean | tee "$OUT/support-audit.txt"
cp "$OUT/support-audit.txt" .build/support-audit.txt
lean -j2 AuditV11.lean | tee "$OUT/current-audit.txt"
cp "$OUT/current-audit.txt" .build/current-audit.txt
lean -j2 CheckRoute.lean | tee "$OUT/route-audit.txt"
cp "$OUT/route-audit.txt" .build/route-audit.txt
python3 correspondence.py --logs .build > .build/correspondence.txt
