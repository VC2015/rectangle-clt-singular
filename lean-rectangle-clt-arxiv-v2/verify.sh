#!/usr/bin/env bash
# Build the pinned public library, replay its audit, and recheck the V11 files.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
COMMIT=d54a236fd0d1579dd3770a46e05e1a120d1e26c8
BASE="${1:-$ROOT/.build/rectangle-clt-singular}"
mkdir -p "$ROOT/.build"
if [[ ! -e "$BASE" ]]; then
  git init -q "$BASE"
  git -C "$BASE" remote add origin https://github.com/VC2015/rectangle-clt-singular.git
  git -C "$BASE" sparse-checkout init --cone
  git -C "$BASE" sparse-checkout set lean-kane lean-rectangle-clt-local lean-rectangle-clt-singular lean-rectangle-clt-arxiv-v1
  git -C "$BASE" fetch --depth=1 --filter=blob:none origin "$COMMIT"
  git -C "$BASE" checkout -q --detach FETCH_HEAD
fi
[[ "$(git -C "$BASE" rev-parse HEAD)" == "$COMMIT" ]]
git -C "$BASE" diff --exit-code HEAD -- lean-kane lean-rectangle-clt-local lean-rectangle-clt-singular lean-rectangle-clt-arxiv-v1
cd "$BASE/lean-rectangle-clt-arxiv-v1"
cmp "$ROOT/lean-toolchain" lean-toolchain
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version | grep 'version 4.19.0'
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  lake exe cache get
fi
lake build +RectangleCLTArxivV1:olean > "$ROOT/.build/public-build.log" 2>&1 || { tail -60 "$ROOT/.build/public-build.log"; exit 1; }
lake env lean -j2 Audit.lean > "$ROOT/.build/previous-audit.txt"
grep -c 'checked against' "$ROOT/.build/previous-audit.txt"
export LEAN_PATH="$(lake env printenv LEAN_PATH | python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.stdin.read().strip().split(os.pathsep)))')"
cd "$ROOT"
bash recheck.sh
