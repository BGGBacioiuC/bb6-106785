#!/usr/bin/env bash
# No compiled proof artifacts from another tree are imported.
set -euo pipefail
unset COQPATH
cd "$(dirname "$0")"
here=$PWD
mode=${1:-proof}
case "$mode" in
  engine|proof|full|serial) ;;
  *) echo "usage: bash certificate/verify.sh [engine|proof|full|serial]" >&2; exit 2 ;;
esac
jobs=${JOBS:-2}
case "$jobs" in ''|*[!0-9]*|0*) echo "JOBS must be a positive integer" >&2; exit 2;; esac
base=88c1f482e40477cbe17c6584b216440f6ae2b7c6
coqc --version
echo "Mode $mode, workers $jobs, BusyCoq $base"
if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS
else
    sha256sum -c SHA256SUMS
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/stream106785.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
repo=${BUSYCOQ_REPO:-}
if [[ -z "$repo" ]]; then
    repo="$tmp/upstream"
    git init -q "$repo"
    git -C "$repo" fetch --no-tags -q --depth=1 https://github.com/ccz181078/busycoq.git "$base"
fi
test "$(git -C "$repo" rev-parse "$base^{commit}")" = "$base"
git -C "$repo" archive "$base" verify | tar -xf - -C "$tmp"
cd "$tmp/verify"
test -z "$(find . -name '*.vo' -print -quit)"
if ! (make Makefile.coq && make -f Makefile.coq -j1 Individual62.vo Enumerate62Proof.vo) >"$tmp/deps.log" 2>&1; then
    cat "$tmp/deps.log" >&2
    exit 1
fi
cp "$here"/BB6Stream*.v "$here"/Controls106785.v "$here"/Statement106785.v "$here"/Stage106785.v "$here"/Stream.make .
make -f Stream.make -j"$jobs" "$mode"
case "$mode" in
  engine) echo "PASS  Engine, soundness theorem and short controls. Full run skipped." ;;
  proof) echo "PASS  Non-halting, exact statement and list application compiled. Separate coqchk replay not requested." ;;
  full) echo "PASS  Non-halting and both audits rechecked, with parallel recursive checks of all branches." ;;
  serial) echo "PASS  Non-halting and both audits rechecked in one recursive coqchk run." ;;
esac
