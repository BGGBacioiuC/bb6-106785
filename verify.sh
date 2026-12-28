#!/usr/bin/env bash
# Run in a disposable build directory. No network or local project required.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-quick}
case "$mode" in
  rocq) exec bash proof/verify.sh ;;
  engine|proof|full|serial) exec bash certificate/verify.sh "$mode" ;;
  quick|prefix|loop|replay|replay288) ;;
  *) echo "usage: bash verify.sh [quick|engine|proof|full|serial|replay288|prefix|loop|replay|rocq]" >&2; exit 2 ;;
esac
test "$(cat machine.tm)" = '1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC'
test "$(wc -l < check/edge646.bits)" -eq 1
test "$(wc -c < check/edge646.bits)" -eq 647
LC_ALL=C grep -Exq '[01]+' check/edge646.bits
tmp=$(mktemp -d "${TMPDIR:-/tmp}/bb106785.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
compiler=${CXX:-c++}
compile() {
    "$compiler" -std=c++17 -O3 -Wall -Wextra -Icheck "$1" -o "$2"
}
if [ "$mode" = replay288 ]; then
    python3 check/read_certificate.py >"$tmp/words"
    compile check/return288.cpp "$tmp/replay288"
    "$tmp/replay288" "$tmp/words"
    exit 0
fi
if [ "$mode" = quick ]; then
    python3 check/read_certificate.py >"$tmp/words"
    compile tests/controls288.cpp "$tmp/controls"
    "$tmp/controls" "$tmp/words"
    python3 tests/sample.py
    compile tests/tiles.cpp "$tmp/tiles"
    "$tmp/tiles"
    exit 0
fi
if [ "$mode" = prefix ] || [ "$mode" = replay ]; then
    compile check/reachcheck.cpp "$tmp/prefix"
    echo "Starting at blank tape in A"
    "$tmp/prefix" check/edge646.bits >"$tmp/prefix.states"
fi
if [ "$mode" = loop ] || [ "$mode" = replay ]; then
    compile check/isolate.cpp "$tmp/loop"
    echo "Starting with 646 known cells and no exposed stream tokens"
    "$tmp/loop" check/edge646.bits
fi
if [ "$mode" = replay ]; then
    echo "PASS  Both C++ checks finished. The Rocq replay is separate."
fi
