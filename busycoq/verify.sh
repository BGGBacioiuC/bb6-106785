#!/usr/bin/env bash
# BUSYCOQ points at the compiled verify/ directory.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
b=$(cd "${BUSYCOQ:?Set BUSYCOQ to the compiled BusyCoq verify directory}" && pwd)
test -f "$b/Individual62.vo" && test -f "$b/Enumerate62Proof.vo" || {
    echo 'Build Individual62.vo and Enumerate62Proof.vo first.' >&2
    exit 2
}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/bridge299.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
unset COQPATH
cd "$tmp"
coqc --version
for module in Pumping Tape Rules Return Code Stream299 Reach299 Frames299 Cut299 Trip299 Witness299 Candidate299 Links299; do
    cp "$root/../proof/$module.v" .
    coqc -q "$module.v"
done
args=(-Q "$b" BusyCoq -Q "$b/BigInt" BigInt)
for module in BusyBridge M106785; do
    cp "$root/$module.v" .
    coqc -q "${args[@]}" "$module.v"
done
coqchk -silent -bytecode-compiler yes "${args[@]}" M106785
echo "PASS  conditional BusyCoq goal"
