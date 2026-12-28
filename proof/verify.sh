#!/usr/bin/env bash
# A fresh Coq build, using only the source files in this directory.
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/stream299.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
unset COQPATH
cd "$tmp"
coqc --version
for module in Pumping Tape Rules Return Code Stream299 Reach299 Frames299 Cut299 Trip299 Witness299 Candidate299 Links299; do
  cp "$root/$module.v" .
  printf '\nBuilding %s\n' "$module.v"
  coqc -q "$module.v"
done
cat > Check299.v <<'EOF'
From Coq Require Import Strings.String NArith.
Require Import Code Stream299 Reach299 Trip299 Witness299 Candidate299 Links299.
Open Scope string_scope.
Print tm299.
Check shifted_round.
Check visit299.
Check boot299.
Check first_visit299.
Print Assumptions shifted_round.
Print Assumptions visit299.
Print Assumptions boot299.
Print Assumptions first_visit299.
Check next_ok.
Check replay_sound.
Check candidate_criterion.
Check loop_sample.
Check prefix_sample.
Check tail_progress299.
Check links_criterion299.
Check split_criterion299.
Print Assumptions next_ok.
Print Assumptions replay_sound.
Print Assumptions candidate_criterion.
Print Assumptions loop_sample.
Print Assumptions prefix_sample.
EOF
coqc -q Check299.v
echo "Checking Links299 and its dependencies with coqchk using VM evaluation"
coqchk -silent -bytecode-compiler yes Links299
echo "PASS  Checked boot, stream rule, replay criteria, two 4096-visit samples and the shared 3197-trip tail. Full-length equalities remain unchecked by Rocq."
