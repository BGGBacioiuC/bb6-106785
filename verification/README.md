# Verification record for 106785

Start from [the literal transition table](../machine.tm). Run the commands in the repository root. No checkpoint is needed. The saved transcripts document one run and have no role in the decision.

| Check | Result | Record |
|---|---|---|
| `bash verify.sh quick` | Passed the input comparisons, short traces, common ending, missing-cell test and 609,824 tile comparisons | [Output](quick.txt) |
| `bash verify.sh prefix` | Reached the specified word from blank after 1,073,741,824 trips | [Final lines](replay.txt) |
| `bash verify.sh loop` | Recovered the word after another 607,067,261 trips, without opening a hidden token or using an unknown left cell | [Final lines](replay.txt) |
| `bash verify.sh rocq` | Passed compilation and `coqchk` with Coq 8.20.1 | [Statements and output](rocq.txt) |
| [Optional BusyCoq build](../busycoq/README.md) | Checked the statement in the upstream model with both premises explicit | [Statements and output](busycoq.txt) |

The two long C++ runs share a tile interpreter. They have different starting conditions. The prefix has the whole blank tape. The loop gets exactly 646 known cells and no explicit tokens. Both compare their final word with [edge646.bits](../check/edge646.bits). To check the result, require both exit codes to be zero and both final `PASS` lines. The first `CLOSE` word is at the start of the proposed loop. The second is at its end. Elapsed times can differ.

## Independent replay

A Linux x86-64 reviewer replayed the [original snapshot](https://github.com/BGGBacioiuC/bb6-106785/tree/92cd819a5e5579d6091898bbcc23801d79a74b3b) with GCC 14.2 and Coq 8.20.1. All 19 reported source checksums matched that commit. The input, every printed progress counter, both final words and both final counters matched the Mac results. Elapsed times were 23m18s for the prefix and 13m35s for the isolated loop. The standalone conditional theorem and its samples passed `coqchk`. That run predates the 597-cell check and covered the original C++ programs, which are unchanged.

## What to inspect

1. Check that the identifier and the [table](../machine.tm) match your source. The only halt is F reading zero.
2. Inspect [the rule for all right streams](../proof/Stream299.v) and the [repeatability argument](../ARGUMENT.md). A matching picture alone cannot rule out a later halt.
3. Check how [the isolated replay](../check/isolate.cpp) handles an attempt to cross the unknown left boundary or unpack an unavailable group. The quick test takes away the outermost of the 646 cells to exercise the left guard.
4. Compare the [formal computation](../proof/Witness299.v) and the finite programs. The Rocq files currently prove the general reduction, the setup, and short samples. **The two full equalities remain open in Rocq.** An assumption-free theorem of the form `A -> B -> C` still requires proofs of `A` and `B` to establish `C`.

[edges.tsv](edges.tsv) contains the two observed words in increasing tape order. Regenerate the [diagram](edge.svg) with `python3 tests/draw.py`. The [C++ output](replay.txt) contains just the final four lines of each calculation. The BusyCoq transcript abbreviates the local path in load path warnings. The verified source revision is [88c1f48](https://github.com/ccz181078/busycoq/tree/88c1f482e40477cbe17c6584b216440f6ae2b7c6).
