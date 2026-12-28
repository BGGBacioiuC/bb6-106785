# BB(6) #299 · Machine 106785

**Non-halting from a blank tape in state A.** The [Rocq theorem](certificate/BB6Stream.v) proves `M106785.nonhalt : ~ halts M106785.tm c0` with no remaining hypotheses. [BusyCoq PR #169](https://github.com/ccz181078/busycoq/pull/169) contains the same proof.

```text
1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC
```

This is [entry #299 in the 25 December 2026 list](https://wiki.bbchallenge.org/w/images/a/a3/BB6_holdouts_465.txt), counted from one. The [transition table](machine.tm) identifies it across revisions. The only undefined instruction is F reading 0. [Statement106785.v](certificate/Statement106785.v) checks all 12 transitions and the blank starting configuration.

**What can be removed?** This machine and its completions need no further decision in the BB(6) search. The [list application](certificate/Stage106785.v) discharges its entry in [BusyCoq’s 449-entry snapshot](https://github.com/ccz181078/busycoq/blob/88c1f482e40477cbe17c6584b216440f6ae2b7c6/verify/BB6Holdouts.v#L295), leaving 448 entries on that snapshot and the same three separate decisions. The live list is maintained upstream.

![The 288-cell checkpoint returns in C facing a valid stream after 607,067,261 more trips.](verification/cycle.svg)

## Why it works

The tape keeps growing. At a particular kind of entry in state C, a trip across the right stream puts `10` in front of it and returns the head in state D. The proof establishes that rule for an unbounded family of streams.

After 43,056,149 trips from the cut at raw step 416, the head has a particular 288-cell word on its left. Give the checker **only that word and the right stream rule**. It reaches the same word and the same entry conditions after another 607,067,261 trips. Every segment advances the machine, even if the unseen tape changes. The argument can therefore repeat forever.

[Read the proof guide](certificate/README.md) · [Inspect the verification record](verification/README.md) · [See the search tool](https://github.com/BGGBacioiuC/bb-return-decider)

## Rebuild

Use Coq 8.20.1 with the native compiler, Bash, Make and Git. The script downloads the pinned BusyCoq sources. Every build starts in a fresh directory.

```sh
git clone https://github.com/BGGBacioiuC/bb6-106785.git
cd bb6-106785
JOBS=2 bash verify.sh full
```

Choose a single mode. `proof` compiles the complete result and both audits. `full` adds parallel `coqchk` verification. `serial` runs the checker once on the full dependency tree. For a shorter test, `engine` checks the general argument and seven controls. [Build details and resource notes](certificate/README.md#rebuild) explain the scope of each run.

The [computation in C++](check/return288.cpp) provides a separate cross-check with a C++17 compiler and Python 3.9+. It reads the 27 targets from the Rocq files and starts each segment with no access to the preceding segment's hidden tape.

```sh
bash verify.sh quick
bash verify.sh replay288
```

## Earlier 646-cell experiment

The first calculation used a later checkpoint and the same period. An [independent Linux replay](verification/README.md#independent-replay) confirmed that [original snapshot](https://github.com/BGGBacioiuC/bb6-106785/tree/92cd819a5e5579d6091898bbcc23801d79a74b3b). Its [standalone theorem](proof/Candidate299.v) and [BusyCoq bridge](busycoq/README.md) still have two explicit computational premises. The new proof uses a different, earlier return and depends on neither premise.

To reproduce the earlier work, see the [646-cell argument](ARGUMENT.md), the [diagram](verification/edge.svg) and [the verification record](verification/README.md). `bash verify.sh replay` runs the original two C++ checks. `bash verify.sh rocq` checks the original conditional theorem and its samples.

## Credit and related work

Developed by BGGBacioiuC with AI assistance. The method extends our [BB Return Decider](https://github.com/BGGBacioiuC/bb-return-decider) and earlier returns for [#403](https://github.com/BGGBacioiuC/bb6-151599-returns/tree/main/151599) and [#231 and #254](https://github.com/BGGBacioiuC/bb6-81504-92364). The general tool expects a repeating block on one side. This machine needed a separate checker for a stream of mixed words.

* [Busy Beaver Explorer’s analysis of 106785](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/e40ea221858400954a5cfb741551f53dd44e4f31/holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC) describes the two-cell translation, stream grammar, return rules and ways that a locally plausible substitute stream can lead to a halt. [PR #1123](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/1123) reports a long finite run.
* [SerbianKnifeFight’s ShiftLoop, BusyCoq PR #168](https://github.com/ccz181078/busycoq/pull/168), for machine 64598, inspired the treatment of a shifted far side and an isolated return. That machine shifts a left stream by five cells. This one shifts a right stream by two.
* [Google DeepMind’s Cryptids](https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_HHH1RC.lean) gives a Lean stack reduction for this machine. The BusyCoq proof here uses its own stream argument.
* The block-table strategy builds on [BusyCoq’s BB6PairEngine](https://github.com/ccz181078/busycoq/blob/88c1f482e40477cbe17c6584b216440f6ae2b7c6/verify/BB6PairEngine.v) for the two machines from [PR #167](https://github.com/ccz181078/busycoq/pull/167).
* The crossing-history machinery and C++ tile interpreter come from [BB Return Decider at fa33b5f](https://github.com/BGGBacioiuC/bb-return-decider/tree/fa33b5f0ed8d81a386592ee0b30f33ef52489724). This work makes no claim of priority.
