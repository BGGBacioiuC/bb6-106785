# BB(6) #299 · Machine 106785

**Computational result — non-halting from blank in state A.** The C++ replay checks a path from blank and a repeatable return. Rocq verifies the general argument, two short samples and the final 3,197 trips from a specified input. **The two full-length calculations still need kernel verification.** This repository makes no claim of official removal from the holdout list.

```text
1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC
```

[#299 in the 25 December 2026 list](https://wiki.bbchallenge.org/w/images/a/a3/BB6_holdouts_465.txt) is a one-based position. Use the [transition table](machine.tm) to identify the machine across lists. The only undefined instruction is F reading 0.

![The 646 cells immediately to the left of the head match after 607,067,261 trips](verification/edge.svg)

## Reproduce the result

Clone this repository and run the two computational checks. Both run locally with Bash and a C++17 compiler. The commands require no downloaded data or saved simulator state.

```sh
git clone https://github.com/BGGBacioiuC/bb6-106785.git
cd bb6-106785
bash verify.sh replay
```

For a faster wall-clock check, run `bash verify.sh prefix` and `bash verify.sh loop` in two terminals. They use independent temporary directories. Allow about 20–25 minutes for the prefix and 13–15 minutes for the loop on the development Mac. Speeds vary. **Both must pass.** An incomplete run is inconclusive.

| Command | What it checks |
|---|---|
| `bash verify.sh quick` | Python 3 and C++ compare inputs, check the first 4,096 trips of each run and the last 3,197 trips from a specified input, reject a shortened edge and test the tile interpreter against literal steps. |
| `bash verify.sh prefix` | [From blank](check/reachcheck.cpp), enter the first stream at step 10,006,816 and reach the specified 646 bits after 1,073,741,824 trips. |
| `bash verify.sh loop` | [With only the edge supplied](check/isolate.cpp), complete 607,067,261 more trips without consulting hidden data and reproduce the same edge. |
| `bash verify.sh rocq` | Rebuild the [Rocq files](proof) and recheck them with `coqchk`. Tested with Coq 8.20.1. The conclusion has two explicit premises. |

For a review, start with the [induction argument](ARGUMENT.md), then inspect the [verification record](verification/README.md). Anyone checking this independently is particularly encouraged to compare the C++ stream operations with [Trip299.v](proof/Trip299.v).

## Why a finite return is enough

The head enters a stream in C. An entire trip across it puts `10` in front of the same stream and returns to the preceding cell in D. The proof covers any number of groups made of `10110` and `10111` followed by `101110`, then a fixed [161-bit ending](proof/Stream299.v) and blank tape.

The part left of the stream behaves irregularly. The loop checker keeps just the [646 cells](check/edge646.bits) immediately to the left of the head and treats everything farther left as unknown. It also hides the entire old stream. The only information available about that stream is the proved trip rule. The checker can examine new words that the machine adds during the loop.

| At a C entry | Trips since the initial entry | Head coordinate | Stream cells before the fixed ending |
|---|---:|---:|---:|
| First matching edge | 1,073,741,824 | 872,209,121 | 1,275,277,031 |
| Return | 1,680,809,085 | 1,365,380,849 | 1,996,239,825 |
| Increase | 607,067,261 | 493,171,728 | 720,962,794 |

At the return, C sees another valid stream and has exactly the same 646 cells on its left. Discard the extra information and repeat. Every repetition takes a positive number of Turing machine transitions. This rules out a first halt if the finite checks are correct. Nothing requires the entire tape to repeat, and we do not claim a shortest period.

## Formal status

[`candidate_criterion`](proof/Candidate299.v) proves the following implication in the standalone machine model.

```coq
reaches_edge edge646 = true ->
closes_edge edge646 = true ->
~ halts tm299
```

[`replay_sound`](proof/Witness299.v) proves the same statement for any supplied word. The two premises above are computations in Rocq. The [kernel transcript](verification/rocq.txt) covers the blank-tape setup, the unbounded stream rule, the soundness of the checker and the first 4,096 visits of each calculation. The C++ programs evaluated the long runs separately. The kernel does not import their answers. A closed assumptions report for an implication leaves its premises to be proved.

[Links299.v](proof/Links299.v) gives another way to finish. Both runs have the same [597-cell input](check/gate597.bits) 3,197 trips before their recorded ends. Rocq checks the whole path from that input to the 646-cell edge, for every allowed hidden continuation. The two paths **into** the 597-cell input still need formal verification. See the [split calculation](ARGUMENT.md#6-checking-the-common-ending).

The optional [BusyCoq bridge](busycoq/README.md) derives the same implication for the upstream blank-tape definition and checks the transition table. [Its transcript](verification/busycoq.txt) shows both outstanding premises.

## Credit and related work

Developed by BGGBacioiuC with AI assistance. The method extends our [BB Return Decider](https://github.com/BGGBacioiuC/bb-return-decider) and earlier returns for [#403](https://github.com/BGGBacioiuC/bb6-151599-returns/tree/main/151599) and [#231 and #254](https://github.com/BGGBacioiuC/bb6-81504-92364). The general tool expects a repeating block on one side. This machine needed a separate checker for a stream of mixed words.

* [Busy Beaver Explorer’s analysis of 106785](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/tree/e40ea221858400954a5cfb741551f53dd44e4f31/holdouts/1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC) describes the two-cell translation, stream grammar, return rules and ways that a locally plausible substitute stream can lead to a halt. [PR #1123](https://github.com/fractal-geometry-explorer/busy-beaver-explorer/pull/1123) reports a long finite run.
* [SerbianKnifeFight’s ShiftLoop, BusyCoq PR #168](https://github.com/ccz181078/busycoq/pull/168), for machine 64598, inspired the treatment of a shifted far side and an isolated return. That machine shifts a left stream by five cells. This one shifts a right stream by two.
* The crossing-history machinery and C++ tile interpreter come from [BB Return Decider at fa33b5f](https://github.com/BGGBacioiuC/bb-return-decider/tree/fa33b5f0ed8d81a386592ee0b30f33ef52489724). This work makes no claim of priority.
