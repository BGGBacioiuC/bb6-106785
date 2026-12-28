# Why the return can be repeated

> This page describes the earlier 646-cell experiment. See the [complete 288-cell BusyCoq proof](certificate/README.md) for the unconditional theorem.

## 1. Machine and coordinate convention

We start with state A at cell 0 on a two-way infinite binary tape of zeros. A transition gives the symbol to write, direction, and next state. A dash denotes an undefined transition. A trip is a whole visit to the compressed stream followed by ordinary work until the next designated C entry. Trip 0 is the entry at raw step 10,006,816.

| State | Read 0 | Read 1 |
|---|---|---|
| A | 1RB | 1LD |
| B | 1RC | 0RC |
| C | 1LD | 0RE |
| D | 0LB | 0LA |
| E | 0RF | 1LA |
| F | — | 1RC |

The [literal table](machine.tm) is parsed in [Code.v](proof/Code.v). The [boot proof](proof/Reach299.v) checks the specialized lookup against it for every state and symbol. A successful visit contains only defined steps. A halt cannot occur between its endpoints.

## 2. A rule for the entire stream

Write the three words in increasing tape order.

| Token | Word | Additional transitions on the trip |
|---|---|---:|
| U | `10110` | 36 |
| V | `10111` | 38 |
| Z | `101110` | 38 |

Let `E` be the fixed 161-bit word `ending` in [Stream299.v](proof/Stream299.v). Let `W` consist of zero or more groups of the form `(U|V)* Z`. Equivalently, W is empty or ends in Z. Use the same letter for a token sequence and its binary encoding where the meaning is clear.

At a cut immediately to the left of `W E`, a head in C scanning rightward into the first cell executes this transformation. The arrows below specify which cell beside the cut is scanned. They do not specify a transition.

```text
arbitrary left   C>   W E 00...     ⇒     arbitrary left   <D   10 W E 00...
```

The result has the head one position left of its initial cell. That cell has not yet been read by this trip. The elapsed time is `1131 + 36·#U + 38·(#V + #Z)`. The proofs `shifted_round` and `visit299` check the ending and all nine adjacent-token cases by crossing histories, then compose them by induction. A U or V need not support a standalone trip. The proof uses the entire group and its ending.

## 3. The two finite checks

Let `P` be the set of configurations with the following properties.

* The state is C at the first cell of a valid stream.
* The 646 cells immediately left of the head equal [the recorded word](check/edge646.bits) in increasing coordinate order.
* Anything farther left is allowed. All valid streams are allowed, including zero groups.

The left list in Rocq is stored nearest cell first, so `edge646` is the reverse of the text file. The quick test checks the reversal explicitly.

**Reachability.** The prefix check starts at blank A. It reads the 161-bit ending from the boot configuration, checks zero padding, then runs 1,073,741,824 trips. It must finish in P. It receives no intermediate checkpoint.

**Closure.** The loop check starts with exactly the 646 cells of P, no other known left cells, and an empty stack of explicit tokens. Initially it knows nothing about the old stream except its membership in the language. It must make 607,067,261 trips, fail if it needs hidden data, and finish in P again. The old stream need never be inspected beyond applying the general trip rule.

The checkers store the irregular region as packed binary cells. At a C entry they append `10` to that region and put the head in D at the preceding cell. All other movement uses the original table. The [tile cache](check/overlap.hpp) simulates bounded intervals of at most 15 cells, recording the exact state, movement, writes and read extent. Missing transitions, cycles within a tile and exhausted budgets cause the surrounding checker to reject the attempted replay.

New complete groups at the right edge of the explicit interval may be folded onto the stream. If the head reaches that boundary in a state other than C, the next known group is exposed again. Unpacking an unavailable group fails. Clipping old data can cause failure, but never supplies a guessed bit. The group operations only change representation. [Frames299.v](proof/Frames299.v) proves that property for the formal implementation.

The ordinary gap is 64 cells. After three consecutive trips with more than 20,000 local moves the checker widens the interval on which it looks for groups. The gap resets on a short trip. This choice affects where compression is attempted. It cannot authorize a transition. A fixed gap could leave so much tape explicit that a clipped run failed. The published formal checker includes the adaptive choice.

## 4. Induction

The two checks establish a path from blank into P and a positive path from every member of P back into P. At each return the newly added groups followed by the old stream still belong to the same language. All additional cells on the left can be forgotten. The next iteration has exactly the same preconditions.

For any proposed halting time, enough repetitions would provide a defined run longer than that time. Determinism rules this out. This reasoning is formalized by `infinite` in [Tape.v](proof/Tape.v) and `replay_sound` in [Witness299.v](proof/Witness299.v).

The gains also agree geometrically. In one return the cut moves 493,171,728 cells and the stream before the fixed ending gains 720,962,794 cells. Their sum is 1,214,134,522, twice the number of trips. Equality of the 646 bits by itself would be insufficient without the checks on what was read and the stream language.

## 5. What remains to formalize

The C++ programs and Rocq definitions are separate implementations. The C++ replay uses large rolling buffers. The formal evaluator weakens the context every 4,096 trips, keeping at most 8,192 left cells and 256 complete groups. It uses 262,144 batches for the prefix and 148,209 batches plus 3,197 trips for the return. The finite computations `reaches_edge edge646` and `closes_edge edge646` need to be discharged in the kernel for an unconditional Rocq result. The [BusyCoq bridge](busycoq/README.md) carries this conditional statement into BusyCoq’s blank-tape model. Both premises remain explicit there too.

## 6. Checking the common ending

The calculation admits another split. In both traces, 3,197 trips before the end, the head is in C with the same [597 cells](check/gate597.bits) immediately to the left. No explicit right tokens are needed to check the remaining trips.

| Path | Trips to the 597 cells | Final trips | Total |
|---|---:|---:|---:|
| From the initial C entry | 1,073,738,627 | 3,197 | 1,073,741,824 |
| From the isolated 646 cells | 607,064,064 | 3,197 | 607,067,261 |

In [Links299.v](proof/Links299.v), `tail_progress299` proves that every configuration matching that 597-cell input makes positive progress to the 646-cell edge. It uses no premise about the earlier run. The two unverified parts are now a path from the initial entry to the 597 cells and a path from the 646 cells to the 597 cells. This gives an alternative sufficient condition for non-halting.

To check distinct parts separately, prove `connects299 a b` for each pair of successive frames. Such a proof must cover **every** hidden continuation of its input. The output of one proof must satisfy the exact input required by the next. The lemma `compose299` joins consecutive proofs. This lets an independently checked segment supply a part of either path. A recorded intermediate state alone cannot establish a connection.
