# How to check machine 106785

[BB6Stream.v](BB6Stream.v) joins every segment and states the result in BusyCoq's own model.

```coq
M106785.nonhalt : ~ halts M106785.tm c0
```

Read [Statement106785.v](Statement106785.v) for the application to the literal table and an explicit blank tape. It checks all twelve entries against a second, hand-written table. The only undefined transition is F reading zero.

## Rebuild

From the repository root, use Coq 8.20.1 with the native compiler, Bash, Make, Git, tar and either `shasum` or `sha256sum`.

```sh
# Compile the complete theorem and both statement audits.
JOBS=2 bash verify.sh proof

# Alternatively, compile and also replay the proofs with coqchk.
JOBS=2 bash verify.sh full
```

Each invocation starts fresh. Pick one mode per build. The [driver](verify.sh) checks [source hashes](SHA256SUMS), fetches BusyCoq [88c1f48](https://github.com/ccz181078/busycoq/commit/88c1f482e40477cbe17c6584b216440f6ae2b7c6) and extracts its `verify/` sources into a temporary directory. To work offline, set `BUSYCOQ_REPO` to a local Git checkout containing that commit. It uses `git archive`, so local changes and saved proof objects are excluded.

The [makefile](Stream.make) supports four targets.

| Mode | Scope |
|---|---|
| `engine` | Build and recursively check the stream laws, block interpreter and induction criterion, plus [seven short controls](Controls106785.v). This skips the long calculations. |
| `proof` | Compile the full proof, the statement audit and the application to the holdout list. |
| `full` | Also run `coqchk` recursively on all 26 independent segment modules and on `BB6Holdouts`. After those checks pass, check the join and the two audits with `-norec` to avoid repeating the same work. |
| `serial` | Compile everything, then run one recursive `coqchk` from `Stage106785` through all dependencies. The final replay is single-threaded. |

The segment files use BusyCoq's `native_check_eq` for conversion at `Qed`. The separate Coq 8.20.1 checker uses the VM with `-bytecode-compiler yes`. A warning about falling back to VM conversion during this second pass is expected. `Print Assumptions` on the machine theorem lists the primitive 63-bit integer and array operations used by the computation. There is no user-supplied axiom for the return, a simulation, or the holdout list.

For a short test, run `bash verify.sh engine`. The correct first link succeeds at 8,915 trips. Moving the trip count by one in either direction, requesting a different word or removing the input makes the test fail as expected. A further 65,536-trip test runs from the 288-cell checkpoint. Keeping only the nearest 228 cells fails that same test. This is a check of the guard, with no claim that 288 is minimal.

## Why this proves non-halting

A checkpoint fixes a prefix of the left tape, the control state C facing right, and a property of the right tape. The actual right tape can change between visits. A cycle in these checkpoints suffices if each link advances the machine by at least one transition for **every** tape satisfying its starting conditions.

1. **Enter from blank.** The `boot` lemma in [BB6StreamEngine.v](BB6StreamEngine.v) checks the first 416 individual transitions. The right tape is `101110` followed by zeros. The `ending_good` lemma establishes its stream property.
2. **Cross the right side.** The first clause of `good r` says that entering `r` in C returns in D facing left with `10` prepended to `r`. The other clause controls successive F, B and E entries. Together they let `wordU`, `wordV` and `wordZ` prepend `10110`, `10111` and `101110` to any such stream. The rule applies at any depth.
3. **Work near the head.** The `audited` lemma checks the table of block exits for all six states, both directions, and all words of at most 12 bits. Each usable entry agrees with literal machine steps. An invalid exit, a request beyond the known cells, or exhausted fuel causes the checker to reject. Every 4,096 trips the checker discards distant blocks. A discarded right suffix retains a recognition state with a proved meaning.
4. **Join the links.** The final trip of each segment checks individual cells so that the target cut can fall inside a block. The lemma `section_ok` turns a successful Boolean check into a positive-length path from every matching input to a matching output. An input may have arbitrary cells beyond the supplied left prefix and any right tape satisfying `good`. Thus no hidden tape is silently passed to the next segment.
5. **Repeat.** The `prefix` proof reaches `w03`. The `period` proof sends any configuration covered by `w03` back into that same set. The `criterion` lemma applies BusyCoq's `progress_nonhalt`. This rules out a halt even though the full tape need never repeat.

The engine stores the left cells nearest first, with bit 0 of each integer closest to the head within that block. The first 8,915 trips are checked directly in `early`. The other 26 links are in `BB6StreamTrace01.v` through `BB6StreamTrace26.v`. A section with parameters `n` and `j` performs `4096 × n + j + 2` trips, counting the last trip on individual cells.

| Checkpoint | Trips from step 416 | Left prefix | Role |
|---|---:|---:|---|
| `w01` | 8,915 | 336 cells | First join |
| `w03` | 43,056,149 | 288 cells | Start of the loop |
| `w03` | 650,123,410 | 288 cells | Return after 607,067,261 trips |

The counts describe the certificate's stream crossings. They are not raw Turing-machine step counts. The non-halting theorem needs only strict progress along each link.

## Effect on the holdout list

[Stage106785.v](Stage106785.v) locates the literal string at zero-based index 287 of [this specific 449-entry list](https://github.com/ccz181078/busycoq/blob/88c1f482e40477cbe17c6584b216440f6ae2b7c6/verify/BB6Holdouts.v#L295). BusyCoq's `forever` turns the individual non-halting proof into `Known` for the whole subtree. Every completion agrees on all the defined transitions of the original run.

The filtered list has 448 entries. The application preserves the separate `IncrementDecided` premise. It takes the existing Stage 2 implication as an input and leaves the other entries to be proved. The machine theorem itself depends on none of those other decisions.

## Separate computation

`bash verify.sh replay288` decodes the words from the source with [read_certificate.py](../check/read_certificate.py) and runs [return288.cpp](../check/return288.cpp) against each segment from scratch. It uses the original C++ overlap interpreter and a stack of words. The Rocq files import no output from those programs.

The [earlier 646-cell calculation](../ARGUMENT.md) used a later starting point and the same period. Its conditional theorem remains available as a separate experiment.
