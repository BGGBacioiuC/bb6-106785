# Check the BusyCoq statement

> This page describes the earlier 646-cell experiment. See the [complete 288-cell BusyCoq proof](../certificate/README.md) for the unconditional theorem.

The optional [bridge](BusyBridge.v) translates the standalone model to BusyCoq. [M106785.v](M106785.v) checks the literal table and derives the following two conditional theorems.

* `M106785.nonhalt_if` concludes `~ BI.halts M106785.tm BI.c0`.
* `M106785.subtree_if` concludes `BE.subtree_known M106785.tm`.

Both require `reaches_edge edge646 = true` and `closes_edge edge646 = true`. No C++ output enters these proofs. The [build record](../verification/busycoq.txt) displays both statements and assumption checks.

An alternative theorem, `M106785.links_if`, uses the two connections described in [Links299.v](../proof/Links299.v). They can be proved in independent segments using `compose299`. The last 3,197 trips from the specified 597 cells are already checked by the kernel.

## Rebuild

Use Coq 8.20.1 with the same environment for both builds. Run the following in the root of this repository with Git, Make, and Bash. The clone goes into a sibling directory. The script accepts an absolute path to the compiled `verify` directory.

```sh
git clone https://github.com/ccz181078/busycoq.git ../busycoq-for-106785
git -C ../busycoq-for-106785 checkout --detach 88c1f482e40477cbe17c6584b216440f6ae2b7c6
export BUSYCOQ="$(cd ../busycoq-for-106785/verify && pwd)"
make -C "$BUSYCOQ" Makefile.coq
make -C "$BUSYCOQ" -f Makefile.coq -j1 Individual62.vo Enumerate62Proof.vo
bash busycoq/verify.sh
```

The script compiles the standalone modules and the bridge in a fresh temporary directory. It calls `coqchk -silent -bytecode-compiler yes` on `M106785` and its dependencies. The BigInt load path remapping warning is expected. Successful completion verifies the implication only. A complete formal submission still needs both full computations.
