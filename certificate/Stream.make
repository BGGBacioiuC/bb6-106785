# Build in a fresh pinned BusyCoq verify/ directory.
# The certificates share the engine but do not depend on one another.
.DELETE_ON_ERROR:
.PHONY: engine proof full serial
ARGS := -Q . BusyCoq -Q BigInt BigInt
CC := coqc -q $(ARGS)
CHECK := coqchk -silent -bytecode-compiler yes $(ARGS)
NUM := 01 02 03 04 05 06 07 08 09 10 11 12 13 \
       14 15 16 17 18 19 20 21 22 23 24 25 26
TRACES := $(addprefix BB6StreamTrace,$(NUM))

BB6StreamEngine.vo: BB6StreamEngine.v Individual62.vo
	$(CC) $<
BB6StreamTrace%.vo: BB6StreamTrace%.v BB6StreamEngine.vo
	$(CC) $<
BB6Stream.vo: BB6Stream.v BB6StreamEngine.vo $(addsuffix .vo,$(TRACES))
	$(CC) $<
Statement106785.vo: Statement106785.v BB6Stream.vo
	$(CC) $<
S2Core.vo: S2Core.v Individual62.vo Enumerate62Proof.vo
	$(CC) $<
BB6Increment.vo: BB6Increment.v S2Core.vo
	$(CC) $<
BB6Holdouts.vo: BB6Holdouts.v BB6Increment.vo
	$(CC) $<
Stage106785.vo: Stage106785.v Statement106785.vo BB6Holdouts.vo
	$(CC) $<

Controls106785.vo: Controls106785.v BB6StreamEngine.vo
	$(CC) $<
engine: Controls106785.vo
	$(CHECK) BusyCoq.Controls106785
proof: Stage106785.vo
serial: proof
	$(CHECK) BusyCoq.Stage106785

# Each branch is checked recursively. Only after every branch passes do
# we check the three joins without replaying those same branches again.
%.checked: %.vo
	$(CHECK) BusyCoq.$*
	@touch $@
full: proof BB6Holdouts.checked $(addsuffix .checked,$(TRACES))
	$(CHECK) -norec BusyCoq.BB6Stream
	$(CHECK) -norec BusyCoq.Statement106785
	$(CHECK) -norec BusyCoq.Stage106785
