#!/usr/bin/env python3
"""Compare the inputs of the two C++ checks with the Rocq definitions."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]

def require(value, message):
    if not value:
        raise SystemExit("FAIL  " + message)

def extract(pattern, s):
    m = re.search(pattern, s, re.S)
    require(m, "absent definition " + pattern)
    return m[1]

def bits(name, s):
    definition = extract(r"Definition " + name + r" : [^=]+:= \[(.*?)\]\.", s)
    fields = [t.strip() for t in definition.split(";")]
    require(set(fields) <= {"true", "false"}, name + " is not a literal word")
    return "".join("1" if t == "true" else "0" for t in fields)

def text(path):
    return (root/path).read_text(encoding="utf-8")

machine = text("machine.tm").strip()
edge = text("check/edge646.bits").strip()
require(machine == "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC", "table")
require(len(edge)==646 and set(edge) <= set("01"), "646-bit word")
stream = text("proof/Stream299.v")
instance = text("proof/Candidate299.v")
prefix = text("check/reachcheck.cpp")
loop = text("check/isolate.cpp")
require(extract(r'Definition tm299 : Table := parse "([^"]+)"', stream) == machine, "Rocq table")
require(bits("edge646", instance)[::-1] == edge, "the two edge representations disagree")
ending = bits("ending", stream)
require(len(ending)==161 and extract(r'string seed="([01]+)"', prefix)==ending, "stream ending")
for c,n in [(prefix,1073741824), (loop,607067261)]:
    require(extract(r'engine\("([^"]+)"\)', c)==machine,"C++ table")
    require(int(extract(r"constexpr u64 period=(\d+)",c))==n, "trip count")
    require("constexpr i64 margin=646;" in c, "left width")
for which, field in enumerate(("bits", "move", "next")):
    literal = extract(r"const int "+field+r"\[\]=\{([^}]+)\}",prefix)
    values = list(map(int,literal.split(",")))
    require(len(values)==12,"number of transitions")
    for j in range(12):
        start = 7*(j//2)+3*(j%2)
        rule = machine[start:start+3]
        if rule == "---":
            require(j == 10 and "k!=10" in prefix, "halt")
        else:
            require(values[j] == (int(rule[0]), 1 if rule[1]=="R" else -1, ord(rule[2])-65)[which],
                    "literal boot table differs at row "+str(j))
require(262144*4096 == 1073741824 and 148209*4096+3197 == 607067261, "batch lengths")
gate = text("check/gate597.bits").strip()
require(len(gate)==597 and set(gate) <= set("01"), "597-bit word")
require(bits("gate597", text("proof/Links299.v"))[::-1] == gate, "shared tail input")
require(262143*4096 + 899 + 3197 == 1073741824, "prefix split")
require(493171728+720962794 == 2*607067261, "displacements")
print("PASS  Table, boot rules, stream ending, 646-bit edge, 597-bit tail input and counts agree")
