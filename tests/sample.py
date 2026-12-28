#!/usr/bin/env python3
"""Compare the first batch of each executable with the checked Rocq samples.
The complete replays build the unchanged source files. This test uses
temporary copies for shorter samples and the common 3197-trip ending.
"""
from pathlib import Path
import tempfile
import re
import subprocess
import os
from inputs import bits, instance, edge, root, require

def build(tmp, name, suffix, width=646, visits=4096):
    source = (root/"check"/(name+".cpp")).read_text()
    source, count = re.subn(r"constexpr u64 period=\d+;", f"constexpr u64 period={visits};", source)
    require(count==1, "sample length")
    source = source.replace("constexpr i64 margin=646;", f"constexpr i64 margin={width};")
    if width == 597:
        require("i=p-margin;i<p;" in source, "output slice")
        source = source.replace("i=p-margin;i<p;", "i=p-646;i<p;")
    head, sep, _ = source.partition('  check(q==2&&x==p&&edge(p)==initial,')
    require(sep, "check location")
    _, sep, tail = source.partition(' }catch(const std::exception&e)')
    require(sep, "error handler")
    end = '''  check(q==2 && x==p,"bad sample state");
  std::cout<<"RESULT "<<edge(p)<<std::endl;
  return 0;
'''
    new = tmp/(suffix+".cpp")
    exe = tmp/suffix
    new.write_text(head+end+sep+tail)
    subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", "-O3",
                    "-I"+str(root/"check"),str(new),"-o",str(exe)],check=True)
    return exe

with tempfile.TemporaryDirectory() as d:
    tmp = Path(d)
    source = root/"check/edge646.bits"
    for name,suffix in [("reachcheck","prefix4096"),("isolate","loop4096")]:
        expected = bits(suffix, instance)[::-1]
        exe = build(tmp,name,suffix)
        p = subprocess.run([str(exe),str(source)],capture_output=True,text=True,check=True)
        require(p.stdout.splitlines()[-1]=="RESULT "+expected, "wrong sample "+name)
        print("PASS  "+name+" matches the 4096-visit Rocq sample")
    # The leftmost of the 646 cells is really read during the first batch.
    short = tmp/"short.bits"
    short.write_text(edge[1:]+"\n")
    exe = build(tmp,"isolate","short",645)
    p = subprocess.run([str(exe),str(short)],capture_output=True,text=True)
    require(p.returncode==1 and "unknown cell on left" in p.stderr,
            "short frame did not fail at the left boundary")
    print("PASS  Removing the outer cell triggers the unknown-left guard")

    # Reconstruct the end of both runs from one smaller input.
    exe = build(tmp, "isolate", "common", width=597, visits=3197)
    p = subprocess.run([str(exe), str(root/"check/gate597.bits")],
                       capture_output=True, text=True, check=True)
    require(p.stdout.splitlines()[-1]=="RESULT "+edge, "shared tail gave a different edge")
    print("PASS  597 cells suffice for the last 3197 trips to the 646-cell edge")
