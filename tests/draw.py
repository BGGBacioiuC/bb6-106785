#!/usr/bin/env python3
"""Regenerate the two raw tape strips from recorded boundary data."""
from pathlib import Path
import csv
root = Path(__file__).resolve().parents[1]
with (root/"verification/edges.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
words = [v["bits_left_to_right"] for v in rows]
if words != [(root/"check/edge646.bits").read_text().strip()]*2 or len(words[0]) != 646:
    raise SystemExit("Incorrect edge data")
s = ['''<svg xmlns="http://www.w3.org/2000/svg" width="1184" height="608" viewBox="0 0 1184 608" role="img" aria-labelledby="title description">
<title id="title">Machine 106785 returns to the same 646-cell boundary in C</title>
<desc id="description">Two identical tape strips, each wrapped into 19 rows of 34 cells. The head advances 493,171,728 cells in 607,067,261 trips.</desc>
<rect width="1184" height="608" rx="18" fill="#101d26"/>
<g font-family="Helvetica,Arial,sans-serif" fill="#f3f5ef">
<text x="52" y="46" font-size="17" font-weight="bold" letter-spacing="2.1" fill="#55dfc2">BB(6)    /    MACHINE 106785    /    #299</text>
<text x="52" y="100" font-size="40" font-weight="bold">The same 646 cells after 607,067,261 trips</text>
<rect x="931" y="32" width="14" height="14" rx="2" fill="#52d9bd"/><text x="954" y="46" font-size="17">One</text>
<rect x="1023" y="32" width="14" height="14" rx="2" fill="#344c5b"/><text x="1046" y="46" font-size="17">Zero</text>
<path d="M52 128H1132 M52 505H1132" stroke="#37505a"/>
<path d="M564 337 h54 m-16 -16 l16 16 -16 16" stroke="#ffb163" stroke-width="5" fill="none" stroke-linecap="round" stroke-linejoin="round"/>''']
for j,row in enumerate(rows):
    x=52+604*j
    h=int(row["head"])
    s.append(f'<text x="{x}" y="167" font-size="23" font-weight="bold">Trip {int(row["trips"]):,}</text>')
    s.append(f'<text x="{x+476}" y="166" fill="#b9c9ce" text-anchor="end" font-size="17">C at cell {h:,}</text>')
    for i,c in enumerate(words[j]):
        color="#52d9bd" if c=="1" else "#344c5b"
        s.append(f'<rect x="{x+i%34*14}" y="{198+i//34*14}" width="12" height="12" rx="1" fill="{color}"/>')
s.append('''<text x="52" y="544" font-size="23" fill="#ffb163" font-weight="bold">Head shift +493,171,728</text>
<text x="656" y="544" font-size="23" fill="#ffb163" font-weight="bold">Stream growth +720,962,794 cells</text>
<text x="52" y="580" font-size="17" fill="#b9c9ce">Each panel shows the cells immediately left of the head, in tape order, wrapped at 34 cells per row.</text>
</g></svg>''')
(root/"verification/edge.svg").write_text("\n".join(s)+"\n")
