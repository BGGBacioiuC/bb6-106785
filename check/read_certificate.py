"""Decode the literal words and trip counts used by the Rocq files.

This is a convenience for the independent C++ run. Rocq never uses
the output of this program.
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / 'certificate'
MACHINE = '1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parse():
    engine = (CERT / 'BB6StreamEngine.v').read_text()
    top = (CERT / 'BB6Stream.v').read_text()
    require((ROOT / 'machine.tm').read_text().strip() == MACHINE, 'table')
    for s in (engine, top):
        require(s.count('TM_from_str "' + MACHINE + '"') == 1, 'table in proof')
    for s in ('Definition width := 12.', 'Definition chunk t := trim (play t 4095).',
              'Definition replay t n j := run (chunk t) (play t j) n.'):
        require(s in engine, 'engine parameters')
    words = {}
    for key, text in re.findall(r'Definition (w\d\d) := blocks \[([\s\d;]+)\]%uint63\.', engine):
        cells = [int(x) for x in text.split(';')]
        require(key not in words and all(0 <= v < 4096 for v in cells), 'block')
        words[key] = ''.join(f'{v:012b}'[::-1] for v in cells)
    require(len(words) == 26 and len(words['w03']) == 288, 'word list')

    t = 0
    before = 'initial'
    rows = []
    for i in range(27):
        source = (CERT / f'BB6StreamTrace{i:02d}.v').read_text() if i else top
        matches = re.findall(
            r'\bsection (\d+|\(\d+\+\d+\)) (\d+) (initial|w\d\d) (w\d\d) = true\.', source)
        require(len(matches) == 1, 'section formula')
        n, j, x, y = matches[0]
        require(x == before and y == (f'w{i+1:02d}' if i < 26 else 'w03'), 'links')
        batches = sum(map(int, n.strip('()').split('+')))
        require(0 <= int(j) < 4096, 'extra trips')
        t += 4096 * batches + int(j) + 2
        before = y
        rows.append((t, words[y]))
    require(rows[2][0] == 43056149 and t-rows[2][0] == 607067261, 'period')
    require(rows[2][1] == rows[-1][1], 'checkpoint')
    return rows


if __name__ == '__main__':
    for trip, bits in parse():
        print(trip, bits)
