"""Plot the actual w03 checkpoint and the link counts in the certificate."""
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'check'))
from read_certificate import parse  # noqa: E402

rows = parse()
prefix, cells = rows[2]
period = rows[-1][0] - prefix
image = ET.Element('svg', xmlns='http://www.w3.org/2000/svg', width='1200', height='620',
                   viewBox='0 0 1200 620', role='img', **{'aria-labelledby': 'title desc'})
ET.SubElement(image, 'title', id='title').text = 'The 288-cell return of BB(6) machine 106785'
ET.SubElement(image, 'desc', id='desc').text = (
    f'After {prefix:,} trips, the 288 cells on the left are as shown, nearest first. '
    f'After {period:,} more trips, the same cells recur in state C facing a valid stream. '
    'The proof works for arbitrary older cells on the left.')

ink, muted, mint, gold = '#edf4f6', '#adbfcd', '#50e1bf', '#ffc771'
background, line, off = '#101b26', '#3b5060', '#334959'


def box(x, y, w, h, color, radius=0):
    ET.SubElement(image, 'rect', x=str(x), y=str(y), width=str(w), height=str(h),
                  rx=str(radius), fill=color)


def text(x, y, label, size, color=ink, bold=False, mono=False, anchor='start'):
    style = {'font-family': 'Menlo,Consolas,monospace' if mono else 'Helvetica,Arial,sans-serif',
             'font-size': str(size), 'font-weight': '700' if bold else '400',
             'text-anchor': anchor, 'fill': color}
    ET.SubElement(image, 'text', x=str(x), y=str(y), **style).text = label


def path(d, color=line, width=2):
    ET.SubElement(image, 'path', d=d, fill='none', stroke=color,
                  **{'stroke-width': str(width), 'stroke-linecap': 'round',
                     'stroke-linejoin': 'round'})


box(0, 0, 1200, 620, background, 18)
text(48, 47, 'BUSY BEAVER   /   BB(6)   /   MACHINE 106785', 19, mint, True, True)
text(1152, 47, '#299', 24, muted, True, True, 'end')
text(46, 111, 'The 288-cell return', 52, ink, True)
path('M48 143H1152 M48 532H1152 M618 175V500', line, 1)
text(48, 193, 'Cells to the left of the head', 25, ink, True)
for color, label, x in [(mint, '1', 458), (off, '0', 523)]:
    box(x, 176, 16, 16, color, 3)
    text(x+23, 191, label, 19, ink, True, True)

for i, bit in enumerate(cells):
    row, col = divmod(i, 24)
    if col == 0:
        text(89, 234+20*row, str(i+1), 15, muted, False, True, 'end')
    box(104+19*col+10*(col//12), 220+20*row, 16, 17, mint if bit == '1' else off, 2)
text(48, 498, 'Read each row left to right, nearest cell first.', 20, muted)

text(665, 193, 'State A on a blank tape', 25, ink, True)
path('M677 213V274 M670 267L677 274L684 267', muted, 2)
text(704, 234, '416 steps to enter the stream in C', 20, muted)
text(704, 266, f'{prefix:,} trips to the checkpoint', 20, muted)
box(661, 298, 396, 90, '#15393d', 12)
text(685, 334, 'C faces a valid stream', 24, mint, True)
text(685, 366, 'The 288 cells match the grid.', 20, ink)
path('M677 389V462Q677 482 697 482H1098Q1118 482 1118 462V363'
     'Q1118 343 1098 343H1065 M1073 335L1065 343L1073 351', gold, 3)
text(702, 431, f'{period:,} more trips', 26, gold, True)
text(702, 461, 'The same conditions hold again.', 20, muted)
text(48, 584, 'Each trip makes progress. The rest of the tape can change.', 24, ink, True)
text(1152, 584, 'BGGBacioiuC', 18, muted, False, True, 'end')

ET.indent(image)
ET.ElementTree(image).write(ROOT / 'verification' / 'cycle.svg', encoding='utf-8')
