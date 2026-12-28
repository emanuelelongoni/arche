#!/usr/bin/env python3
"""Compare the marble calendar of Ravenna with the calculation, and the table of Verona with the moon.

stone.json is the reading of the stone from the photograph stone.jpg, made by a fresh Opus 5.6 agent that saw the
nineteen wedges in a shuffled order and was told neither what the stone is for nor what the numbers should be.
G stands for the stone's sign for six. The dates and rules themselves are certified in Lean:
lean/Arche/Developments/TheFourteenthDay/Calendar.lean
"""
import json, math, pathlib, re

M14 = [36, 25, 44, 33, 22, 41, 30, 49, 38, 27, 46, 35, 24, 43, 32, 21, 40, 29, 48]  # days counted from 0 March
JEWS = [11, 30, 19, 8, 27, 16, 5, 24, 13, 2, 21, 10, 29, 18, 7, 26]                 # March 328 to 343, as restored


def easter(y):
    p = M14[y % 19]
    return p, p + 7 - (365 * y + y // 4 + p) % 7


def show(d):
    return f'{d} March' if d <= 31 else f'{d - 31} April'


def roman(s):
    return sum({'I': 1, 'V': 5, 'X': 10, 'G': 6}[c] for c in s)


def day(t):
    """'XG K MAI' to a day of spring."""
    m = re.match(r'^(PD|PR|[IVXG]+)?\s*(KL?|ID|NON?|N)\s*(AP|M)', t.replace('?', '').strip())
    if not m:
        return None
    n, mark, month = m.groups()
    base = (31 if month == 'AP' else 61) + {'K': 1, 'I': 13, 'N': 5}[mark[0]]
    return base + 1 - (1 if n is None else 2 if n in ('PD', 'PR') else roman(n))


def stone():
    rows = json.loads((pathlib.Path(__file__).parent / 'stone.json').read_text())['wedges']
    same, other = 0, []
    for i, r in enumerate(rows):
        want = [('moon14', M14[i])]
        for c in range(5):
            p, e = easter(532 + i + 19 * c)
            want += [(f'pas{c + 1}', e), (f'lu{c + 1}', 14 + e - p)]
        for k, w in want:
            if k.startswith('lu'):
                d = re.sub(r'^LV?\s*|[^IVXG ]', '', r[k]).strip()
                got = roman(d) if d else None
            else:
                got = day(r[k])
            if got == w:
                same += 1
            else:
                other.append((i + 1, k, r[k], w if k.startswith('lu') else show(w)))
    print(f'Ravenna: {same} of {same + len(other)} readings agree with the calculation')
    for o in other:
        print('   wedge %d, %s: read "%s", calculated %s' % o)


def full_moon(k):
    """Julian day (dynamical time) of a full moon, Meeus, Astronomical Algorithms, ch. 49, main terms."""
    T, r, s = k / 1236.85, math.radians, math.sin
    E = 1 - 0.002516 * T
    M, L = r(2.5534 + 29.1053567 * k), r(201.5643 + 385.81693528 * k + 0.0107582 * T * T)
    F = r(160.7108 + 390.67050284 * k - 0.0016118 * T * T)
    return (2451550.09766 + 29.530588861 * k + 0.00015437 * T * T - 0.40614 * s(L) + 0.17302 * E * s(M)
            + 0.01614 * s(2 * L) + 0.01043 * s(2 * F) + 0.00734 * E * s(L - M) - 0.00515 * E * s(L + M)
            + 0.00209 * E * E * s(2 * M) - 0.00111 * s(L - 2 * F))


def moons():
    """The day of March of the full moon nearest to each date of JEWS, at Antioch."""
    out = []
    for y, d in zip(range(328, 344), JEWS):
        u = (y - 1000) / 100
        delta = (1574.2 - 556.01 * u + 71.23472 * u * u) / 86400
        zero = 365 * y + y // 4 + 1721117
        k = round((y + 0.2 - 2000) * 12.3685)
        t = min((full_moon(j + .5) - delta + 36.2 / 360 + .5 - zero for j in range(k - 2, k + 3)), key=lambda t: abs(t - d))
        out.append(int(t))
    return out


def verona():
    print('Verona: Jewish dates (Schwartz), and the full moon of the same days at Antioch')
    gaps = []
    for y, d, t in zip(range(328, 344), JEWS, moons()):
        gaps.append(t - d)
        print(f'   {y}: {show(d):>8}, full moon on {t} March, {t - d} later')
    print(f'   the moon was full between {min(gaps)} and {max(gaps)} days after the date')


if __name__ == '__main__':
    stone()
    verona()
