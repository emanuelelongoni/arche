#!/usr/bin/env python3
"""Draw the figures that the lane "fields" adds when it raises older readings, into library/developments/<id>/figures/.

    python3 tools/reading_figures_raise_fields.py [reading name ...]

The classes are those of web/DESIGN.md, as in reading_figures_fields.py, whose strokes are used here. Large pictures are 720 wide.
"""
import sys

from reading_figures_fields import ROOT, arrow, dot, path, text


def save(reading, name, width, height, parts):
    f = ROOT / "library/developments" / reading / "figures" / f"{name}.svg"
    f.write_text(f'<svg class="fig" viewBox="0 0 {width} {height}" aria-hidden="true" xmlns="http://www.w3.org/2000/svg">\n' + "\n".join(parts) + "\n</svg>\n", encoding="utf-8")


def inside(p, q, half_w, half_h):
    """The part of the line through p and q (in units) within the box around 0, or None."""
    d = (q[0] - p[0], q[1] - p[1])
    lo, hi = -1e9, 1e9
    for k, half in ((0, half_w), (1, half_h)):
        if not d[k]:
            if abs(p[k]) > half:
                return None
            continue
        a, b = sorted(((-half - p[k]) / d[k], (half - p[k]) / d[k]))
        lo, hi = max(lo, a), min(hi, b)
    return [(p[0] + t * d[0], p[1] + t * d[1]) for t in (lo, hi)] if lo < hi else None


def room_to_divide():
    """Multiplication by 1 + √2 on the numbers x + y√2, drawn as points (x, y)."""
    unit, cy, half_w, half_h = 62, 170, 2.5, 2.4
    times = lambda x, y: (x + 2 * y, x + y)
    parts = []
    for cx, image in ((175, False), (545, True)):
        at = lambda p: (cx + unit * p[0], cy - unit * p[1])
        for k in range(-3, 4):
            for line in (((k, -1), (k, 1)), ((-1, k), (1, k))):
                seen = inside(*line, half_w, half_h)
                if seen:
                    parts.append(path("h", *map(at, seen)))
        if image:
            for k in range(-9, 10):
                for line in (((k, -1), (k, 1)), ((-1, k), (1, k))):
                    seen = inside(times(*line[0]), times(*line[1]), half_w, half_h)
                    if seen:
                        parts.append(path("l", *map(at, seen)))
        move = times if image else (lambda x, y: (x, y))
        steps = [move(0, 0), move(-1, 0), move(-1, 1)]
        parts += [f'<g style="stroke-width:3">{arrow(*at(steps[i]), *at(steps[i + 1]), 7)}</g>' for i in (0, 1)]
        for p, cls in (((0, 0), "c"), ((1, 0), "a"), ((0, 1), "a"), ((-1, 1), "b")):
            parts.append(dot(cls, *at(move(*p)), 7))
        names = [((1, 0), "a", 0, -16), ((0, 1), "a√2", 2, -16), ((-1, 1), "1", 16, 30)] if image else [((1, 0), "1", 16, 30), ((0, 1), "√2", 26, -12), ((-1, 1), "−1 + √2", -4, -16)]
        for p, name, dx, dy in names:
            x, y = at(move(*p))
            halo = ' style="font-size:26px;paint-order:stroke;stroke:var(--ground);stroke-width:6px"'
            parts.append(text(x + dx, y + dy, name.replace("a", '<tspan font-style="italic">a</tspan>')).replace("<text", "<text" + halo, 1))
    save("dev.fld.extensions.finite-domain.room-to-divide", "reach", 720, 330, parts)

    gaps()


def gaps():
    """The triplets p + qs + s² with s³ = 2 and real p, q that have no inverse: a line and one point, and no rational point on them."""
    unit, cx, cy, half_w, half_h, c = 80, 360, 165, 4.3, 1.9, 2 ** (1 / 3)
    at = lambda p: (cx + unit * p[0], cy - unit * p[1])
    parts = [path("h", at((-half_w, 0)), at((half_w, 0))), path("h", at((0, -half_h)), at((0, half_h)))]
    parts += [dot("b", *at((i, j)), 3) for i in range(-4, 5) for j in range(-1, 2)]
    line = inside((-c * c, 0), (-c * c - c, 1), half_w, half_h)
    parts.append(path("l", *map(at, line)).replace("<path", '<path style="stroke-width:2.5"'))
    parts.append(dot("a", *at((c * c, c)), 7))
    halo = ' style="font-size:26px;paint-order:stroke;stroke:var(--ground);stroke-width:6px"'
    for p, name, dx, dy in (((half_w, 0), "p", -6, 32), ((0, half_h), "q", 20, 14)):
        x, y = at(p)
        parts.append(text(x + dx, y + dy, f'<tspan font-style="italic">{name}</tspan>').replace("<text", "<text" + halo, 1))
    save("dev.fld.extensions.finite-domain.room-to-divide", "gaps", 720, 330, parts)


FIGURES = {"room-to-divide": room_to_divide}

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        FIGURES[name]()
