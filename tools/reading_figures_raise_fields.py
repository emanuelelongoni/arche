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


FIGURES = {"room-to-divide": room_to_divide}

if __name__ == "__main__":
    for name in sys.argv[1:] or FIGURES:
        FIGURES[name]()
