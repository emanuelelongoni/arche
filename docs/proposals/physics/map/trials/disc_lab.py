"""A virtual lab tried before it is built: how far apart are the tracks of a compact disc?

    python3 docs/proposals/physics/map/trials/disc_lab.py

A pointer shines through a piece of disc onto a wall. The bright spots of order m leave at angles a with
sin(a) = sin(tilt) + m * wavelength / tracks. The reader measures where they fall. Every instrument has faults
that the reader is not told. The script plays many readers with three plans and counts how often the true
distance lies within twice the error that each reader states. An honest plan reaches about 95 in 100.
All numbers are calculated. Nothing here is a measurement.
"""
import math
import random

WAVE = 650e-9  # metres, printed on the pointer; taken as exact
TRACKS = 1.6e-6  # metres, the value put in
READERS = 4000


def instrument(rng):
    """The faults: the disc is not quite square to the beam, and the ruler does not begin at the disc."""
    return {"tilt": math.radians(rng.gauss(0, 2)), "zero": rng.gauss(0, 0.004), "scatter": 0.001}


def spot(box, order, distance, rng):
    """Where the spot falls, from the straight beam, if the ruler says that the wall is at this distance."""
    angle = math.asin(math.sin(box["tilt"]) + order * WAVE / TRACKS)
    # Angles count from the line square to the disc, and the wall is square to the beam.
    return (distance + box["zero"]) * math.tan(angle - box["tilt"]) + rng.gauss(0, box["scatter"])


def mean(xs):
    return sum(xs) / len(xs)


def error(xs):
    return math.sqrt(sum((x - mean(xs)) ** 2 for x in xs) / (len(xs) - 1) / len(xs))


def slope(points):
    """Slope of the best line, and its error from the scatter about the line."""
    mx, my = mean([x for x, _ in points]), mean([y for _, y in points])
    sxx = sum((x - mx) ** 2 for x, _ in points)
    k = sum((x - mx) * (y - my) for x, y in points) / sxx
    rest = sum((y - my - k * (x - mx)) ** 2 for x, y in points)
    return k, math.sqrt(rest / (len(points) - 2) / sxx)


def tracks(tangent, wrong):
    """Distance of the tracks and its error, from the tangent of the angle of the first spot."""
    sine = tangent / math.sqrt(1 + tangent ** 2)
    return WAVE / sine, WAVE / sine * wrong / tangent / (1 + tangent ** 2)


def careless(box, rng):
    """Ten readings of one spot at one distance."""
    ys = [spot(box, 1, 0.2, rng) for _ in range(10)]
    return tracks(mean(ys) / 0.2, error(ys) / 0.2)


def one_side(box, rng):
    """Ten distances, one spot: the slope does not notice where the ruler begins."""
    return tracks(*slope([(x, spot(box, 1, x, rng)) for x in PLACES]))


def both_sides(box, rng):
    """The same with half the distance between the two first spots: a tilt moves both nearly alike."""
    return tracks(*slope([(x, (spot(box, 1, x, rng) - spot(box, -1, x, rng)) / 2) for x in PLACES]))


PLACES = [0.10 + 0.04 * i for i in range(10)]


def play(plan, seed=1, box=instrument):
    rng = random.Random(seed)
    found = [plan(box(rng), rng) for _ in range(READERS)]
    hit = mean([abs(d - TRACKS) < 2 * e for d, e in found])
    return hit, mean([e for _, e in found]), math.sqrt(mean([(d - TRACKS) ** 2 for d, _ in found]))


def check():
    """Without faults and scatter each plan gives back the value that was put in."""
    still = {"tilt": 0, "zero": 0, "scatter": 0}
    for plan in (one_side, both_sides, careless):
        assert abs(plan(still, random.Random(0))[0] - TRACKS) < 1e-15, plan.__name__
    # With scatter alone the stated errors are honest.
    hit = play(both_sides, box=lambda rng: {**still, "scatter": 0.001})[0]
    assert abs(hit - 0.92) < 0.015, hit


if __name__ == "__main__":
    check()
    print("plan        true value within twice the stated error   stated error   real error (micrometres)")
    for plan in (careless, one_side, both_sides):
        hit, stated, real = play(plan)
        print(f"{plan.__name__:11} {hit:10.0%} {stated * 1e6:44.4f} {real * 1e6:14.4f}")
