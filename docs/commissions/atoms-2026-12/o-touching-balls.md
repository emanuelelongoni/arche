# How many balls touch one ball

Commissioned on 27 December 2026. An atlas page on the diagrams A, D and E said two things without proof: that at most twelve equal balls can touch one in space, and that in eight dimensions 240 balls can do so in one way only, apart from rotations and reflections. These atoms prove both.

| Atom | What it is for |
|---|---|
| `geo.packing.delsarte-space` | Delsarte's bound gives thirteen in space, and no choice of the polynomial gives less than thirteen |
| `geo.packing.three-near-a-pole` | What at most three points near a pole can do, and why a parabola has its greatest sum in one of three positions |
| `geo.packing.space-polynomial` | A polynomial that is negative up to 45 degrees from the antipode, with four inequalities in exact fractions |
| `geo.packing.twelve-in-space` | At most twelve balls touch one in space |
| `geo.packing.eight-unique` | The 240 balls in eight dimensions lie as in E8 |
| `geo.packing.false-twelve-one-way` | Twelve balls in space can lie in several ways |
| `geo.packing.false-delsarte-exact` | Delsarte's bound need not be the greatest number |

## Sources

- Oleg R. Musin, "The kissing problem in three dimensions", *Discrete & Computational Geometry* 35 (2006), 375 to 384, arXiv math/0410324. The idea of a polynomial that may be positive near the antipode, with a bound for the few points there.
- Alexey Glazyrin, "A short solution of the kissing number problem in dimension three", arXiv 2012.15058. The threshold of 45 degrees, at most three points beyond it, and a polynomial of degree nine without the degrees six, seven and eight.
- Eiichi Bannai and Neil J. A. Sloane, "Uniqueness of certain spherical codes", *Canadian Journal of Mathematics* 33 (1981), 437 to 449. The uniqueness of the 240 points.

The treatment of the points near the antipode (one inequality for one, two or three points, and a parabola above the polynomial) and the polynomial with whole coefficients were worked out for this commission. They replace the moving of points on the sphere. Whether they are in print is not known to us.

All numbers: `library/evidence/replays/geo.packing.touching-balls.py`, in exact fractions.
