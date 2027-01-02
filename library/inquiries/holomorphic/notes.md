# Notes on "Small squares stay squares"

Design `holomorphic` (#8f1d6b), lane 17. Written by Opus 5.6, 2 January 2027. Nothing on trust.

The planned opening, rectangles with a whole side, already stands in `fourier-series`, `measure` and `riemann-integral`. It was left out.

## The line of the text

A net whose meshes keep equal diagonals at right angles: two edges decide it, small pushes grow, and the same rule says that a walk round a mesh is free. Then without a grid: the error in a tiny square is small compared with its area, so round trips are free, so the rim knows the inside, and the point $z$ stands only in a smooth weight. This answers the question. Uses: a derivative by a step to the side, states of rest moved from an easy room to a hard one (touching circles, corners, a pillar in a river), Pólya's theorem on whole values. Where it ends: the radius of a series, a natural edge, the mirror image, measuring on a small disc. The readings hold the parabolas, triangles, four points on a circle, zeros and the largest value; they are linked and not told again. The plates of `heat-wave` (four plates, the shadow of an arc) are not repeated.

## Theorems and the nearest atoms

| Here | Atom | Difference |
|---|---|---|
| The net | none found | `mathematics.yaml` |
| Free round trips | `ana.complex.goursat`, `ana.complex.primitive` | linked; here the proof for a square |
| The rim knows | `ana.complex.cauchy-formula`, `ana.complex.analytic` | linked; proof told from the free round trip |
| States of rest can be moved | `ana.complex.cauchy-formula` and the chain rule | `mathematics.yaml` |
| Nothing below two to the z | none found | `mathematics.yaml` |
| A natural edge | none found | `mathematics.yaml` |
| The mirror cannot be reached | `ana.conformal.runge` | the positive side is linked |
| Rooms and the disc | `ana.conformal.riemann` | linked; the atom asks for square roots, which is the same as "without holes" |
| A disc in each image | `ana.conformal.bloch` | linked |

## Sources, opened on 2 January 2027

| Sentence | Source |
|---|---|
| Squire and Trapp 1998, after Lyness and Moler | [Higham](https://nhigham.com/2020/10/06/what-is-the-complex-step-approximation/); the year 1967 from a search (Moler's own blog) |
| Pólya 1915 and the sharper forms of Hardy, Landau, Selberg, Pisot | Waldschmidt's survey, [arXiv 2002.01223](https://arxiv.org/abs/2002.01223) |
| Riemann 1851, first proof by Osgood 1900 | [Riemann mapping theorem](https://en.wikipedia.org/wiki/Riemann_mapping_theorem) |
| The edge, from Weierstrass | [Lacunary function](https://en.wikipedia.org/wiki/Lacunary_function), after Whittaker and Watson |
| Landau's constant between 0.5 and 0.5433, Ahlfors and Grunsky | [Bloch's theorem](https://en.wikipedia.org/wiki/Bloch%27s_theorem_(complex_analysis)) |
| The guess for Bloch's constant is too large | Zhang, [arXiv 2610.16808](https://arxiv.org/abs/2610.16808), 12 October 2026. **This will date** |
| The net with this rule is known as a discrete holomorphic function (Isaacs 1941) | search only, [arXiv 1505.05673](https://arxiv.org/abs/1505.05673); not named in the text |

## Checked, and not

`check.mjs` tests the pieces and the numbers. The piece `mirror` shows the best polynomial found by a search, not the best one there is. No claim has a certificate, and nobody has reviewed the mathematics independently.
