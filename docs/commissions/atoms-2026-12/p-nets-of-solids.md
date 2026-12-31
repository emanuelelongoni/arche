# Why the net of a solid has the solid's three numbers

Written by Opus 5.6 on 27 December 2026. The atlas page "The same short list" took one thing on trust: that a finite group of rotations and the net which John McKay made from its linear actions have the same three numbers, for a reason in geometry. The owner asked on 27 December for the mathematics that removes every such mark.

| Question | Atoms |
|---|---|
| What are the orbits, and what is a resolution? | `geo.quotient-surfaces.orbit-surface` |
| Which three numbers does a group have? | `geo.quotient-surfaces.poles` |
| Which surface is it? | `geo.quotient-surfaces.orbit-forms`, `.three-invariants`, `.equation` |
| Why three chains? | `geo.quotient-surfaces.chain`, `.three-chains`, `.lines-and-classes` |
| Why is the net balanced, and why is it McKay's? | `geo.quotient-surfaces.balance`, `.mckay-net` |

## Sources of the ideas

The arguments are written out here. That the resolution can be found by blowing up the origin first and dividing afterwards is well known; see E. Brieskorn, "Rationale Singularitäten komplexer Flächen", Inventiones mathematicae 4 (1968). The forms that belong to the orbits of poles go back to Felix Klein, "Vorlesungen über das Ikosaeder" (1884). The correspondence between lines and conjugacy classes, with the weights in part (b) of `geo.quotient-surfaces.lines-and-classes`, is the case of dimension two of the theorem of Y. Ito and M. Reid, "The McKay correspondence for finite subgroups of SL(3, C)" (1996).

## Not covered

- That the resolution is the smallest one, and that every other one arises from it by blowing up points.
- That the resolution is found by blowing up singular points of the surface in space.
- Which linear action belongs to which line. `geo.quotient-surfaces.mckay-net` compares the two nets and their weights. The correspondence itself needs vector bundles on the resolution: G. Gonzalez-Sprinberg and J.-L. Verdier (1983), and without separate cases W. Crawley-Boevey, "On the exceptional fibres of Kleinian singularities", American Journal of Mathematics 122 (2000).
