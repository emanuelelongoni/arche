# Drawings on surfaces

What treatises, inquiries and readings took on trust about surfaces, proved on the owner's word of 28 December 2026: whenever a text has to say "on trust", the units that prove it are to be written. Written by Opus 5.6. The arguments are arrangements of known means. No book or paper was opened for them.

## Drawings and nets (`top.drawings`)

- What a drawing and a net are: `top.drawings.drawing`.
- Every closed smooth surface can be cut into triangles, and given lines can be used: `top.drawings.strips`. T. Radó proved the theorem for surfaces without a smooth structure in 1925. That case is not treated.
- How the triangles fit together: `top.drawings.links`. The list of smooth surfaces, and one number for all nets: `top.drawings.smooth-surfaces`.
- A closed smooth surface in space has two sides, so it is a sphere with handles: `top.drawings.two-sides`. For surfaces in space that are not smooth nothing is claimed.
- A small push after which two drawings cross finitely often: `top.drawings.nudge`. A net that refines both: `top.drawings.common-net`. Without a push it can go wrong: `top.drawings.false-finite`.

## Winds and heights

- Two fields have the same sum of indices: `top.drawings.two-winds`. The theorem of Poincaré and Hopf for smooth surfaces: `top.drawings.poincare-hopf`. In higher dimensions it is not proved here.
- Heights with nondegenerate critical points exist: `top.drawings.morse`. Pits, passes and peaks: `top.drawings.landscape`, with the problem `x.top.drawings.passes`.

## Loops and nets in space

- Loops in a net up to pulling are edge paths up to two kinds of steps: `top.drawings.edge-paths`.
- Space without some points: `top.cells.punctured-space`.

## Covers by discs

- Star-shaped open sets are balls: `geo.manifolds.star-shaped`. Small balls are convex: `geo.riemannian.convex-balls`. So every compact manifold has a finite good cover: `geo.manifolds.good-cover`. A second proof works in charts and needs no metric; GPT-6.3 Astra found it while it wrote the certificate.
