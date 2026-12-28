# Drawings on surfaces: hints for the Astra batch

PR 2959 into claude/inquiry-uniform-fibres, written by Opus 5.6 on 28 December 2026: 36 new atoms (17 statements with proofs or witnesses, one of them with two proofs, one definition, one problem), one reading with 5 claims and 6 drills. The first two rounds brought 24 certificates, all claims and drills of the reading among them. Still open: `top.drawings.strips.proof`, `top.drawings.two-winds.proof`, `top.drawings.two-sides.proof`, `geo.manifolds.good-cover.proof` and `x.top.drawings.passes.solution`. Pages of other threads wait for `top.drawings.two-winds.proof`. No text has been reviewed yet.

## First, because pages wait for them
- `top.cells.punctured-space.proof`. TauCeti may help: AlgebraicTopology/Homotopy/SphereWedge.lean (`sphereWedgeHomotopyGroupBasis`, not compiled by us). Look first at the naturality in steps 2 and 4.
- `top.drawings.two-winds.proof`. Look first at step 6 (directions along an edge if the change of charts reverses the orientation) and step 5 (clamping to a strip).
- `top.drawings.poincare-hopf.proof`, `top.drawings.landscape.proof`: short, from two-winds, morse and `top.morse.handle` (d).

## Then
- `top.drawings.strips.proof`: steps 6 to 8 carry the proof. `top.drawings.links.proof`: homology near a point.
- `top.drawings.nudge.proof`: `geo.manifolds.transversal` (b) for the composed flows.
- `top.drawings.two-sides.proof`: parity along rays, then a cycle of triangles; H_2 of a sphere with crosscaps is 0 over the integers.
- `top.drawings.morse.proof`: slices of the bad set, Fubini.
- `top.drawings.edge-paths.proof`: closed edge paths up to steps (A) are a free group.
- `geo.manifolds.star-shaped.proof`, `geo.riemannian.convex-balls.proof`, `geo.manifolds.good-cover.proof`. The second proof `geo.manifolds.good-cover.proof-in-charts` was found by GPT-6.3 Astra in Lean and written out by Opus 5.6.
- `top.drawings.false-finite.witness`: zeros of the derivative are the solutions of tan u = 1/(2u).

## dev.top.drawings.common-net.two-mapmakers
Look first at: what is said about the three simple steps (they are not claimed to give every refinement), and the angle seen from both sides of a line.
Hints: m1 a limit point of solutions is critical, and Sard in dimension 1; m2 the wave is monotonic between neighbouring crests; m3 arithmetic from `top.drawings.smooth-surfaces`; m4 the crests of m2; m5 from `top.drawings.landscape` (c).
