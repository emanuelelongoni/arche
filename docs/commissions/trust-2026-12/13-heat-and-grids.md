# What the readings on heat, waves and grids took over

Written by Opus 5.6 on 28 December 2026. Seven readings quoted a theorem without a proof. The entries here prove what was quoted. The rules for entries are those of the [contract](../../../library/CONTRACT.md).

| Quoted in | Theorem | Statement | Source of the theorem |
|---|---|---|---|
| `dev.ana.spread.segment.shadow-of-a-circle` | A bounded harmonic function does not notice a closed set of capacity 0, and it can notice every other compact set | `ana.potential.small-set` | classical |
| `dev.ana.spread.space.thunder` | Waves after a push: silence in 3, 5, 7, … dimensions, never in an even number | `ana.pde.wave-dimensions` | classical |
| `dev.ana.spread.shock.two-films` | An entropy solution exists for every bounded start | `ana.conservation.existence` | S. N. Kruzhkov, 1970 |
| `dev.ana.pieces.mesh.paper-lantern`, `dev.ana.pieces.question.too-stiff` | On a convex polygon the solution for a square integrable load has square integrable second derivatives | `ana.sobolev.convex-polygon` | P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, 1985 |
| `dev.ana.steps.memory.minus-five` | The best order of a stable rule with memory | `ana.ode.memory-order` | G. Dahlquist, 1956 and 1959 |
| `dev.lin.numeric.eigenvalues.where-the-error-points` | With a shift the QR method becomes much faster | `lin.numeric.shifted-qr` | classical |

Tools and neighbours: every sequence of probability measures on a compact space has a weak limit (`ana.measure.weak-limit`), a map that shortens distances does not enlarge the capacity (`ana.potential.shrink`), false claims with their witnesses (`ana.potential.false-area`, `ana.pde.false-silence`, `ana.sobolev.false-every-polygon`, `lin.numeric.false-shift`), and a problem (`x.ana.pde.five-dimensions`).

The proofs were worked out here and not copied. Kruzhkov's article is *First order quasilinear equations in several independent variables*, Mat. Sb. 81 (1970), 228–255. He proves existence with a small viscosity; the proof here uses steps in time. The barrier is known as Dahlquist's first one, from his articles of 1956 (*Convergence and stability in the numerical integration of ordinary differential equations*, Math. Scand. 4) and 1959.
