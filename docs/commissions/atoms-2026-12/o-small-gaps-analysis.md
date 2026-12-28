# Small gaps in analysis, topology and geometry

Selected by Opus 5.6 on 28 December 2026. Several readings and pages quoted a theorem without a proof. The families here prove what was quoted and was not yet in the library. The rules are those of the [README](README.md).

| Theorem | Statement | Cluster |
|---|---|---|
| A solution of a differential equation ends only at the border of its region; linear equations have solutions for all times | `ana.contract.continuation` | ana-contraction |
| Small changes of the law change the state after a fixed time only a little | `ana.contract.changed-law` | ana-contraction |
| A swing can be pumped with half its period, and not with most other periods | `ana.ode.pumping` | ana-ode |
| Steady temperatures on a ring | `ana.ode.ring` | ana-ode |
| The series of the logarithm, also at the end of its interval | `ana.series.logarithm` | ana-series |
| The exponential series is the power e^x for every real x | `ana.series.exponential-power` | ana-series |
| An ordered field with infinitely large elements in which every Cauchy sequence converges | `ana.line.false-cauchy-enough` | ana-line |
| The least bound for the sums of sines with the weights 1, 1/2, 1/3, … | `ana.fourier-pointwise.first-arch` | ana-fourier-pointwise |
| The length of a unit circle in its own norm lies between 6 and 8 (Gołąb) | `ana.near.own-circle`, with the problem `x.ana.near.between-six-and-eight` | ana-near |
| A vertex of odd degree is connected with another one | `comb.walks.odd-partner` | comb-walks |
| Two climbers can stay at the same height on broken-line slopes, and not on all slopes | `top.limits.climbers`, `top.limits.false-climbers` | top-limits |
| Flags of a solid; the angles at a corner; solids of one kind have one pattern; the five regular solids | `geo.polytopes.flags`, `geo.polytopes.corner-angles`, `geo.polytopes.same-pattern`, `geo.polytopes.regular-solids`, `geo.polytopes.false-equal-faces` | geo-polytopes |

Quoted theorems that the library already proved: an average error of a random projection (`ana.sparse.matrix-mean`), tables that keep every limit (`ana.tauberian.toeplitz`), a fair coin observed for ever (`prob.evidence.looking`), a limit that no sequence reaches (`top.most.false-one-limit.witness`), a polygon cut into triangles (`top.second-proofs.triangulation`), Euler's formula (`geo.polytopes.euler`).
