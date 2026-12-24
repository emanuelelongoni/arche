# Atoms that the proposed readings miss: logic, dynamics, computation, nature

The design of the levels 1 to 6 (pull request 1169) lists 187 atoms that its readings need and the library does not hold. This file is the selection for its sections "Logic and sets", "Dynamics" and "Mathematics of nature": 24 items. The items of the section "Computation" have a selection of their own. Opus 5.6 made the selection on 24 December 2026 at the owner's request. An item becomes one or several statements, each with its proof.

| Item of the list | Atoms |
|---|---|
| The Legendre transform carries the Lagrangian equations to Hamilton's | Held: `geo.mechanics.hamilton`, parts (a) and (b), with its proof. Nothing is added. |
| The Lorentz group, its components, its double cover | `geo.spacetime.lorentz` |
| Addition of velocities, time dilation, the reversed triangle inequality | `geo.spacetime.velocities`, `geo.spacetime.eg-twins` |
| Connection, curvature, Maxwell's equations | `ana.forms.connection`, `ana.forms.curvature`, `ana.forms.maxwell` |
| Period doubling in a one-parameter family | `top.dynamics.period-doubling`, `top.dynamics.eg-first-doubling` |
| The kneading sequence decides the order of the quadratic family | `top.dynamics.kneading` (order and first cases, proved), `top.dynamics.quadratic-order` (monotonicity, quoted) |
| Furstenberg's correspondence principle | `ana.ergodic.correspondence`, `x.ana.ergodic.differences` |
| The variational principle for entropy | `top.dynamics.variational-principle` |
| The Mandelbrot set is connected | `ana.conformal.proper`, `ana.conformal.boettcher`, `ana.conformal.mandelbrot-connected` |
| Mahler's compactness criterion | `geo.lattice.mahler` |
| Dani's correspondence | `geo.lattice.dani` |
| Siegel's theorem on linearisation | `ana.conformal.siegel`, `ana.conformal.false-siegel` |
| Kolmogorov, Arnold and Moser for the standard map | `geo.mechanics.kam` (quoted) |
| Morley's theorem on categoricity | `logic.types.strongly-minimal` (the case of strongly minimal theories, proved), `logic.types.morley` (the theorem, quoted) |
| Cell decomposition for definable sets of real numbers | `logic.real.cell`, `logic.real.cells`, `logic.real.eg-circle-cells` |
| Dependent types | `logic.lambda.dependent-types`, `logic.lambda.eg-dependent-types`, `logic.lambda.set-model` |
| What Lean's kernel checks | `logic.lambda.lean-kernel` |
| Gentzen's proof that arithmetic is free of contradiction | `logic.proof-theory.arithmetic`, `logic.proof-theory.gentzen` |
| Goodstein's theorem cannot be proved in arithmetic | `logic.sets.goodstein-length`, `logic.proof-theory.provably-total`, `logic.proof-theory.goodstein-unprovable` |
| Gödel's second incompleteness theorem | `logic.diagonal.fixed-point`, `logic.diagonal.second-incompleteness` |
| Listable sets are Diophantine | `logic.diagonal.register-machine`, `logic.diagonal.diophantine`, `logic.diagonal.exponential-diophantine`, `logic.diagonal.mrdp` |
| Post's correspondence problem | `logic.diagonal.rewriting`, `logic.diagonal.post`, `logic.diagonal.post-grammars`, `logic.diagonal.post-matrices` |
| Forcing | `logic.sets.zfc`, `logic.sets.collapse`, `logic.sets.reflection`, `logic.forcing.names`, `logic.forcing.theorem`, `logic.forcing.extension`, `logic.forcing.cardinals`, `logic.forcing.not-ch` |
| Gödel's constructible universe | `logic.sets.constructible`, `logic.sets.constructible-zf`, `logic.sets.constructible-gch` |
