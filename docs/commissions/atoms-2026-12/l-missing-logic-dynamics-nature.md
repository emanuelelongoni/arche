# Atoms that the proposed readings miss: logic, dynamics, computation, nature

The design of the levels 1 to 6 (pull request 1169) lists 187 atoms that its readings need and the library does not hold. This file is the selection for its sections "Logic and sets", "Dynamics" and "Mathematics of nature": 24 items. The items of the section "Computation" have a selection of their own. Opus 5.6 made the selection on 24 December 2026 at the owner's request. An item becomes one or several statements, each with its proof.

| Item of the list | Atoms |
|---|---|
| The Legendre transform carries the Lagrangian equations to Hamilton's | Held: `geo.mechanics.hamilton`, parts (a) and (b), with its proof. Nothing is added. |
| The Lorentz group, its components, its double cover | `geo.spacetime.lorentz` |
| Addition of velocities, time dilation, the reversed triangle inequality | `geo.spacetime.velocities`, `geo.spacetime.eg-twins` |
| Connection, curvature, Maxwell's equations | `ana.forms.connection`, `ana.forms.curvature`, `ana.forms.maxwell` |
| BPP has polynomial circuits and lies in the second level | `logic.complexity.bpp`, `logic.complexity.bpp-amplify`, `logic.complexity.adleman`, `logic.complexity.sipser-lautemann` |
| Vertex cover, set cover, the cut of Goemans and Williamson | `logic.complexity.vertex-cover`, `logic.complexity.set-cover`, `logic.complexity.goemans-williamson` |
| The travelling salesman without the triangle inequality | `logic.complexity.hamilton-cycle`, `logic.complexity.travelling-salesman` |
| Elliptic curves in key exchange, and Shoup's bound | `nt.elliptic.eg-key-exchange`, `nt.elliptic.generic-logarithm` |
| Interactive and zero-knowledge proofs, non-isomorphism, three-colouring | `logic.complexity.interactive-proof`, `logic.complexity.graph-non-isomorphism`, `logic.complexity.zero-knowledge`, `logic.complexity.three-colouring` |
| The sum-check protocol | `logic.complexity.sum-check` |
| Shor's algorithm | `ana.quantum.fourier-gates`, `ana.quantum.period-finding`, `ana.quantum.factor-from-order`, `ana.quantum.eg-fifteen` |
| Period doubling | `top.dynamics.period-doubling` |
| The kneading sequence and the quadratic family | `top.dynamics.kneading` (the monotonicity in the parameter is quoted) |
| Furstenberg's correspondence principle | `ana.ergodic.correspondence` |
| The variational principle | `top.dynamics.variational` (quoted), `top.dynamics.variational-subshift` (proved) |
| The Mandelbrot set is connected | `ana.conformal.mandelbrot-connected` (quoted; the cluster of complex dynamics is still on pull request 1136) |
| Mahler's compactness criterion | `geo.lattice.mahler` |
| Dani's correspondence | `geo.lattice.dani` |
| Siegel's linearisation theorem | `ana.conformal.siegel` (quoted) |
| The theorem of Kolmogorov, Arnold and Moser | `geo.mechanics.kam` (quoted) |
| Morley's theorem, with the proof for strongly minimal theories | `logic.types.morley` (quoted), `logic.types.strongly-minimal` (proved) |
| Cell decomposition and the number of components | `logic.real.cell-decomposition` (quoted), `logic.real.components` (proved) |
| Dependent types | `logic.lambda.dependent-types` |
| What the Lean kernel checks | `logic.lambda.lean-kernel` |
| Gentzen's consistency proof | `logic.proof-theory.gentzen` (parts (a) and (b) quoted, (c) proved) |
| Goodstein's theorem is not provable in Peano arithmetic | `logic.sets.goodstein-hardy` (proved), `logic.sets.goodstein-unprovable` (proved from two quoted theorems) |
| Gödel's second incompleteness theorem | `logic.diagonal.second-incompleteness` (proved from Löb's abstract theorem; the derivability conditions are quoted) |
| Diophantine sets are listable sets | `logic.diagonal.dprm` (quoted), `logic.diagonal.hilbert-tenth` (proved from it) |
| Post's correspondence problem, with two reductions | `logic.diagonal.post`, `logic.diagonal.post-reductions` |
| Forcing over a countable transitive model | `logic.forcing.ctm` (quoted) |
| The constructible universe | `logic.sets.constructible` (quoted) |
