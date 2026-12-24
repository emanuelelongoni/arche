# Missing atoms: analysis

The 8 items of the list "atoms to write" (draft pull request 1169) under analysis, with the IDs they received and the changes to their wording. Written by Opus 5.6 on 24 December 2026. The list had been checked by its author only, so each statement was checked again before it was written.

## The items

- Four integrals by residues: `ana.complex.eg-line-integral`, `ana.complex.eg-fourier-integral`, `ana.complex.eg-keyhole`, `ana.complex.eg-integer-sum`. The held residue theorem speaks of circles only, so `ana.complex.residue-paths` gives it for closed paths with winding numbers. Problem: `x.ana.complex.wedge`.
- The monodromy theorem: `ana.complex.continuation`, `ana.complex.monodromy`, and `ana.complex.false-single-valued` for regions with a hole.
- Hadamard's factorisation: `ana.conformal.hadamard`, with `ana.conformal.real-part` (Borel and Carathéodory), `ana.conformal.eg-sine` and the problem `x.ana.conformal.fractional-order`.
- Carleson and M. Riesz: `ana.fourier-mean.carleson` is quoted. The theorem of M. Riesz is held in `ana.hardy.conjugate` (draft pull request 1125) and is cited, not written again. New are `ana.fourier-mean.maximal` (a bound for the largest partial sum gives convergence almost everywhere) and `ana.fourier-mean.false-integrable` (the exponent one).
- Mikhlin and Hörmander: `ana.multipliers.mikhlin`, with `ana.multipliers.transform` (the transform in several variables, which the library had on the line only), `ana.multipliers.kernel`, `ana.multipliers.eg-second-derivatives` and `ana.multipliers.false-bounded`.
- Stein and Tomas: `ana.restriction.stein-tomas` for the circle, with the endpoint 6/5. The theorem for spheres is quoted in one sentence. `ana.restriction.knapp` shows that 6/5 is the largest exponent, and `ana.restriction.false-segment` that curvature is needed.
- Conservation laws: `ana.conservation.weak`, `ana.conservation.jump`, `ana.conservation.eg-after-breaking`, `ana.conservation.false-unique`, `ana.conservation.entropy`, `ana.conservation.entropy-jump`, `ana.conservation.viscous-profile`, `ana.conservation.kruzhkov`, and the problem `x.ana.conservation.pulse`. That entropy solutions exist is quoted.
- Interior regularity: `ana.sobolev.higher`, `ana.sobolev.interior-regularity`, `ana.sobolev.many-derivatives`, `ana.sobolev.false-continuous-source`.
