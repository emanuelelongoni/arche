# Missing atoms: number theory

The items under "Numbers" of the list "atoms to write" (draft pull request 1169), with the IDs they received and the changes to their wording. Written by Opus 5.6 on 24 December 2026. The list had been checked by its author only, so each statement was checked again before it was written.

- Hecke operators and eigenforms: `nt.modforms.petersson`, `nt.modforms.self-adjoint`, `nt.modforms.eigenforms` and the example `nt.modforms.eg-weight-24`. Added: the basis of normalised eigenforms is unique, and the product converges for $\operatorname{Re}s>\frac k2+1$.
- Composition and genus theory: `nt.genus.composition`, `nt.genus.classes` and the example `nt.genus.eg-two-discriminants`. Restricted to discriminants of imaginary quadratic fields, as in the cluster `nt-ideals`. The statement about congruences concerns all values coprime to the discriminant, not only primes.
- Apéry's theorem: `nt.approx.zeta-three`, `nt.approx.zeta-three-integrals` and the example `nt.approx.eg-zeta-three`. The proof is that of Beukers with integrals. It does not use the recurrence of `comb.hypergeometric.apery` (pull request 1164), whose numbers are half of the coefficients $a_n$.
- The explicit formula and the Riemann hypothesis: `nt.explicit.formula`, `nt.explicit.riemann-hypothesis`, with `nt.explicit.continuation`, `nt.explicit.zeros`, `nt.explicit.perron` and the example `nt.explicit.eg-first-zeros`. Added: the error of the formula cut off at a height, and the form of the equivalence for $\pi(x)-\operatorname{li}(x)$.
