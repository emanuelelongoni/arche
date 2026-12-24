# Missing atoms: linear algebra, rings and fields

The 38 items of the list "atoms to write" (draft pull request 1169) under linear algebra, rings and fields, with the IDs they received and the changes to their wording. Written by Opus 5.6 on 24 December 2026. The list had been checked by its author only, so each statement was checked again before it was written.

## Linear algebra

- Bases of an infinite-dimensional space have the same cardinality: `lin.further.basis-size`.
- Annihilators: `lin.further.annihilators`.
- **false-double-dual**: `lin.further.false-double-dual`. In fact evaluation fails to be an isomorphism for every infinite-dimensional space.
- Schur's bound for commuting matrices: `lin.further.commuting-bound`.
- The Jordan–Chevalley parts of an operator and of its exponential: `lin.further.exponential-parts`.
- The QR iteration: `lin.further.qr`, with `lin.further.triangular-permutation` and the example `lin.further.eg-qr-two-by-two`. Corrected: the eigenvalues on the diagonal appear in the order of their absolute values only if leading blocks of an eigenvector matrix are invertible, and the entries above the diagonal need not converge. Also no eigenvalue may be $0$, since the factors with positive diagonal exist only for invertible matrices.
- A basis of a tensor product: `lin.multilinear.tensor-basis`. Corrected: $V^*\otimes W$ is the space of the maps of finite rank, and it is all of $\operatorname{Hom}(V,W)$ if one of the spaces has finite dimension.
- Rank of tensors and Strassen: `lin.multilinear.eg-rank`.
- Schur functors: `lin.multilinear.schur-functor`, `lin.multilinear.schur-dimension`, `lin.multilinear.eg-three-factors`.
- Witt decomposition: `lin.witt.decomposition`.
- The Witt ring: `lin.witt.ring`, `lin.witt.ring-laws`, `lin.witt.eg-small-fields`.

## Rings

- The topology of the spectrum: `ring.primary.spectrum-topology`. The part about idempotents was held (`ring.spec.realise`, `ring.spec.partition`).
- The spectrum of $\mathbb Z[x]$: `ring.primary.eg-integer-polynomials`.
- Hopkins and Levitzki: `ring.chains.hopkins.proof`.
- Primary decomposition: `ring.primary.decomposition`, `ring.primary.eg-two-decompositions`.
- Matlis duality: `ring.primary.injective-hull`, `ring.primary.matlis`.
- The group $K_0$: `ring.projective.k-zero`, `ring.projective.dedekind`, `ring.projective.eg-minus-five`.
- Quillen and Suslin: `ring.projective.polynomial-rings`. Seshadri's theorem over a principal ideal domain in one variable is proved, the general theorem is quoted.
- The Weyl algebra: `ring.ore.weyl-size`, `ring.ore.dimension`, `ring.ore.bernstein`.
- Ore's condition: `ring.ore.condition`, `ring.ore.eg-free-and-weyl`.
- Goldie's theorem: `ring.ore.goldie`, `ring.ore.eg-triangular`. The prime case is proved, the semiprime case is quoted.

## Fields

- The correspondence of Galois by split algebras: `fld.galois.correspondence.proof-by-split-algebras`.
- Descent for vector spaces: `fld.descent.vector-spaces`, `fld.descent.eg-conjugation`, `fld.descent.split-algebras`.
- Forms: `fld.descent.forms`, `fld.descent.eg-forms`.
- The Brauer group as cohomology and for local fields: `fld.descent.brauer-cohomology`, `fld.descent.brauer-local`.
- Jacobson's correspondence: `fld.inseparable.derivations`, `fld.inseparable.jacobson`, `fld.inseparable.eg-two-variables`. Corrected: the Lie algebras of derivations must be subspaces over the large field.
- Liouville: `fld.liouville.elementary`, `fld.liouville.poles`, `fld.liouville.theorem`, `fld.liouville.exponential-times-rational`, `fld.liouville.eg-gaussian`.
- Arnold's argument, both items: `fld.parameter.loops`, `fld.parameter.no-formula`, `fld.parameter.false-formula`, `fld.parameter.abel-ruffini`.
- Hilbert's irreducibility theorem: `fld.parameter.hilbert`, `fld.parameter.eg-specialise`.
- Riemann's existence theorem: `fld.parameter.riemann-existence`, `fld.parameter.complex-groups`.
- Kronecker and Weber: `nt.kronecker-weber.theorem`, with `nt.kronecker-weber.ramification`, `nt.kronecker-weber.inertia`, `nt.kronecker-weber.prime-degree` and the example `nt.kronecker-weber.eg-cubic`. Changed: the proof works with ramification groups over $\mathbb Q$ and not through Lubin–Tate extensions, whose completeness the library only quotes.
