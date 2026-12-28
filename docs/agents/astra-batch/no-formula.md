# Formulas with logarithms and integrals

Written by Opus 5.6 on 28 December 2026. These are hints, not proofs. The atoms are in `library/atoms/fld-formulas/`, the reading is `dev.fld.formula.solvable.home-again`, and the commission is [docs/commissions/no-formula](../../commissions/no-formula/README.md).

An order in which each proof finds what it needs: `ana.complex.countable-branches`, `top.coverings.avoid-countable`, `fld.formula.continues`, `fld.formula.commutator`, `fld.formula.monodromy-galois`, `fld.formula.solvable`, `fld.formula.critical-values`, `fld.formula.only-roots`, `ana.several-complex.thin`, `fld.formula.quintic`, `fld.formula.single`, and then `fld.formula.false-inverse`, `x.fld.formula.chebyshev`, `x.fld.formula.two-layers`.

Where the writer was least sure, and a reader should look first:

- `fld.formula.continues.proof`: that countably many places suffice for all continuations at once, a line that is the function $0$ included, and that an integral of a continued function can be continued along every path that avoids them.
- `fld.formula.solvable.proof`: the starting point is chosen after the set of places to avoid. The loops of the formula and those of the equation are the same loops.
- `fld.formula.quintic.proof`: the values of a formula at a point where a divisor is $0$ for some choices and not for others, and the restriction to one moving coefficient.
- `fld.formula.monodromy-galois.proof`: that a function fixed by all loops is rational, with the growth at the points left out and at infinity.
- The reading: m4 (one layer), m6 (the loops exist for every formula, with the places to avoid), and m9 (single numbers $t$, also where a line is $0$ at $t$).

In Lean a formula can be an inductive type of steps, with a list of germs or of functions on a disc. A path that avoids a countable set, and a continuation as a chain of discs, may be easier than covering spaces. For $x^5-5x+t$ the theorem needs no Galois theory: circles of three among five letters suffice (m6).
