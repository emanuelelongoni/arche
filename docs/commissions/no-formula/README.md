# No formula, even with logarithms, exponentials and integrals

Written by Opus 5.6 on 28 December 2026, after the owner's word of that day that whatever is taken on trust gets lower units that prove it. The treatise `roots` said without a proof that no formula from roots, logarithms, exponentials and sines solves all equations of the fifth degree.

The atoms are in `library/atoms/fld-formulas/`, the reading is `dev.fld.formula.solvable.home-again`, and the reading stands in the plan at the end of the inquiry `radicals`.

## What is proved

| Statement | Atom |
|---|---|
| One holomorphic function has countably many branches on rational discs (Poincaré, Volterra) | `ana.complex.countable-branches` |
| A path avoids a countable set after a small deformation | `top.coverings.avoid-countable` |
| A formula can be continued along every path that avoids a countable set | `fld.formula.continues` |
| A commutator of loops brings one more step of a formula home | `fld.formula.commutator` |
| The monodromy group over the rational functions is the Galois group | `fld.formula.monodromy-galois` |
| An irreducible equation with a parameter, one root of which has a formula with roots, logarithms, entire functions and integrals, has a solvable group (Khovanskii) | `fld.formula.solvable` |
| Then it has a formula with root signs alone | `fld.formula.only-roots` |
| A polynomial of degree five or more with different critical values has no inverse in a formula | `fld.formula.critical-values` |
| The equations of degree five or more that a given formula solves form a thin set, however roots and logarithms are chosen | `fld.formula.quintic` |
| There are single real equations that no formula with rational constants solves | `fld.formula.single` |

## The way

The definition of a formula and the idea of the proof follow A. Khovanskii, "On solvability and unsolvability of equations in explicit form", Russian Mathematical Surveys 59:4 (2004), 661–736, and his appendix to V. B. Alekseev's *Abel's Theorem in Problems and Solutions*. The proofs here are written anew and are shorter, since they treat only equations with polynomials in the unknown:

- Khovanskii defines the monodromy group of the formula itself, and warns that this is delicate because the places to avoid may be dense. Here only loops are used, one at a time, and what they do to the finitely many roots.
- In several variables he follows functions along the places where they are singular. Here the formula is restricted to one moving coefficient, in a place that is chosen after the formula.
- All choices of the infinitely many logarithms are treated at once, by countably many zero sets. This gives the last two statements of the table.

T. Chow, "What is a closed-form number?", American Mathematical Monthly 106 (1999), 440–448, is the source of the remark on single equations with rational coefficients.
